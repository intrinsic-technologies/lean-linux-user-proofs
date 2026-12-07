import LinuxUserProofs.Musl.InitLibc
import LinuxUserProofs.Musl.Open.Proof
import LinuxUserProofs.VM.UserMemory

namespace LinuxUserProofs.Musl
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.VM
open FileOperations (PollReadiness)

private abbrev reventAddress (p : BitVec 64) (j : Nat) := p + BitVec.ofNat 64 (8*j+6)

private theorem pollStores_field {p : BitVec 64} {space : AddressSpace} {code : CodeMap}
    (j : Nat) (hj : j < 3) (vs : List (BitVec 16)) (i : Nat) (k : KernelData)
    (b : BackingStore) (hs : k.currentSpace? = some space) (wr : Writable code k p 24)
    (endBound : i + vs.length ≤ 3)
    (stores : pollStores space k.backing p.toNat (vs.zipIdx i) = some b) :
    memLoad ({k with backing := b} : KernelData) (reventAddress p j) 16 =
      if i ≤ j then vs[j-i]?.getD (memLoad k (reventAddress p j) 16)
      else memLoad k (reventAddress p j) 16 := by
  induction vs generalizing i k with
  | nil =>
    change some k.backing = some b at stores
    cases Option.some.inj stores
    simp
  | cons v vs ih =>
    have hi : i < 3 := by simp only [List.length_cons] at endBound; omega
    have addr (n : Nat) (hn : n < 3) : (reventAddress p n).toNat = p.toNat + (8*n+6) :=
      LinuxUserProofs.toNat_add_ofNat wr.1 (by omega)
    have writable (n : Nat) (hn : n < 3) : Writable code k (reventAddress p n) 2 :=
      wr.sub (by rw [addr n hn]; omega) (by rw [addr n hn]; omega)
    rw [List.zipIdx_cons, pollStores] at stores
    obtain ⟨next, write, rest⟩ := Option.bind_eq_some_iff.mp stores
    have st : memStore k (reventAddress p i) v = { k with backing := next } :=
      memStore16_eq_writeBytes hs (writable i hi).1 (by simpa only [addr i hi, Nat.add_assoc] using write)
    have nextWr := st ▸ wr.memStore (reventAddress p i) v
    have step := ih (i+1) {k with backing := next} hs nextWr (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using endBound) rest
    rw [step]
    by_cases same : i = j
    · subst j
      simp only [Nat.not_succ_le_self, ↓reduceIte, Nat.le_refl, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
      rw [←st]
      exact memLoad_memStore_kernel code k _ rfl (by decide) _ (writable i hi)
    · have apart : Apart k (reventAddress p j) 2 (reventAddress p i) 2 := by
        intro x hx y hy cell lx ly
        have off := (Memory.location_offset_eq _ _ _ lx).symm.trans (Memory.location_offset_eq _ _ _ ly)
        rw [LinuxUserProofs.toNat_add_ofNat (writable j hj).1 hx,
            LinuxUserProofs.toNat_add_ofNat (writable i hi).1 hy,addr j hj,addr i hi] at off
        change _ % 4096 = _ % 4096 at off
        omega
      rw [←st,memLoad_memStore_apart_kernel k v (writable j hj).1 apart]
      by_cases le : i ≤ j
      · have le' : i+1 ≤ j := by omega
        rw [ite_eq_left le, ite_eq_left le',show j-i = (j-(i+1))+1 by omega,List.getElem?_cons_succ]
      · rw [ite_eq_right le, ite_eq_right (by omega)]

theorem stdPollEntries_eq : stdPollEntries = [⟨0,0⟩,⟨1,0⟩,⟨2,0⟩] := by decide +kernel

private theorem possible_determined_at {rs : List PollReadiness} {vs : List (BitVec 16)}
    (h : PossibleRevents rs vs) (i : Nat) {v : BitVec 16} (found : rs[i]? = some (.determined v)) :
    vs[i]? = some v := by
  induction rs generalizing i vs with
  | nil => simp at found
  | cons r rs ih =>
    cases vs with
    | nil => cases r <;> contradiction
    | cons w ws =>
      cases r <;> cases i <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at found ⊢
      · cases found; exact h.1
      · exact ih h.2 _ found
      · cases found
      · exact ih h.2 _ found

private theorem readiness_at_context {k : KernelData} {t : FileTable} {e : Poll.Entry}
    {r : PollReadiness} {ctx : Context} (read : (Poll.readiness k t e).run ctx = .ok (r,ctx))
    (other : Context) : (Poll.readiness k t e).run other = .ok (r,other) := by
  by_cases neg : e.descriptor.toInt < 0
  · rw [readiness_negative k t e neg] at read ⊢; cases read; rfl
  cases hd : t.descriptors.get? e.descriptor.toNat with
  | none => rw [readiness_closed k t e neg hd] at read ⊢; cases read; rfl
  | some d =>
    cases hf : k.openFiles.openFiles.get? d.openFileId with
    | none => rw [readiness_dangling k t e d neg hd hf] at read ⊢; cases read; rfl
    | some f =>
      rw [readiness_openFile k t e d f neg hd hf] at read ⊢
      cases path : f.hasFlag OpenFlags.O_PATH <;> simp only [path,Bool.false_eq_true,↓reduceIte] at read ⊢
      · cases hTarget : f.target <;>
          simp only [FileOperations.pollReadiness,hTarget,gapOnDeviceNodeOrDevtmpfsFile] at read ⊢ <;>
          repeat' (first | (cases read; rfl) | split)
        all_goals simp_all [deviceNodeGap,StateT.run,StateT.bind,bind,Except.bind,pure,StateT.pure,Except.pure] <;> first | contradiction | (cases read; rfl)
      · cases read; rfl

theorem securePoll_readiness {k : KernelData} {t : FileTable}
    (total : ∀ e ∈ stdPollEntries, ∀ ctx, ∃ r, (Poll.readiness k t e).run ctx = .ok (r,ctx)) :
    ∃ rd : Poll.Entry → PollReadiness, ∀ e ∈ stdPollEntries, ∀ ctx,
      (Poll.readiness k t e).run ctx = .ok (rd e,ctx) := by
  classical
  let ctx : Context := ⟨k,[],[],none,profileCpu⟩
  refine ⟨fun e => if h : e ∈ stdPollEntries then (total e h ctx).choose else .determined 0,?_⟩
  intro e he other
  simp only [dite_eq_left he]
  exact readiness_at_context (total e he ctx).choose_spec other

theorem InitLibcCall.nval_of_closed {c : InitLibcCall} {k dst : KernelData}
    {space : AddressSpace} {table : FileTable} {rd : Poll.Entry → PollReadiness}
    {soft : Nat} {value : BitVec 64} {code : CodeMap}
    (hs : k.currentSpace? = some space) (wr : Writable code k c.frame 24)
    (reads : ∀ e ∈ stdPollEntries, ∀ ctx, (Poll.readiness k table e).run ctx = .ok (rd e,ctx))
    (outcome : PollOutcome k space c.frame.toNat soft (stdPollEntries.map rd) value dst)
    (ok : (value.setWidth 32).msb = false) (i : Nat) (hi : i < 3)
    (closed : table.descriptors.get? i = none) : c.Nval dst i := by
  let e : Poll.Entry := ⟨BitVec.ofNat 32 i,0⟩
  have index : stdPollEntries[i]? = some e := by
    rw [stdPollEntries_eq]; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with h|h|h <;> subst i <;> rfl
  let ctx : Context := ⟨k,[],[],none,profileCpu⟩
  have rdEq := (reads e (List.mem_of_getElem? index) ctx).symm.trans
    (readiness_closed k table e (by rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with h|h|h <;> subst i <;> decide)
      (by change table.descriptors.get? (i % 2^32) = none; rwa [Nat.mod_eq_of_lt (by omega)]) ctx)
  have r := congrArg Prod.fst (Except.ok.inj rdEq)
  cases outcome with
  | tooMany => contradiction
  | fault => contradiction
  | stored _ vs w b poss hw stores =>
    split at ok
    · contradiction
    · rename_i full
      have size : (stdPollEntries.map rd).length = 3 := by rw [List.length_map,stdPollEntries_eq]; rfl
      have len := poss.length
      rw [List.take_of_length_le (by omega)] at stores
      have load := pollStores_field i hi vs 0 k b hs wr (by omega) stores
      have v := possible_determined_at poss i (by simpa only [List.getElem?_map,index,Option.map_some] using congrArg some r)
      simp only [Nat.zero_le,↓reduceIte,Nat.sub_zero,v,Option.getD_some] at load
      have lo := extractLsb'_memLoad ({k with backing := b} : KernelData) (reventAddress c.frame i) (n := 16) 0 8 rfl rfl (by decide)
      rw [load] at lo
      have low : (Poll.POLLNVAL.extractLsb' 0 8) = memLoad ({k with backing := b} : KernelData) (reventAddress c.frame i) 8 := by simpa using lo
      change memLoad _ _ 8 &&& 32 ≠ 0
      rw [←low]; decide

open scoped LinuxUserProofs.VM.FileTableOrder

private theorem lowest_parts {table : FileTable} {limit fd : Nat}
    (h : FileTable.LowestFree table limit 0 fd) :
    fd < limit ∧ table.descriptors.get? fd = none ∧
      ∀ d < fd, (table.descriptors.get? d).isSome := by
  change (_ && _ && _ && _) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Nat.not_lt_zero,decide_false,Bool.false_or,Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1.2,h.1.2,h.2⟩

private theorem installed_tables (k : KernelData) (id : FileTableId) (fd : Nat)
    (file : OpenFile) (clo : Bool) (q : FileTableId) :
    (k.installOpenFile id fd file clo).fileTables.get? q =
      if id = q then (k.fileTables.get? q).map (·.insert fd ⟨k.freshOpenFile,clo⟩)
      else k.fileTables.get? q := by
  change (k.fileTables.modify id _).get? q = _
  by_cases eq : id = q <;> simp [Std.TreeMap.getElem?_modify,eq]

private theorem installed_files (k : KernelData) (id : FileTableId) (fd : Nat)
    (file : OpenFile) (clo : Bool) (q : OpenFileId) :
    (k.installOpenFile id fd file clo).openFiles.openFiles.get? q =
      if k.freshOpenFile = q then some file else k.openFiles.openFiles.get? q := by
  change (k.openFiles.openFiles.insert _ file).get? _ = _
  simp [Std.TreeMap.getElem?_insert]

private theorem inserted_entry (t : FileTable) (fd d : Nat) (e : DescriptorEntry) :
    (t.insert fd e).descriptors.get? d = if fd = d then some e else t.descriptors.get? d := by
  change (t.descriptors.insert _ _).get? _ = _
  simp [Std.TreeMap.getElem?_insert]

theorem secureInstall_kept {k : KernelData} {id : FileTableId} {fd : Nat}
    {file : OpenFile} {clo : Bool} {table : FileTable}
    (selected : k.fileTables.get? id = some table)
    (free : table.descriptors.get? fd = none) :
    let dst := k.installOpenFile id fd file clo
    (∀ q old, k.openFiles.openFiles.get? q = some old → dst.openFiles.openFiles.get? q = some old) ∧
      (∀ q t, k.fileTables.get? q = some t → ∃ t', dst.fileTables.get? q = some t' ∧
        ∀ d e, t.descriptors.get? d = some e → t'.descriptors.get? d = some e) := by
  dsimp only
  constructor
  · intro q old h
    have ne : k.freshOpenFile ≠ q := by
      rintro rfl
      rw [freshOpenFile_get?] at h
      contradiction
    rwa [installed_files, ite_eq_right ne]
  · intro q t h
    rw [installed_tables,h]
    split
    · rename_i eq
      subst q
      cases Option.some.inj (selected.symm.trans h)
      refine ⟨_,rfl,?_⟩
      intro d e atFd
      rw [inserted_entry,ite_eq_right (by rintro rfl; rw [free] at atFd; cases atFd)]
      exact atFd
    · exact ⟨_,rfl,fun _ _ h => h⟩

private theorem descriptor_held (k : KernelData) {table : FileTable} {id : FileTableId}
    {fd : Nat} {e : DescriptorEntry} (ht : k.fileTables.get? id = some table)
    (he : table.descriptors.get? fd = some e) : k.openFileHeld e.openFileId = true := by
  apply Bool.or_eq_true_iff.mpr (.inl ?_)
  apply Bool.or_eq_true_iff.mpr (.inl ?_)
  exact List.any_eq_true.mpr ⟨(id,table),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr ht,
    List.any_eq_true.mpr ⟨(fd,e),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr he,beq_self_eq_true _⟩⟩

private theorem secureInstall_referenced {k : KernelData} {id : FileTableId} {fd : Nat}
    {file : OpenFile} {clo : Bool} {table : FileTable}
    (selected : k.fileTables.get? id = some table)
    (free : table.descriptors.get? fd = none) (refs : k.allKvmReferenced = true) :
    (k.installOpenFile id fd file clo).allKvmReferenced = true := by
  let dst := k.installOpenFile id fd file clo
  obtain ⟨files,tables⟩ := secureInstall_kept (file := file) (clo := clo) selected free
  have ht : dst.fileTables.get? id = some (table.insert fd ⟨k.freshOpenFile,clo⟩) := by
    rw [installed_tables,ite_eq_left rfl,selected]; rfl
  have newHeld : dst.openFileHeld k.freshOpenFile = true :=
    descriptor_held dst ht (by rw [inserted_entry,ite_eq_left rfl])
  have held (q : OpenFileId) (old : OpenFile) (h : k.openFiles.openFiles.get? q = some old)
      (ref : k.openFileHeld q = true) : dst.openFileHeld q = true := by
    change (_ || _ || _) = true at ref ⊢
    rcases Bool.or_eq_true_iff.mp ref with wait|driver
    · rcases Bool.or_eq_true_iff.mp wait with desc|wait
      · obtain ⟨⟨t,tab⟩,member,atFd⟩ := List.any_eq_true.mp desc
        obtain ⟨⟨d,e⟩,found,eq⟩ := List.any_eq_true.mp atFd
        obtain ⟨tab',ht',kept⟩ := tables t tab (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member)
        have name : e.openFileId = q := beq_iff_eq.mp eq
        exact name ▸ descriptor_held dst ht' (kept d e (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp found))
      · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr wait)))
    · apply Bool.or_eq_true_iff.mpr (.inr ?_)
      have eq := (files q old h).trans h.symm
      change ((_ : Option OpenFile).any _ || (_ : Option OpenFile).any _) = true at driver ⊢
      change dst.openFiles.openFiles.get? q = _ at eq
      rw [eq]
      exact driver
  change (_ && _) = true at refs
  have parts := Bool.and_eq_true_iff.mp refs
  simp only [List.all_eq_true] at parts
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    rintro ⟨q,f⟩ m
    dsimp only
    have got := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp m
    change dst.openFiles.openFiles.get? q = some f at got
    rw [installed_files] at got
    split at got
    · rename_i eq
      subst q
      cases hTarget : f.target <;> try rfl
      rename_i dr
      cases dr <;> try rfl
      exact Bool.or_eq_true_iff.mpr (.inr newHeld)
    · have old := parts.1 (q,f) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr got)
      dsimp only at old
      cases hTarget : f.target <;> try rfl
      rename_i dr
      cases dr <;> try rfl
      simp only [hTarget,OpenTarget.testKvmObject,Bool.or_eq_true] at old ⊢
      exact old.imp_right (held q f got)
  · apply List.all_eq_true.mpr
    intro pair mem
    obtain ⟨⟨q,f⟩,found,ref⟩ := List.any_eq_true.mp (parts.2 pair mem)
    exact List.any_eq_true.mpr ⟨(q,f),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr
      (files q f (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp found)),ref⟩

private theorem noCreation {k : KernelData} {R : Open.Resources} {req : Open.Request}
    (no : req.creates = false) (p par name md) : Open.lookup k R req p ≠ .creatable par name md := by
  intro look
  simp only [Open.lookup,no,Bool.not_false,↓reduceIte,Bool.false_and,Bool.false_or] at look
  repeat' first | contradiction | split at look

inductive SecureOpenResult (k : KernelData) (value : BitVec 64) (dst : KernelData) : Prop where
  | error (errno : Errno) (result : value = errno.result) (same : dst = k)
      (restart : Errno.restartCode? errno.result = none)
  | installed (task : Task) (table : FileTable) (proc : LinuxUser.Process) (limit : Nat) (file : OpenFile)
      (current : k.currentTask? = some task) (selected : k.currentFileTable? = some table)
      (process : k.currentProcess? = some proc) (bound : (Open.nofileLimit proc).toOption = some limit)
      (lowest : FileTable.LowestFree table limit 0 value.toNat) (disarmed : isArmed file = false)
      (updated : dst = k.installOpenFile task.fileTable value.toNat file false)
      (restart : Errno.restartCode? value = none)

theorem SecureOpenResult.restart {k : KernelData} {value : BitVec 64} {dst : KernelData}
    (h : SecureOpenResult k value dst) : Errno.restartCode? value = none := by
  cases h with
  | error _ result _ restart => exact result ▸ restart
  | installed _ _ _ _ _ _ _ _ _ _ _ _ restart => exact restart

theorem secureOpen_every {s : InitLibcSyms} {a : RawArguments} {k : KernelData}
    (args : DevNullOpenArgs s a) (ready : DevNullOpenReady k s.devNull a.arg3)
    (access : ∀ space, k.currentSpace? = some space →
      OpenPathAccess k space (Open.Arguments.decode a).toRequest)
    (refs : k.allKvmReferenced = true) (answers : List Answer) :
    (∃ e, Syscalls.execute k Open.number a answers profileCpu = .error (.input e)) ∨
      ∃ value dst, SecureOpenResult k value dst ∧
        Syscalls.execute k Open.number a answers profileCpu = .ok ⟨.returns value,dst,[]⟩ := by
  obtain ⟨task,proc,limit,space,table,fs,ht,hp,hl,hs,hf,hfs,lb,gap⟩ := ready
  let arg := Open.Arguments.decode a
  let R : Open.Resources := ⟨space,table,fs,task.credentials,task.fileTable,limit,k.descriptorCeilingNat⟩
  have ag : arg = ⟨s.devNull,devNullFlags,a.arg3⟩ := by
    obtain ⟨one,two⟩ := args; simp [arg,Open.Arguments.decode,one,two]
  have gap' : OpenNoGap k R arg.toRequest := ag ▸ gap
  have no : arg.toRequest.creates = false := by
    rw [ag]; change (Open.Arguments.toRequest ⟨0,devNullFlags,0⟩).creates = false; decide +kernel
  have noTruncate (device : Bool) : arg.toRequest.truncates device = false := by
    rw [ag]; exact devNull_noTruncate 0 0 device
  obtain ⟨e,ng,ran⟩ | ⟨ch,rest,ran⟩ := open_choice_every_truncation (growths := some []) (cpu := profileCpu)
    k R arg.toRequest gap'.1 gap'.2.1 gap'.2.2.1 gap'.2.2.2.1 gap'.2.2.2.2 answers []
  · have fail : (Open.execute arg).run ⟨k,answers,[],some [],profileCpu⟩ = .error (.input e) := by
      rw [open_run _ _ _ _ _ _ _ ht hp hl hs hf hfs (access _ hs),StateT.run_bind,ran]; rfl
    have refused := growingStacks_run_refused _ ⟨k,answers,[],none,profileCpu⟩ _ ng fail
    refine .inl ⟨e,runOutcome_release_error k answers (Outcome.returns <$> growingStacks (Open.execute arg)) _ ?_⟩
    simp only [StateT.run_map,refused]; rfl
  · let effect := Open.effect k R arg.toRequest ch
    have tableFound : k.fileTables.get? task.fileTable = some table := by
      simpa only [KernelData.currentFileTable?,ht,Option.bind_some,KernelData.fileTable?] using hf
    have facts : SecureOpenResult k effect.value effect.kernel ∧ effect.kernel.allKvmReferenced = true ∧
        effect.kernel.currentTask?.isSome = true := by
      cases ch with
      | failed errno fail =>
        have same : (Open.effect k R arg.toRequest (.failed errno fail)).kernel = k := by
          cases fail <;> first | rfl | exact (noCreation (k := k) (R := R) no _ _ _ _ (by assumption)).elim
                                | exact (Bool.false_ne_true ((noTruncate _).symm.trans ‹_ = true›)).elim
        exact ⟨.error errno rfl same (open_failure_restart fail), same ▸ refs,
          by rw [show effect.kernel = k from same,ht]; rfl⟩
      | created res path copied par name md found inode fresh => exact (noCreation no _ _ _ _ found).elim
      | openedExisting res path copied id md found after target kernel opened =>
        obtain ⟨hKernel,disarmed⟩ := openTarget_kept opened
        subst kernel
        let file : OpenFile := ⟨target,0,Open.openStatus arg.toRequest.flags⟩
        have update : effect.kernel = k.installOpenFile task.fileTable res.descriptor file false := by
          change (if arg.toRequest.truncates (k.fileSystem.isDeviceNode id) && md.kind == .regular then
            k.truncateFile id 0 R.credentials else k).installOpenFile R.fileTableId _ _ _ = _
          rw [noTruncate _]
          have clo : (arg.toRequest.flags &&& OpenFlags.O_CLOEXEC != 0) = false := by
            rw [ag]; change ((Open.Arguments.toRequest ⟨0,devNullFlags,0⟩).flags &&& OpenFlags.O_CLOEXEC != 0) = false
            decide +kernel
          rw [clo]; rfl
        have lim : limit < 2^64 := by
          change (proc.limits.get? RLIMIT_NOFILE).map _ = some limit at hl
          obtain ⟨l,_,rfl⟩ := Option.map_eq_some_iff.mp hl
          exact l.soft.isLt
        have lo := lowest_parts res.lowest
        have bound : res.descriptor < limit := lo.1
        have fd : effect.value.toNat = res.descriptor := Nat.mod_eq_of_lt (Nat.lt_trans bound lim)
        have restart : Errno.restartCode? effect.value = none :=
          open_effect_restart (fun r => VM.open_descriptor_bound R _ rfl lb r) _
        refine ⟨.installed task table proc limit file ht hf hp hl (fd ▸ res.lowest) (disarmed ..) (fd ▸ update)
          restart,?_,?_⟩
        · rw [update]; exact secureInstall_referenced tableFound lo.2.1 refs
        · rw [update]; change k.currentTask?.isSome = true; rw [ht]; rfl
    have run := acceptedChoice arg _ _ _ _ _ _ ht hp hl hs hf hfs (access _ hs) answers rest R ch rfl ran
    have grown := growingStacks_run_ok _ ⟨k,answers,[],none,profileCpu⟩ _ _ run
    have body : (Outcome.returns <$> growingStacks (Open.execute arg)).run ⟨k,answers,[],none,profileCpu⟩ =
        .ok (.returns effect.value,⟨effect.kernel,rest,[],none,profileCpu⟩) := by
      rw [StateT.run_map,grown]; rfl
    exact runOutcome_release_every _ facts.1 body facts.2.1 facts.2.2

def missingStdFds (table : FileTable) : Nat :=
  (List.range 3).countP fun i => (table.descriptors.get? i).isNone

theorem InitLibcCall.missingStdFds_le_nvalCount {c : InitLibcCall} {k dst : KernelData}
    {value : BitVec 64} {code : CodeMap} {args : RawArguments} {space : AddressSpace}
    {limit : ResourceLimit} {bytes : List UInt8} {rd : Poll.Entry → PollReadiness}
    (input : c.StdPollInput k) (argsAt : c.PollArgs args)
    (ready : PollReady k args space limit bytes rd) (wr : Writable code k c.frame 24)
    {answers : List Answer} (ran : Syscalls.execute k Poll.number args answers profileCpu =
      .ok ⟨.returns value,dst,[]⟩) (ok : (value.setWidth 32).msb = false) :
    ∃ table, dst.currentFileTable? = some table ∧ missingStdFds table ≤ c.nvalCount dst := by
  obtain ⟨_,sel,pfd⟩ := input
  obtain rfl := Option.some.inj (ready.spaceFound.symm.trans sel)
  have addr := argsAt.1
  have count : (args.arg2.setWidth 32).toNat = 3 := by rw [argsAt.2.1]; rfl
  have inputBytes := ready.entries
  rw [addr,count,pfd] at inputBytes
  cases inputBytes
  obtain ⟨table,ht,reads,_⟩ := ready.table
  rw [count] at reads
  obtain ⟨e,rejected⟩ | ⟨v,k',outcome,accepted⟩ := poll_every (cpu := profileCpu) k args answers ready
  · rw [ran] at rejected; cases rejected
  · rw [ran] at accepted
    cases accepted
    rw [addr,count] at outcome
    obtain ⟨b,same⟩ := outcome.backing
    refine ⟨table,same ▸ ht,?_⟩
    change _ ≤ ((List.range 3).filter _).length
    rw [← List.countP_eq_length_filter]
    apply List.countP_mono_left
    intro i hi closed
    exact decide_eq_true (c.nval_of_closed sel wr reads outcome ok i (List.mem_range.mp hi)
      (Option.isNone_iff_eq_none.mp closed))

private theorem errno_msb (e : Errno) : e.result.msb = true := by
  obtain ⟨n,lo,hi⟩ := e
  cases n with
  | zero => contradiction
  | succ n =>
    change (BitVec.ofInt 64 (Int.negSucc n)).msb = true
    rw [BitVec.ofInt_negSucc_eq_not_ofNat,BitVec.msb_not, show decide (0 < 64) = true from rfl, Bool.true_and, Bool.not_eq_true',
      BitVec.msb_eq_false_iff_two_mul_lt,BitVec.toNat_ofNat]
    omega

private theorem missingStdFds_insert {t : FileTable} {fd limit : Nat} (e : DescriptorEntry)
    (low : FileTable.LowestFree t limit 0 fd) :
    missingStdFds (t.insert fd e) = missingStdFds t - 1 := by
  obtain ⟨_,free,below⟩ := lowest_parts low
  have part (t : FileTable) : missingStdFds t = (List.countP (fun i => (t.descriptors.get? i).isNone) [0,1,2]) := rfl
  have occupied (i : Nat) (hi : i < fd) : (t.descriptors.get? i).isNone = false :=
    by simpa using below i hi
  rw [part,part]
  simp only [List.countP_cons,List.countP_nil,inserted_entry]
  rcases (by omega : fd = 0 ∨ fd = 1 ∨ fd = 2 ∨ 2 < fd) with h | h | h | h
  · subst fd; rw [free]; simp
  · subst fd; rw [free]; simp
  · subst fd; rw [free]; simp; omega
  · have h0 : fd ≠ 0 := by omega
    have h1 : fd ≠ 1 := by omega
    have h2 : fd ≠ 2 := by omega
    simp only [h0,h1,h2,↓reduceIte,occupied 0 (by omega),occupied 1 (by omega),occupied 2 h]
    decide

theorem SecureOpenResult.success {k dst : KernelData} {value : BitVec 64}
    (h : SecureOpenResult k value dst) (ok : value.msb = false) :
    ∃ table proc limit table',
      k.currentFileTable? = some table ∧ k.currentProcess? = some proc ∧ (Open.nofileLimit proc).toOption = some limit ∧
      FileTable.LowestFree table limit 0 value.toNat ∧ dst.currentFileTable? = some table' ∧
      ((table'.descriptors.get? value.toNat).bind fun d => dst.openFiles.openFiles.get? d.openFileId).isSome ∧
      missingStdFds table' = missingStdFds table - 1 := by
  cases h with
  | error errno eq _ => rw [eq,errno_msb] at ok; contradiction
  | installed task table proc limit file ht hf hp hl low _ updated =>
    subst dst
    let e : DescriptorEntry := ⟨k.freshOpenFile,false⟩
    have current : (k.installOpenFile task.fileTable value.toNat file false).currentTask? = some task := ht
    have selected : k.fileTables.get? task.fileTable = some table := by
      simpa only [KernelData.currentFileTable?,ht,Option.bind_some,KernelData.fileTable?] using hf
    refine ⟨table,proc,limit,table.insert value.toNat e,hf,hp,hl,low,?_,?_,missingStdFds_insert e low⟩
    · simp only [KernelData.currentFileTable?,current,Option.bind_some]
      change (_ : KernelData).fileTables.get? _ = _
      rw [installed_tables,ite_eq_left rfl,selected]; rfl
    · rw [inserted_entry,ite_eq_left rfl,Option.bind_some,installed_files,ite_eq_left rfl]; rfl

structure SecureOpenAt (s : InitLibcSyms) (k : KernelData) : Prop where
  ready : DevNullOpenReady k s.devNull 0
  path : ∀ space, k.currentSpace? = some space →
    OpenPathAccess k space (Open.Arguments.toRequest ⟨s.devNull,devNullFlags,0⟩)
  referenced : k.allKvmReferenced = true

theorem SecureStartReady.openAt {s : InitLibcSyms} {c : InitLibcCall} {tlsWrites}
    (h : SecureStartReady s c tlsWrites) :
    SecureOpenAt s c.mem := ⟨h.opens.mode 0,fun sp hs => (h.pathAccess sp hs).devNull_mode 0,h.kvm⟩

theorem SecureOpenAt.reply_exists {s : InitLibcSyms} {k : KernelData} {a : RawArguments}
    (h : SecureOpenAt s k) (args : DevNullOpenArgs s a) :
    ∃ answers, Syscalls.execute k Open.number a answers profileCpu = .ok ⟨.returns Errno.ENOMEM.result,k,[]⟩ := by
  let arg := Open.Arguments.decode a
  let packet : List Answer := [.error Errno.ENOMEM,.flag false,.flag false,.flag false]
  have ag : arg = ⟨s.devNull,devNullFlags,a.arg3⟩ := by
    obtain ⟨one,two⟩ := args; simp [arg,Open.Arguments.decode,one,two]
  obtain ⟨task,proc,limit,space,table,fs,ht,hp,hl,hs,hf,hfs,_,_⟩ := h.ready
  let R : Open.Resources := ⟨space,table,fs,task.credentials,task.fileTable,limit,k.descriptorCeilingNat⟩
  have access : OpenPathAccess k space arg.toRequest := ag ▸ (h.path space hs).devNull_mode a.arg3
  have valid : arg.toRequest.flagsValid = true := by
    rw [ag]; change (Open.Arguments.toRequest ⟨0,devNullFlags,0⟩).flagsValid = true; decide +kernel
  have modeled : arg.toRequest.hasUnmodeledFlags = false := by
    rw [ag]; change (Open.Arguments.toRequest ⟨0,devNullFlags,0⟩).hasUnmodeledFlags = false; decide +kernel
  obtain ⟨_,ran⟩ := open_preparation_failure (growths := some []) (cpu := profileCpu) k R arg.toRequest valid modeled
  have run : (Open.execute arg).run ⟨k,packet,[],some [],profileCpu⟩ =
      .ok (Errno.ENOMEM.result,⟨k,[],[],some [],profileCpu⟩) := by
    rw [open_run _ _ _ _ _ _ _ ht hp hl hs hf hfs access,StateT.run_bind,ran]; rfl
  have grown := growingStacks_run_ok _ ⟨k,packet,[],none,profileCpu⟩ _ _ run
  have body : (Outcome.returns <$> growingStacks (Open.execute arg)).run ⟨k,packet,[],none,profileCpu⟩ =
      .ok (.returns Errno.ENOMEM.result,⟨k,[],[],none,profileCpu⟩) := by rw [StateT.run_map,grown]; rfl
  exact ⟨packet,runOutcome_release_returns _ _ _ _ _ body h.referenced (by rw [ht]; rfl)⟩

theorem SecureOpenResult.effects {k dst : KernelData} {v : BitVec 64}
    (h : SecureOpenResult k v dst) :
    dst.current = k.current ∧ dst.tasks = k.tasks ∧ dst.spaces = k.spaces ∧
    dst.backing = k.backing ∧ dst.processes = k.processes ∧ armedCount dst = armedCount k := by
  cases h with
  | error _ _ eq => subst dst; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | installed task tab proc lim f ht selected _ _ low disarmed eq =>
    subst dst
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
    apply Std.TreeMap.Equiv.size_eq (t₁ := armedTimers _) (t₂ := armedTimers _)
    apply Std.TreeMap.Equiv.of_forall_constGet?_eq
    intro q
    rw [armedTimers,armedTimers,Std.TreeMap.getElem?_filter',Std.TreeMap.getElem?_filter',
      ←Std.TreeMap.get?_eq_getElem?,←Std.TreeMap.get?_eq_getElem?,installed_files]
    split <;> rename_i eq
    · subst q
      simp only [freshOpenFile_get? k, Option.filter_none, Option.filter_some, disarmed,
        Bool.false_eq_true, ↓reduceIte]
    · rfl

theorem SecureOpenAt.returned {s : InitLibcSyms} {r : KernelState × Decision} {v : BitVec 64}
    {dst : KernelData} (atCall : SecureOpenAt s r.1.external)
    (call : CallReplied r.1 r.2 Open.number (DevNullOpenArgs s) v dst) : SecureOpenResult r.1.external v dst := by
  obtain ⟨a,args,_,answers,_,ran⟩ := call
  have path : ∀ sp, r.1.external.currentSpace? = some sp → OpenPathAccess r.1.external sp (Open.Arguments.decode a).toRequest := by
    intro sp hs
    obtain ⟨one,two⟩ := args
    simpa only [Open.Arguments.decode,one,two] using (atCall.path sp hs).devNull_mode a.arg3
  rcases secureOpen_every args (atCall.ready.mode a.arg3) path atCall.referenced answers with
    ⟨_,rejected⟩ | ⟨_,_,effect,ret⟩
  · rw [ran] at rejected; cases rejected
  · rw [ran] at ret; cases ret; exact effect

theorem InitLibcCall.SecureOpens.stdFdsOpen {s : InitLibcSyms} {before last : KernelData}
    {opens : List (KernelState × Decision)} (history : InitLibcCall.SecureOpens s before opens last)
    (pending : ∀ r ∈ opens, SecureOpenAt s r.1.external) {table : FileTable}
    (selected : before.currentFileTable? = some table) (enough : missingStdFds table ≤ opens.length) :
    StdFdsOpen last := by
  induction opens generalizing before table with
  | nil =>
    have endEq : last = before := history
    refine ⟨table,endEq ▸ selected,?_⟩
    intro d hd
    have zero : missingStdFds table = 0 := by simpa using enough
    have full := List.countP_eq_zero.mp zero d (List.mem_range.mpr hd)
    cases h : table.descriptors.get? d with
    | none => exact (full (by rw [h]; rfl)).elim
    | some e => exact ⟨_,rfl⟩
  | cons r rs ih =>
    obtain ⟨t,proc,lim,v,k',prior,actual,_,_,call,ok,_,_,_,_,rest⟩ := history
    obtain ⟨t',_,_,next,ht,_,_,_,hnext,_,drops⟩ := ((pending r List.mem_cons_self).returned call).success ok
    cases Option.some.inj (selected.symm.trans prior)
    cases Option.some.inj (actual.symm.trans ht)
    exact ih rest (fun q hq => pending q (List.mem_cons_of_mem _ hq)) hnext
      (by simp only [List.length_cons] at enough; omega)

theorem InitLibcCall.stdPollBytes_of_words {c : InitLibcCall} {k : KernelData}
    {space : AddressSpace} {bytes : List UInt8} (selected : k.currentSpace? = some space)
    (low : c.frame.toNat + 24 ≤ Memory.userLimit)
    (words : ∀ j < 3, memLoad k (c.frame + BitVec.ofNat 64 (8*j)) 64 = BitVec.ofNat 64 j)
    (read : pollEntries? k space c.frame.toNat 3 = some bytes) : bytes = stdPollBytes := by
  simp only [pollEntries?] at read
  split at read <;> try contradiction
  simp only [AddressSpace.readBytes,Option.bind_eq_bind,guard] at read
  split at read <;> try contradiction
  simp only [Option.bind_some,Option.pure_def,Option.some.injEq] at read
  subst bytes
  apply List.ext_getElem
  · rfl
  · intro i hi _
    rw [List.getElem_map,List.getElem_range]
    have bound : i < 24 := by simpa using hi
    have j : i/8 < 3 := by omega
    have addr : c.frame + BitVec.ofNat 64 (8*(i/8)) + BitVec.ofNat 64 (i%8) =
        c.frame + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc,← BitVec.ofNat_add]; congr 2; omega
    have byte := storedByte_memLoad k (c.frame + BitVec.ofNat 64 (8*(i/8))) (n := 64) (i%8) (by omega)
    rw [words _ j,addr,memByte_kernel _ _ (by rw [LinuxUserProofs.toNat_add_ofNat low bound]; omega),
      LinuxUserProofs.toNat_add_ofNat low bound,←Memory.readByte_eq] at byte
    have closed : ∀ z : Fin 24, storedByte (BitVec.ofNat 64 (z.val/8)) (z.val%8) = stdPollBytes[z.val] := by
      decide +kernel
    rw [closed ⟨i,bound⟩] at byte
    simpa only [Machine.Platform.readByte,selected] using byte.symm

theorem InitLibcCall.stdPollInput_of_words {c : InitLibcCall} {k : KernelData}
    (readable : SecurePollReadable k c.frame)
    (words : ∀ j < 3, memLoad k (c.frame + BitVec.ofNat 64 (8*j)) 64 = BitVec.ofNat 64 j) :
    c.StdPollInput k := by
  obtain ⟨range,space,selected,mapped⟩ := readable
  have bound : c.frame.toNat + 24 ≤ AddressSpace.userAddressLimit := by
    change (_ && _) = true at range
    simp only [Bool.and_eq_true,decide_eq_true_eq] at range
    omega
  let bytes := (List.range 24).map fun i => UInt8.ofBitVec (memLoad k (c.frame + BitVec.ofNat 64 i) 8)
  have len : bytes.length = 24 := by simp [bytes]
  have full := (readPrefix_of_memLoad (bytes := bytes) selected (len ▸ bound)
    (fun i hi => by
      obtain ⟨m,page,atPage,perm,cell,alloc⟩ := mapped i (len ▸ hi)
      exact ⟨m,atPage,perm,by rw [cell]; exact decide_eq_true alloc⟩)
    (fun i hi => by simp [bytes])).1
  rw [len] at full
  have actual : ∃ bs, pollEntries? k space c.frame.toNat 3 = some bs := by
    simp only [pollEntries?,show 8 * 3 = 24 from rfl,range,↓reduceIte,AddressSpace.readBytes,full,
      beq_self_eq_true,guard,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    exact ⟨_,rfl⟩
  obtain ⟨bs,read⟩ := actual
  have user : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  exact ⟨space,selected, c.stdPollBytes_of_words selected (Nat.le_trans bound user) words read ▸ read⟩

theorem gap_of_openTarget_map {k k' : KernelData} {R R' : Open.Resources} {req : Open.Request}
    (h : OpenNoGap k R req)
    (prep : Open.prepare k' R' req = Open.prepare k R req)
    (lookup : ∀ p, Open.lookup k' R' req p = Open.lookup k R req p)
    (update : KernelData → KernelData) (eq : k' = update k) (host : k'.hostFacts.kvm = k.hostFacts.kvm)
    (truncation : OpenTruncationNoGap k' R' req := by
      apply OpenTruncateTargets.of_no_truncate
      intro device
      exact devNull_noTruncate 0 0 device)
    (interpreters : k'.interpreterMapped = k.interpreterMapped := by rfl)
    (minor : k'.hostFacts.nsmMinor = k.hostFacts.nsmMinor := by rfl) :
    OpenNoGap k' R' req := by
  rw [OpenNoGap,prep]
  refine ⟨h.1,fun p ready why => lookup p ▸ h.2.1 p ready why,?_,truncation,
    fun file => by rw [interpreters]; exact h.2.2.2.2 file⟩
  intro p ready id md got why
  rw [lookup p] at got
  subst k'
  rw [openTarget_mapKernel k update host minor]
  cases old : Open.openTarget k req id md with
  | error e => exact (h.2.2.1 p ready id md got e old).elim
  | ok pair => simp [Except.map]

theorem SecureOpenAt.afterReply {s : InitLibcSyms} {k dst : KernelData} {v : BitVec 64}
    (h : SecureOpenAt s k) (res : SecureOpenResult k v dst) : SecureOpenAt s dst := by
  cases res with
  | error _ _ eq => exact eq ▸ h
  | installed task t proc lim f ht htab hp hl low _ eq _ =>
    subst dst
    obtain ⟨task',proc',lim',sp,t',fs,ht',hp',hl',hs,htab',hf,lb,gap⟩ := h.ready
    cases Option.some.inj (ht.symm.trans ht')
    cases Option.some.inj (hp.symm.trans hp')
    cases Option.some.inj (hl.symm.trans hl')
    cases Option.some.inj (htab.symm.trans htab')
    have select : k.fileTables.get? task.fileTable = some t := by
      simpa only [KernelData.currentFileTable?,ht,Option.bind_some,KernelData.fileTable?] using htab
    have free := (lowest_parts low).2.1
    let u := k.installOpenFile task.fileTable v.toNat f false
    let newTable := t.insert v.toNat ⟨k.freshOpenFile,false⟩
    have newSelect : u.currentFileTable? = some newTable := by
      simp only [KernelData.currentFileTable?,show u.currentTask? = some task from ht,Option.bind_some]
      change u.fileTables.get? _ = _
      rw [installed_tables,ite_eq_left rfl,select]; rfl
    refine ⟨⟨task,proc,lim,sp,newTable,fs,ht,hp,hl,hs,newSelect,hf,lb,?_⟩,?_,
      secureInstall_referenced select free h.referenced⟩
    · exact gap_of_openTarget_map gap rfl (fun _ => rfl) (fun a => a.installOpenFile task.fileTable v.toNat f false) rfl rfl
    · intro space same
      exact h.path space same

theorem SecureOpenAt.expiryKeeps (s : InitLibcSyms) : ExpiryKeeps (SecureOpenAt s) := by
  intro k file opened state dl tm found target _ h
  let u := expiredKernel k file state dl tm
  obtain ⟨t,p,l,sp,tab,fs,ht,hp,hl,hs,hf,hfs,lb,gap⟩ := h.ready
  refine ⟨⟨t,p,l,sp,tab,fs,ht,hp,hl,hs,hf,hfs,lb,?_⟩,?_,
    allKvmReferenced_expiredKernel dl tm found target h.referenced⟩
  · exact gap_of_openTarget_map gap rfl (fun _ => rfl) (fun x => expiredKernel x file state dl tm) rfl rfl
  · intro space same
    exact h.path space same

theorem SecureOpenAt.phase {s : InitLibcSyms} {k dst : KernelData} {tid : Tid}
    (h : SecureOpenAt s k) (cur : k.current = some tid) (phase : PhaseChanged k dst tid) :
    SecureOpenAt s dst := by
  obtain ⟨task,p,ft,oldWait,newWait,rfl⟩ := phase
  let u := k.setTask tid {task with phase := p}
  have ht : k.currentTask? = some task := by simp [KernelData.currentTask?,cur,ft]
  have ht' : u.currentTask? = some {task with phase := p} := by simp [u,KernelData.currentTask?,cur,task?_setTask]
  have sp : u.currentSpace? = k.currentSpace? := by simp only [KernelData.currentSpace?,ht,ht']; rfl
  have pr : u.currentProcess? = k.currentProcess? := by simp only [KernelData.currentProcess?,ht,ht']; rfl
  have tab : u.currentFileTable? = k.currentFileTable? := by simp only [KernelData.currentFileTable?,ht,ht']; rfl
  have fs : u.currentFsContext? = k.currentFsContext? := by simp only [KernelData.currentFsContext?,ht,ht']; rfl
  obtain ⟨t,proc,l,space,table,ctx,ft',hp,hl,hs,hf,hfs,lb,gap⟩ := h.ready
  cases Option.some.inj (ht.symm.trans ft')
  refine ⟨⟨_,proc,l,space,table,ctx,ht',pr.trans hp,hl,sp.trans hs,tab.trans hf,fs.trans hfs,lb,?_⟩,?_,
    (allKvmReferenced_setTask _ _ _ _ ft oldWait newWait).trans h.referenced⟩
  · exact gap_of_openTarget_map gap rfl (fun _ => rfl) (fun x => x.setTask tid {task with phase := p}) rfl rfl
  · intro space same valid modeled
    have path := h.path space (sp.symm.trans same) valid modeled
    dsimp only at path ⊢
    split at path <;> rename_i he <;> rw [show (k.setTask tid {task with phase := p}).backing = k.backing from rfl,he]
    · exact path.setPhase cur ft p
    · exact fun word => (path word).setPhase cur ft p

theorem CallsKeptApart.refl {a : KernelData} {t : Tid} {task : Task} (found : a.task? t = some task)
    (w : List Range) : CallsKeptApart a a t id w := by
  refine ⟨⟨task,task.phase,a,found,?_,rfl⟩,fun _ _ _ => rfl⟩
  change TimersExpired (a.setTask t task) a
  rw [setTask_of_found found]
  exact .refl _

theorem CallsKeptApart.current {a b : KernelData} {t u w} (h : CallsKeptApart a b t u w) :
    b.current = a.current := by
  obtain ⟨⟨_,_,k,_,times,back⟩,_⟩ := h
  rw [back]
  exact (TimersExpired.memory times).2.2.1

theorem CallsKeptApart.currentSpace {a b : KernelData} {t w} (h : CallsKeptApart a b t id w)
    (cur : a.current = some t) : b.currentSpace? = a.currentSpace? := by
  obtain ⟨⟨task,_,k,found,times,back⟩,_⟩ := h
  rw [back]
  exact (TimersExpired.memory times).1.trans (currentSpace_setTask _ _ task _ cur found rfl)

theorem CallsKeptApart.timers {a b c : KernelData} {t u w} (h : CallsKeptApart a b t u w)
    (hist : TimersExpired b c) : CallsKeptApart a c t u w :=
  ExpiryKeeps.along (P := fun m => CallsKeptApart a m t u w)
    (fun _ file opened st dl tm hf ht hd kept => CallsKeptApart.expiredKernel kept file opened st dl tm hf ht hd)
    hist h

theorem CallsKeptApart.phase {a b c : KernelData} {t w} (h : CallsKeptApart a b t id w)
    (ph : PhaseChanged b c t) (cur : a.current = some t) : CallsKeptApart a c t id w := by
  have mem := PhaseChanged.memory ph (h.current.trans cur)
  obtain ⟨⟨task,p,k,found,times,back⟩,bytes⟩ := h
  obtain ⟨now,q,ready,_,_,rfl⟩ := ph
  obtain ⟨bk,rfl⟩ : ∃ x, b = {k with backing := x} := ⟨_,back⟩
  have tasks := (TimersExpired.memory times).2.2.2
  have nowEq : (a.setTask t {task with phase := p}).task? t = some now :=
    (congrArg (fun tbl => tbl.get? t) tasks).symm.trans ready
  rw [task?_setTask, ite_eq_left rfl] at nowEq
  cases nowEq
  refine ⟨⟨task,q,k.setTask t {task with phase := q},found,?_,rfl⟩,fun x low apart =>
    (memLoad_of_memory mem.1 mem.2 x 64).trans (bytes x low apart)⟩
  have lifted := times.mapKernel (fun z => z.setTask t {task with phase := q}) (fun _ => rfl)
    (fun z file st dl tm => ⟨tm, (expiredKernel_setTask ..).symm⟩)
  rw [setTask_setTask_of_present found] at lifted
  exact lifted

theorem CallsKeptApart.of_phase {a b : KernelData} {t} (ph : PhaseChanged a b t)
    (cur : a.current = some t) : CallsKeptApart a b t id [] :=
  wrapper_after_call ph (.refl _) (KeptApart.refl b []) cur

theorem CallsKeptApart.stored {a b c : KernelData} {t w w'} (h : CallsKeptApart a b t id w)
    (cur : a.current = some t) (bytes : KeptApart b c w') : CallsKeptApart a c t id (w ++ w') := by
  have view : Memory.space b = Memory.space a := congrArg (fun o => o.getD {}) (h.currentSpace cur)
  obtain ⟨⟨task,p,k,found,times,back⟩,kept⟩ := h
  obtain ⟨bk',rfl⟩ := bytes.1
  refine ⟨⟨task,p,k,found,times,?_⟩,fun x low apart => ?_⟩
  · obtain ⟨bk,rfl⟩ : ∃ y, b = {k with backing := y} := ⟨_,back⟩
    rfl
  · exact (bytes.2 x low fun r hr => Apart.of_space view (apart r (List.mem_append_right _ hr))).trans
      (kept x low fun r hr => apart r (List.mem_append_left _ hr))

theorem CallsKeptApart.after_kept {a b c : KernelData} {t u w w'} (bytes : KeptApart a b w)
    (h : CallsKeptApart b c t u w') : CallsKeptApart a c t u (w ++ w') := by
  obtain ⟨bk,rfl⟩ := bytes.1
  obtain ⟨⟨task,p,k,found,times,back⟩,kept⟩ := h
  refine ⟨⟨task,p,{k with backing := a.backing},found,
    times.mapKernel (fun z => {z with backing := a.backing}) (fun _ => rfl) (fun _ _ _ _ tm => ⟨tm,rfl⟩),?_⟩,
    fun x low apart => ?_⟩
  · obtain ⟨cb,rfl⟩ : ∃ y, c = {k with backing := y} := ⟨_,back⟩
    rfl
  · exact (kept x low fun r hr => Apart.of_space bytes.space (apart r (List.mem_append_right _ hr))).trans
      (bytes.2 x low fun r hr => apart r (List.mem_append_left _ hr))

theorem SecureOpenResult.secureOpens_cons {s : InitLibcSyms} {before dst last : KernelData}
    {r : KernelState × Decision} {rest : List (KernelState × Decision)} {v : BitVec 64}
    (carry : before.currentFileTable? = r.1.external.currentFileTable?)
    (files : InitLibcCall.SecureFilesKept before r.1.external)
    (calls : ∃ t, CallsKeptApart before r.1.external t id [])
    (call : CallReplied r.1 r.2 Open.number (DevNullOpenArgs s) v dst)
    (res : SecureOpenResult r.1.external v dst) (ok : v.msb = false)
    (tail : InitLibcCall.SecureOpens s dst rest last) :
    InitLibcCall.SecureOpens s before (r :: rest) last := by
  obtain ⟨tab,proc,lim,tab',ht,hp,hl,low,ht',installed,_⟩ := res.success ok
  exact ⟨tab,proc,lim,v,dst,carry.trans ht,ht,hp,hl,call,ok,low,⟨tab',ht',installed⟩,files,calls,tail⟩

theorem InitLibcCall.SecureOpens.kept {s : InitLibcSyms} {before last : KernelData}
    {opens : List (KernelState × Decision)} (history : InitLibcCall.SecureOpens s before opens last)
    (pending : ∀ r ∈ opens, SecureOpenAt s r.1.external) :
    (∀ id t, before.fileTables.get? id = some t → ∃ t', last.fileTables.get? id = some t' ∧
      ∀ d e, t.descriptors.get? d = some e → t'.descriptors.get? d = some e) ∧
    (∀ id, (before.openFiles.openFiles.get? id).isSome → (last.openFiles.openFiles.get? id).isSome) := by
  induction opens generalizing before with
  | nil =>
    have eq : last = before := history
    subst last
    exact ⟨fun _ _ h => ⟨_,h,fun _ _ h => h⟩,fun _ h => h⟩
  | cons r rs ih =>
    obtain ⟨_,_,_,v,dst,_,_,_,_,call,ok,_,_,carry,_,rest⟩ := history
    obtain ⟨tailTables,tailFiles⟩ := ih rest (fun q hq => pending q (List.mem_cons_of_mem _ hq))
    have atCall := pending r List.mem_cons_self
    cases atCall.returned call with
    | error errno eq _ => rw [eq,errno_msb] at ok; contradiction
    | installed task tab proc lim f ht selected _ _ low _ eq =>
      subst dst
      have tableFound : r.1.external.fileTables.get? task.fileTable = some tab := by
        simpa only [KernelData.currentFileTable?,ht,Option.bind_some,KernelData.fileTable?] using selected
      obtain ⟨files,tables⟩ := secureInstall_kept (file := f) (clo := false) tableFound (lowest_parts low).2.1
      constructor
      · intro id old found
        obtain ⟨mid,m,entries⟩ := tables id old (carry.2.2.1 ▸ found)
        obtain ⟨final,z,toFinal⟩ := tailTables id mid m
        exact ⟨final,z,fun d e atFd => toFinal d e (entries d e atFd)⟩
      · intro id pres
        obtain ⟨old,hf⟩ := Option.isSome_iff_exists.mp ((carry.openFile id) ▸ pres)
        exact tailFiles id (Option.isSome_iff_exists.mpr ⟨old,files id old hf⟩)

theorem InitLibcCall.stdFdsOpen_of_replies {s : InitLibcSyms} {c : InitLibcCall} {k kp last out : KernelData}
    {v : BitVec 64} {code : CodeMap} {a : RawArguments} {space : AddressSpace} {limit : ResourceLimit}
    {bytes : List UInt8} {rd : Poll.Entry → PollReadiness} {answers : List Answer}
    (input : c.StdPollInput k) (args : c.PollArgs a) (ready : PollReady k a space limit bytes rd)
    (wr : Writable code k c.frame 24) (ran : Syscalls.execute k Poll.number a answers profileCpu = .ok ⟨.returns v,kp,[]⟩)
    (ok : (v.setWidth 32).msb = false) {opens : List (KernelState × Decision)}
    (count : opens.length = c.nvalCount kp) (history : InitLibcCall.SecureOpens s kp opens last)
    (pending : ∀ r ∈ opens, SecureOpenAt s r.1.external) (finalTable : out.currentFileTable? = last.currentFileTable?) :
    StdFdsOpen out := by
  obtain ⟨t,ht,missing⟩ := c.missingStdFds_le_nvalCount input args ready wr ran ok
  obtain ⟨table,selected,full⟩ := history.stdFdsOpen pending ht (count ▸ missing)
  exact ⟨table,finalTable.trans selected,full⟩

end LinuxUserProofs.Musl
