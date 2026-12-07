import LinuxUserProofs.Musl.InitLibc

namespace LinuxUserProofs.Musl.InitLibc

namespace NameWalk

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.VM LinuxUserProofs.Musl.LibcStartMain.Generated.Fn.__init_libc

private abbrev atBlock (b : Nat) (body : Body KernelData) (v : Values Value Reg.count)
    (m : KernelData) (stack : List (Frame KernelData)) : Thread KernelData :=
  ⟨"__init_libc", b, 0, ⟨v, body, m⟩, stack⟩

private theorem jump {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (label next : Nat)
    (body target : Body KernelData) (hb : (ir π).blocks next = some target)
    (v : Values Value Reg.count) {w : Values Value Reg.count} (m : KernelData) {m' : KernelData}
    (stack : List (Frame KernelData))
    (eval : body.eval (dialect img.code) v m = .jump ⟨.local next, w, m'⟩) :
    StepsN img (max 1 ((ir π).counts label).length) (atBlock label body v m stack)
      (atBlock next target w m' stack) := by
  have step : (atBlock label body v m stack).blockStep img = .next (atBlock next target w m' stack) := by
    rw [Thread.blockStep_enter hf, eval, Thread.transfer_jump_local, Thread.enter_of_blocks hf hb]
    rfl
  exact StepsN.of_blockStep hf step

private abbrev live := (4 :: 9 :: calleeSaved)

private def liveValues (v : Values Value Reg.count) := live.map (v[·])

private theorem preserved {v w : Values Value Reg.count} (h : liveValues w = liveValues v) :
    RegistersPreserved live v w := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hi
  simpa only [liveValues,List.getElem_map] using
    List.getElem_of_eq h (i := j) (by simpa only [liveValues,List.length_map] using hj)

private def slashOffset (bytes : List UInt8) (i : Nat) :=
  (((List.range i).filter fun j => bytes[j]? = some 47).getLast?.map (· + 1)).getD 0

private theorem slashOffset_succ (bytes : List UInt8) (i : Nat) (h : i < bytes.length) :
    slashOffset bytes (i+1) = if bytes[i] = 47 then i+1 else slashOffset bytes i := by
  simp only [slashOffset, List.range_succ, List.filter_append]
  split <;> rename_i eq <;> simp [List.getElem?_eq_getElem h,eq]

private theorem initial {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (placed : code.Placed π img.code)
    (v : Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData))
    (full : BitVec 64) (ptr : v[2].get 64 = full)
    (wf : Writable img.code m (π.sym "__progname_full") 8)
    (wn : Writable img.code m (π.sym "__progname") 8) :
    let m' := memStore (memStore m (π.sym "__progname_full") full) (π.sym "__progname") full
    ∃ w, StepsN img 6 (atBlock 12 (b12 π) v m stack) (atBlock 15 (b15 π) w m' stack) ∧
      w[0].get 64 = full+1 ∧ w[1].get 64 = π.sym "__progname" ∧ liveValues w = liveValues v := by
  have f : (π.rel32 code 5).signExtend 64 = _ :=
    (placed.abs32s_eq_sym (rl := ⟨0xb4,.abs32s,"__progname_full",0⟩) rfl rfl).trans (BitVec.add_zero _)
  have g : (π.rel32 code 6).signExtend 64 = _ :=
    (placed.abs32s_eq_sym (rl := ⟨0xbb,.abs32s,"__progname",0⟩) rfl rfl).trans (BitVec.add_zero _)
  refine ⟨?_,jump hf 12 15 _ _ rfl v m stack ?move,?_,?_,?_⟩
  case move =>
    rw [b12_eval]
    dsimp only
    rw [f,g,ptr,ite_eq_left wf,ite_eq_left (wn.memStore _ _)]
  all_goals rfl

private theorem advance {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π))
    (v : Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData))
    (x : UInt8) (rd : Readable m (v[0].get 64 - 1) 1)
    (read : memLoad m (v[0].get 64 - 1) 8 = x.toBitVec) (nz : x ≠ 0)
    (wr : Writable img.code m (v[1].get 64) 8) :
    let m' := if x = 47 then memStore m (v[1].get 64) (v[0].get 64) else m
    ∃ n w, n ≤ 8 ∧ StepsN img n (atBlock 15 (b15 π) v m stack) (atBlock 15 (b15 π) w m' stack) ∧
      w[0].get 64 = v[0].get 64 + 1 ∧ w[1] = v[1] ∧ liveValues w = liveValues v := by
  have flag : ¬(testFlags x.toBitVec).ZF.getD false = true := by
    change ¬(x.toBitVec == 0) = true
    simpa only [beq_iff_eq] using (fun h => nz (UInt8.toBitVec_inj.mp h) : x.toBitVec ≠ 0)
  obtain ⟨a, path, av, dest, char, liveA⟩ : ∃ a, StepsN img 3 (atBlock 15 (b15 π) v m stack)
      (atBlock 16 (b16 π) a m stack) ∧ a[0] = v[0] ∧ a[1] = v[1] ∧
      (a[2].get 64).setWidth 8 = x.toBitVec ∧ liveValues a = liveValues v := by
    refine ⟨?_,jump hf 15 16 _ _ rfl v m stack ?move,?_,?_,?_,?_⟩
    case move => rw [b15_eval, ite_eq_left rd, read, BitVec.and_self, ite_eq_right flag]
    all_goals first | rfl | (change (x.toBitVec.setWidth 64).setWidth 8 = _; simp)
  let m' := if x = 47 then memStore m (v[1].get 64) (v[0].get 64) else m
  obtain ⟨k,b,hk,test,bv,slot,liveB⟩ : ∃ k b, k ≤ 4 ∧ StepsN img k (atBlock 16 (b16 π) a m stack)
      (atBlock 14 (b14 π) b m' stack) ∧ b[0] = a[0] ∧ b[1] = a[1] ∧ liveValues b = liveValues a := by
    by_cases slash : x = 47
    · subst x
      obtain ⟨b,cmp,bv,slot,liveB⟩ : ∃ b, StepsN img 2 (atBlock 16 (b16 π) a m stack)
          (atBlock 17 (b17 π) b m stack) ∧ b[0] = a[0] ∧ b[1] = a[1] ∧ liveValues b = liveValues a := by
        refine ⟨?_,jump hf 16 17 _ _ rfl a m stack ?move,?_,?_,?_⟩
        case move => rw [b16_eval,char]; rfl
        all_goals rfl
      refine ⟨4,?_,by decide,cmp.trans (jump hf 17 14 _ _ rfl b m stack ?move),?_,?_,?_⟩
      case move =>
        rw [b17_eval]
        dsimp only
        rw [slot,bv,dest,av,ite_eq_left wr]
        rfl
      exact av.symm
      exact dest.symm
      exact liveB
    · have take : (!(cmpSpec x.toBitVec 47).ZF) = true := by
        rw [cmpSpec_ZF]
        simpa using (fun h => slash (UInt8.toBitVec_inj.mp h) : x.toBitVec ≠ 47)
      refine ⟨2,?_,by decide,jump hf 16 14 _ _ rfl a m stack ?move,?_,?_,?_⟩
      case move => rw [b16_eval,char,ite_eq_left take]; simp only [m',ite_eq_right slash]; rfl
      all_goals rfl
  refine ⟨3+k+1,?_,by omega,(path.trans test).trans (jump hf 14 15 _ _ rfl b m' stack ?move),?_,?_,?_⟩
  case move => rw [b14_eval]
  · change b[0].get 64 + 1 = _
    rw [bv,av]
  · exact slot.trans dest
  · exact liveB.trans liveA

private abbrev slots (π : Placement) : List Range :=
  [(π.sym "__progname_full",8),(π.sym "__progname",8)]

private theorem byteAt {π : Placement} {m out : KernelData} {full : BitVec 64}
    {bytes : List UInt8} (str : CStringAt m full bytes) (i : Nat) (hi : i ≤ bytes.length)
    (sf : Apart m full (bytes.length+1) (π.sym "__progname_full") 8)
    (sn : Apart m full (bytes.length+1) (π.sym "__progname") 8)
    (kept : LoadsKept m m out (slots π)) (back : ∃ b, out = {m with backing := b}) :
    let ptr := full + BitVec.ofNat 64 i
    Readable out ptr 1 ∧ memLoad out ptr 8 = memLoad m ptr 8 := by
  have pos := toNat_add_ofNat str.1.1 (i := i) (by omega)
  have rd := str.1.sub (b := full + BitVec.ofNat 64 i) (k := 1) (by omega) (by omega)
  have frame : KeptApart m out (slots π) := ⟨back,fun p => kept p 64⟩
  refine ⟨frame.readable rd, kept _ _ rd.1 ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | ht
  · exact (sf.symm.sub str.1.1 (by omega) (by change _ + 1 ≤ _; omega)).symm
  obtain rfl := List.mem_singleton.mp ht
  exact (sn.symm.sub str.1.1 (by omega) (by change _ + 1 ≤ _; omega)).symm

end NameWalk

open NameWalk
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.VM LinuxUserProofs.Musl.LibcStartMain.Generated.Fn.__init_libc

theorem nameWalk {img : Image KernelData} {π : Placement}
    (hf : img.func "__init_libc" = some (ir π)) (placed : code.Placed π img.code)
    (v : Values Value Reg.count) (m : KernelData) (stack : List (Frame KernelData))
    (full : BitVec 64) (bytes : List UInt8) (ptr : v[2].get 64 = full)
    (str : CStringAt m full bytes)
    (wf : Writable img.code m (π.sym "__progname_full") 8)
    (wn : Writable img.code m (π.sym "__progname") 8)
    (apart : Apart m (π.sym "__progname_full") 8 (π.sym "__progname") 8)
    (sf : Apart m full (bytes.length+1) (π.sym "__progname_full") 8)
    (sn : Apart m full (bytes.length+1) (π.sym "__progname") 8) :
    ∃ n w out, n ≤ 10 + 8*bytes.length ∧ StepsN img n (atBlock 12 (b12 π) v m stack)
      (atBlock 18 (b18 π) w out stack) ∧ RegistersPreserved (4 :: 9 :: calleeSaved) v w ∧
      memLoad out (π.sym "__progname_full") 64 = full ∧
      memLoad out (π.sym "__progname") 64 = full + BitVec.ofNat 64 (afterLastSlash bytes) ∧
      LoadsKept m m out [(π.sym "__progname_full",8),(π.sym "__progname",8)] ∧
      ∃ b, out = {m with backing := b} := by
  have loop (i : Nat) (hi : i ≤ bytes.length) :
      ∃ n w out, n ≤ 6 + 8*i ∧ StepsN img n (atBlock 12 (b12 π) v m stack)
        (atBlock 15 (b15 π) w out stack) ∧ w[0].get 64 = full + BitVec.ofNat 64 i + 1 ∧
        w[1].get 64 = π.sym "__progname" ∧ liveValues w = liveValues v ∧
        memLoad out (π.sym "__progname_full") 64 = full ∧
        memLoad out (π.sym "__progname") 64 = full + BitVec.ofNat 64 (slashOffset bytes i) ∧
        LoadsKept m m out (slots π) ∧ ∃ b, out = {m with backing := b} := by
    induction i with
    | zero =>
      let a := memStore m (π.sym "__progname_full") full
      let out := memStore a (π.sym "__progname") full
      obtain ⟨w,path,cur,slot,liveW⟩ := initial hf placed v m stack full ptr wf wn
      have f := KeptApart.store m (π.sym "__progname_full") full
      have g := KeptApart.store a (π.sym "__progname") full
      refine ⟨6,w,out,by decide,path,by simpa using cur,slot,liveW,?_,?_,?_,(f.trans g).1⟩
      · exact (memLoad_memStore_apart_kernel a full wf.1 (f.apart apart)).trans
          (memLoad_memStore_kernel img.code m _ rfl (by decide) full wf)
      · simpa only [slashOffset,List.range_zero,List.filter_nil,List.getLast?_nil,Option.map_none,
          Option.getD_none,BitVec.add_zero] using
          memLoad_memStore_kernel img.code a _ rfl (by decide) full (f.writable wn)
      · exact (LoadsKept.store rfl _ full).trans (LoadsKept.store f.space _ full)
    | succ i ih =>
      have inside : i < bytes.length := hi
      obtain ⟨n,w,out,bound,path,cur,slot,liveW,fullWord,nameWord,kept,back⟩ := ih (by omega)
      have frame : KeptApart m out (slots π) := ⟨back,fun p => kept p 64⟩
      have addr : w[0].get 64 - 1 = full + BitVec.ofNat 64 i := by rw [cur]; bv_omega
      obtain ⟨rd,read⟩ := byteAt str i (by omega) sf sn kept back
      obtain ⟨nz,byte⟩ := str.2.1 i inside
      have x : BitVec.ofNat 8 bytes[i].toNat = bytes[i].toBitVec := by
        simpa only [BitVec.setWidth_eq, UInt8.toNat_toBitVec] using BitVec.ofNat_toNat 8 bytes[i].toBitVec
      obtain ⟨k,u,cost,step,next,same,liveU⟩ := advance hf w out stack bytes[i] (addr ▸ rd)
        (addr ▸ read.trans (byte.trans x)) nz (slot ▸ frame.writable wn)
      let out' := if bytes[i] = 47 then memStore out (w[1].get 64) (w[0].get 64) else out
      refine ⟨n+k,u,out',by omega,path.trans step,?_,same ▸ slot,liveU.trans liveW,?_⟩
      · rw [next,cur,BitVec.ofNat_add,BitVec.add_assoc full]; rfl
      rw [slashOffset_succ bytes i inside]
      by_cases slash : bytes[i] = 47
      · simp only [out',ite_eq_left slash,slot,cur]
        refine ⟨(memLoad_memStore_apart_kernel out _ wf.1 (frame.apart apart)).trans fullWord,?_,?_,?_⟩
        · rw [memLoad_memStore_kernel img.code out _ rfl (by decide) _ (frame.writable wn),
              BitVec.ofNat_add, ← BitVec.add_assoc]
          rfl
        · intro p bits low away
          exact (memLoad_memStore_apart_kernel out _ low (frame.apart (away (π.sym "__progname",8) (List.Mem.tail _ (.head []))))).trans
            (kept p bits low away)
        · exact (frame.trans (KeptApart.store _ _ _)).1
      · simpa only [out',ite_eq_right slash] using And.intro fullWord ⟨nameWord,kept,back⟩
  obtain ⟨n,w,out,bound,path,cur,_,liveW,fullWord,nameWord,kept,back⟩ := loop bytes.length (Nat.le_refl _)
  have addr : w[0].get 64 - 1 = full + BitVec.ofNat 64 bytes.length := by rw [cur]; bv_omega
  obtain ⟨rd,read⟩ := byteAt str bytes.length (Nat.le_refl _) sf sn kept back
  obtain ⟨u,stop,liveU⟩ : ∃ u, StepsN img 3 (atBlock 15 (b15 π) w out stack)
      (atBlock 18 (b18 π) u out stack) ∧ liveValues u = liveValues w := by
    refine ⟨?_,jump hf 15 18 _ _ rfl w out stack ?move,?_⟩
    case move => rw [b15_eval,addr,ite_eq_left rd,read,str.2.2]; rfl
    rfl
  exact ⟨n+3,u,out,by omega,path.trans stop,preserved (liveU.trans liveW),fullWord,nameWord,kept,back⟩

end LinuxUserProofs.Musl.InitLibc
