import LinuxUserProofs.Process.KernelAccessPair
import LinuxUser.Syscalls.Files.Transfer

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

inductive ReadChoiceView where
  | failed (reason : ReadError)
  | transferred (count : Nat)
  | stopped (count : Nat)

def ReadChoiceView.value : ReadChoiceView → BitVec 64
  | .failed reason => reason.toErrno.result
  | .transferred n => BitVec.ofNat 64 n
  | .stopped n => if n = 0 then Errno.EFAULT.result else BitVec.ofNat 64 n

abbrev ReadChoice (k : KernelData) (c : ReadTransferContext) (pos : TransferPosition) :=
  TransferChoice .read pos ReadError (ReadTransferSuccess k c) (ReadTransferStopped k c)

def viewReadChoice {k c position} : ReadChoice k c position → ReadChoiceView
  | .failedBeforeTransfer e => .failed e
  | .transferred s => .transferred s.count.val
  | .stoppedDuringTransfer s => .stopped s.copied.val

inductive ReadPacketPair (position : TransferPosition) (j s : Syscalls.Context)
    (a b : ReadTransferContext) :
    Except Stop (ReadChoice j.kernel a position × Syscalls.Context) →
    Except Stop (ReadChoice s.kernel b position × Syscalls.Context) → Prop where
  | refused (e : Stop) : ReadPacketPair position j s a b (.error e) (.error e)
  | parsed {x y rest} (same : viewReadChoice x = viewReadChoice y) :
    ReadPacketPair position j s a b (.ok (x,{j with answers := rest})) (.ok (y,{s with answers := rest}))

local macro "read_branch" : tactic => `(tactic| first | exact .refused _ | exact .parsed rfl)

private theorem checked_byte (sp : AddressSpace) (store : BackingStore) (access : AddressSpace.Access) (addr : Nat) :
    sp.readByte? store access addr =
      ((sp.mapping? (addr / BackingStore.pageSize)).map mappingView).bind fun m =>
        if m.backing.isSome && m.permissions.allows access then some (Memory.byte sp store addr) else none := by
  simp only [AddressSpace.readByte?,AddressSpace.resolve,AddressSpace.mappingAt?,Memory.byte,Memory.location]
  cases found : sp.mapping? (addr / BackingStore.pageSize) with
  | none => rfl
  | some m =>
    cases backed : m.backing <;> cases allow : m.permissions.allows access <;>
      simp only [mappingView,backed,allow,Option.map_some,Option.map_none,Option.bind_some,Option.bind_none,
        Option.isSome_some,Option.isSome_none,Bool.true_and,Bool.false_and,Bool.false_eq_true,
        ite_true,ite_false,Option.bind_eq_bind]

theorem ChildSpace.readPrefix {rho a b real stand} (space : ChildSpace rho a b real stand)
    (access : AddressSpace.Access) (addr len : Nat) :
    a.readPrefix real access addr len = b.readPrefix stand access addr len := by
  induction len generalizing addr with
  | zero => rfl
  | succ len ih =>
    simp only [AddressSpace.readPrefix,checked_byte,space.mappings,space.byte,ih]

theorem regular_read_bound {j s : KernelData} {a b : ReadTransferContext} {rho}
    (pages : ChildSpace rho a.space b.space j.backing s.backing)
    (left : ReadRegularContext j a) (right : ReadRegularContext s b)
    (size : left.size = right.size) (request : a.request = b.request)
    (offset : a.position = b.position) (address : a.buffer = b.buffer) : left.bound = right.bound := by
  rw [left.bound_eq,right.bound_eq,pages.readPrefix,size,request,offset,address]

theorem paired_read_choice (name : String) (position : TransferPosition)
    {j s : Syscalls.Context} {a b : ReadTransferContext}
    (ja : ReadRegularContext j.kernel a) (sb : ReadRegularContext s.kernel b)
    (answers : j.answers = s.answers) (request : a.request = b.request)
    (offset : a.position = b.position) (size : ja.size = sb.size) (bound : ja.bound = sb.bound) :
    ReadPacketPair position j s a b
      ((readTransferChoice name position j.kernel a (some ja)).run j)
      ((readTransferChoice name position s.kernel b (some sb)).run s) := by
  rcases a with ⟨jsp,jfile,jkind,jbuf,jreq,joff⟩
  rcases b with ⟨ssp,sfile,skind,sbuf,sreq,soff⟩
  rcases ja with ⟨jsz,jpages,jreg,jpresent,jbound,jlength⟩
  rcases sb with ⟨ssz,spages,sreg,spresent,sbound,slength⟩
  change jreq = sreq at request
  change joff = soff at offset
  change jsz = ssz at size
  change jbound = sbound at bound
  subst sreq soff ssz sbound
  rcases j with ⟨jk,js,je,jg,jcpu⟩
  rcases s with ⟨sk,ss,se,sg,scpu⟩
  change js = ss at answers
  subst ss
  cases js with
  | nil => read_branch
  | cons head tail =>
    cases head <;> first | read_branch | skip
    case error err =>
      simp only [readTransferChoice,readAnswer,StateT.run,bind,StateT.bind,get,getThe,
        MonadStateOf.get,StateT.get,set,StateT.set,MonadStateOf.set,pure,StateT.pure,Except.pure,Except.bind,
        Option.any_some]
      cases ReadError.ofErrno? err with
      | none => read_branch
      | some failure =>
        dsimp only
        by_cases invalid : (decide (jreq = 0) && failure != .io) = true <;>
          by_cases fault : (failure == .copyFault && faultsAtFirstByte jreq jsz joff jbound) = true <;>
          simp only [invalid,fault,↓reduceIte] <;> read_branch
    case value count =>
      by_cases small : count ≤ jbound
      · cases tail with
        | nil =>
          simp only [readTransferChoice,readAnswer,StateT.run,bind,StateT.bind,get,getThe,
            MonadStateOf.get,StateT.get,set,StateT.set,MonadStateOf.set,pure,StateT.pure,Except.pure,Except.bind,
            small, ↓reduceDIte]
          read_branch
        | cons answer rest =>
          simp only [readTransferChoice,readAnswer,StateT.run,bind,StateT.bind,get,getThe,
            MonadStateOf.get,StateT.get,set,StateT.set,MonadStateOf.set,pure,StateT.pure,Except.pure,Except.bind,
            small, ↓reduceDIte]
          cases answer <;> dsimp only <;> first | read_branch | skip
          case ok =>
            cases faultsAtFirstByte jreq jsz joff jbound <;> simp only [↓reduceIte,Bool.false_eq_true]
            · cases transferCount? count jbound (jreq = 0 ∨ jsz ≤ joff) <;> read_branch
            · read_branch
          case error err =>
            by_cases denied : (decide (jreq = 0) || faultsAtFirstByte jreq jsz joff jbound) = true <;>
              by_cases fault : err = .EFAULT <;> simp only [denied,fault,↓reduceIte,↓reduceDIte] <;> read_branch
      · simp only [readTransferChoice,readAnswer,StateT.run,bind,StateT.bind,get,getThe,
          MonadStateOf.get,StateT.get,set,StateT.set,MonadStateOf.set,pure,StateT.pure,Except.pure,Except.bind,
          small, ↓reduceDIte]
        read_branch

theorem regular_read_slice {size : Nat} {pages other : Std.TreeMap Nat BackingStore.PageId compare}
    {real stand : BackingStore}
    (whole : (FileContents.known size pages).read real 0 size =
      (FileContents.known size other).read stand 0 size) (offset count : Nat) :
    (FileContents.known size pages).read real offset count =
      (FileContents.known size other).read stand offset count := by
  have all : (List.range size).map (FileContents.byte pages real) =
      (List.range size).map (FileContents.byte other stand) := by simpa [FileContents.read] using whole
  simp only [FileContents.read,Option.some.injEq]
  apply List.map_congr_left
  intro i member
  have inside := List.mem_range.mp member
  have valid : offset+i < size := by omega
  have byte := congrArg (fun bs : List UInt8 => bs[offset+i]?) all
  simpa only [List.getElem?_map,List.getElem?_range,valid,ite_true,Option.map_some,Option.some.injEq] using byte

theorem regular_read_bytes {j s : KernelData} {a b : ReadTransferContext}
    (left : ReadRegularContext j a) (right : ReadRegularContext s b)
    (size : left.size = right.size) (offset : a.position = b.position)
    (whole : (FileContents.known left.size left.pages).read j.backing 0 left.size =
      (FileContents.known right.size right.pages).read s.backing 0 right.size) (count : Nat) :
    readTransferBytes j left count = readTransferBytes s right count := by
  rw [size] at whole
  simp only [readTransferBytes,size,offset,regular_read_slice whole]

theorem solo_read_choice (name : String) (position : TransferPosition)
    {j s : Syscalls.Context} {a b : ReadTransferContext} {rho realChoice after}
    (pages : ChildSpace rho a.space b.space j.kernel.backing s.kernel.backing)
    (ja : ReadRegularContext j.kernel a) (sb : ReadRegularContext s.kernel b)
    (answers : j.answers = s.answers) (request : a.request = b.request)
    (offset : a.position = b.position) (size : ja.size = sb.size) (address : a.buffer = b.buffer)
    (parsed : (readTransferChoice name position j.kernel a (some ja)).run j = .ok (realChoice,after)) :
    ∃ choice, (readTransferChoice name position s.kernel b (some sb)).run s =
      .ok (choice,{s with answers := after.answers}) ∧ viewReadChoice realChoice = viewReadChoice choice := by
  have pair := paired_read_choice name position ja sb answers request offset size
    (regular_read_bound pages ja sb size request offset address)
  generalize left : (readTransferChoice name position j.kernel a (some ja)).run j = l at pair
  generalize right : (readTransferChoice name position s.kernel b (some sb)).run s = r at pair ⊢
  cases pair with
  | refused => rw [parsed] at left; contradiction
  | parsed same =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (parsed.symm.trans left))
    exact ⟨_,rfl,same⟩

end LinuxUserProofs.EngineProjection
