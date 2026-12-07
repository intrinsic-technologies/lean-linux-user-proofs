import LinuxUserProofs.Process.RegularReadChoice
import LinuxUserProofs.Process.ReadonlyFilePair
import LinuxUser.Syscalls.Files.Iovec

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

theorem ChildSpace.iovecsAccessible {rho a b} {j s : KernelData} (pair : ChildSpace rho a b j.backing s.backing)
    (access : AddressSpace.Access) (buffers : List Iovec) :
    iovecsAccessible a j access buffers = iovecsAccessible b s access buffers := by
  induction buffers with
  | nil => rfl
  | cons buffer rest ih => simp only [Files.iovecsAccessible, pair.readPrefix, ih]

theorem regular_readv_bound {j s : KernelData} {a b : ReadIovecTransferContext} {rho}
    (space : ChildSpace rho a.space b.space j.backing s.backing)
    (left : ReadIovecRegularContext j a) (right : ReadIovecRegularContext s b)
    (size : left.size = right.size) (iov : a.iovecs = b.iovecs) (offset : a.position = b.position) :
    left.bound = right.bound := by
  rw [left.bound_eq,right.bound_eq,space.iovecsAccessible,size,iov,offset]

private theorem copy_cursor {k next : KernelData} {t sp addr bytes}
    (files : PrivateFilesReadOnly sp) (task : k.currentTask? = some t) (space : k.space? t.space = some sp)
    (copied : k.copyToUser addr bytes = some next) : next.backing.nextPage = k.backing.nextPage := by
  rw [files.copyToUser task space] at copied
  cases stored : sp.writeBytes k.backing addr bytes with
  | none => rw [stored] at copied; contradiction
  | some written =>
    rw [stored] at copied
    cases copied
    exact VM.writeBytes_nextPage stored

theorem ChildSpace.writeIovecBytes {rho a b} {j s : KernelData} {jt st : Task}
    (pair : ChildSpace rho a b j.backing s.backing) (files : PrivateFilesReadOnly b)
    (la : MappedPagesAllocated a j.backing) (ra : MappedPagesAllocated b s.backing)
    (jtask : j.currentTask? = some jt) (stask : s.currentTask? = some st)
    (jspace : j.space? jt.space = some a) (sspace : s.space? st.space = some b)
    (buffers : List Iovec) (data : List UInt8) :
    Option.Rel (fun x y => x = {j with backing := x.backing} ∧ y = {s with backing := y.backing} ∧
      ChildSpace rho a b x.backing y.backing)
        (Files.writeIovecBytes j buffers data) (Files.writeIovecBytes s buffers data) := by
  induction buffers generalizing j s data with
  | nil => exact .some ⟨rfl,rfl,pair⟩
  | cons buf rest ih =>
    cases data with
    | nil => exact .some ⟨rfl,rfl,pair⟩
    | cons byte data =>
      let bytes := (byte :: data).take buf.length
      have copies := pair.copyToUser files la ra jtask stask jspace sspace buf.address bytes
      generalize left : j.copyToUser buf.address bytes = x at copies
      generalize right : s.copyToUser buf.address bytes = y at copies
      change Option.Rel _ ((j.copyToUser buf.address bytes).bind _) ((s.copyToUser buf.address bytes).bind _)
      rw [left,right]
      cases copies with
      | none => exact .none
      | @some jk sk kept =>
        obtain ⟨joint,solo,next⟩ := kept
        have jfiles : PrivateFilesReadOnly a := by simpa only [PrivateFilesReadOnly,pair.regions] using files
        have jl := copy_cursor jfiles jtask jspace left
        have sl := copy_cursor files stask sspace right
        have alloc {sp : AddressSpace} {old new : BackingStore} (ok : MappedPagesAllocated sp old)
            (cursor : new.nextPage = old.nextPage) : MappedPagesAllocated sp new := by
          intro v m id mapped backed
          simpa only [BackingStore.allocated,cursor] using ok v m id mapped backed
        have jt' : jk.currentTask? = some jt := by rw [joint]; exact jtask
        have st' : sk.currentTask? = some st := by rw [solo]; exact stask
        have js' : jk.space? jt.space = some a := by rw [joint]; exact jspace
        have ss' : sk.space? st.space = some b := by rw [solo]; exact sspace
        have tail := ih next (alloc la jl) (alloc ra sl) jt' st' js' ss' ((byte::data).drop buf.length)
        have weaken {x y : Option KernelData} (related : Option.Rel (fun u v =>
            u = {jk with backing := u.backing} ∧ v = {sk with backing := v.backing} ∧
            ChildSpace rho a b u.backing v.backing) x y) :
            Option.Rel (fun u v => u = {j with backing := u.backing} ∧ v = {s with backing := v.backing} ∧
              ChildSpace rho a b u.backing v.backing) x y := by
          cases related with
          | none => exact .none
          | some h =>
            obtain ⟨ju,sv,rel⟩ := h
            exact .some ⟨by rw [ju,joint],by rw [sv,solo],rel⟩
        exact weaken tail

end LinuxUserProofs.EngineProjection
