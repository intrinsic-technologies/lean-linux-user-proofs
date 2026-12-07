import LinuxUserProofs.Musl.CopyTls

namespace LinuxUserProofs.Musl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser

def memsetSpec (code : CodeMap) : FnSpec KernelData where
  Ctx := CFG.Values Value Reg.count × KernelData
  pre c args m := args = c.1 ∧ m = c.2 ∧ args[22].get 1 = 0 ∧
    Writable code m (args[7].get 64) (args[2].get 64).toNat ∧
    Readable m (args[4].get 64) 8 ∧
    Apart m (args[4].get 64) 8 (args[7].get 64) (args[2].get 64).toNat ∧
    (memLoad m (args[4].get 64) 64).toNat < Memory.userLimit
  post c o :=
    o.values[0] = ⟨64, c.1[7].get 64⟩ ∧
    o.values[4] = ⟨64, c.1[4].get 64 + 8⟩ ∧
    VM.RegistersPreserved calleeSaved c.1 o.values ∧
    o.tag = some ⟨64, memLoad c.2 (c.1[4].get 64) 64⟩ ∧
    KeptApart c.2 o.store [(c.1[7].get 64, (c.1[2].get 64).toNat)] ∧
    (∀ i, i < (c.1[2].get 64).toNat →
      memByte o.store (c.1[7].get 64 + BitVec.ofNat 64 i) =
        UInt8.ofBitVec (BitVec.setWidth 8 (c.1[6].get 64))) ∧
    LoadsKept c.2 c.2 o.store [(c.1[7].get 64, (c.1[2].get 64).toNat)]

def memsetStoreFrameSpec (code : CodeMap) : FnSpec KernelData :=
  { memsetSpec code with
    post := fun c o => (memsetSpec code).post c o ∧
      StoreFrame c.2 o.store [(c.1[7].get 64, (c.1[2].get 64).toNat)] }

end LinuxUserProofs.Musl
