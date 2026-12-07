import X86Proofs.VM.Frame
import X86Proofs.VM.Table

namespace LinuxUserProofs.Musl.SyscallCp.Generated

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

namespace Fn.__syscall_cp_c

noncomputable def frameInfo : VM.FrameInfo where
  frameBytes := 0x0
  stackBytes := some 0x0
  slots := []
  preserved := [3, 5, 12, 13, 14, 15]
  fpPreserved := [50, 51]
  clobbers := [0, 1, 2, 6, 7, 8, 9, 10, 11]
  mxcsrControls := ⟨[0, 1, 2], true⟩

noncomputable def blockFrames : Table (Option VM.BlockFrame) :=
  (.node (some ⟨0x0, [(1, 1), (2, 2), (3, 3), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12),
    (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) (.node (some ⟨0x0, [(0, 7), (1, 1),
    (2, 1), (3, 3), (5, 5), (6, 2), (7, 6), (8, 9), (10, 8), (12, 12), (13, 13), (14, 14), (15, 15),
    (50, 50), (51, 51)], []⟩) .nil .nil) (.node (some ⟨0x0, [(2, 1), (3, 3), (5, 5), (6, 2), (7, 6),
    (8, 9), (10, 8), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) .nil .nil))

noncomputable def blockFrame (b : Nat) : Option VM.BlockFrame := blockFrames.getD b none

end Fn.__syscall_cp_c

namespace Fn.__syscall_cp

noncomputable def frameInfo : VM.FrameInfo where
  frameBytes := 0x0
  stackBytes := some 0x0
  slots := []
  preserved := [3, 5, 12, 13, 14, 15]
  fpPreserved := [50, 51]
  clobbers := [0, 1, 2, 6, 7, 8, 9, 10, 11]
  mxcsrControls := ⟨[0], true⟩

noncomputable def blockFrames : Table (Option VM.BlockFrame) :=
  (.node (some ⟨0x0, [(1, 1), (2, 2), (3, 3), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12),
    (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) .nil .nil)

noncomputable def blockFrame (b : Nat) : Option VM.BlockFrame := blockFrames.getD b none

end Fn.__syscall_cp

end LinuxUserProofs.Musl.SyscallCp.Generated
