import X86Proofs.VM.Frame
import X86Proofs.VM.Table

namespace LinuxUserProofs.Musl.UnderscoreExit.Generated

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

namespace Fn._Exit

noncomputable def frameInfo : VM.FrameInfo where
  frameBytes := 0x0
  stackBytes := some 0x0
  slots := []
  preserved := [3, 5, 12, 13, 14, 15]
  fpPreserved := [50, 51]
  clobbers := []
  mxcsrControls := ⟨[0, 1, 2, 3, 4, 5], true⟩

noncomputable def blockFrames : Table (Option VM.BlockFrame) :=
  (.node (some ⟨0x0, [(1, 1), (2, 2), (3, 3), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12),
    (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) (.node (some ⟨0x0, [(1, 1), (2, 2),
    (3, 3), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50),
    (51, 51)], []⟩) (.node (some ⟨0x0, [(3, 3), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13),
    (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) .nil .nil) (.node (some ⟨0x0, [(3, 3), (5, 5),
    (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50),
    (51, 51)], []⟩) .nil .nil)) (.node (some ⟨0x0, [(2, 2), (3, 3), (5, 5), (6, 6), (8, 8), (9, 9),
    (12, 12), (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) (.node (some ⟨0x0, [(3, 3),
    (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50),
    (51, 51)], []⟩) .nil .nil) .nil))

noncomputable def blockFrame (b : Nat) : Option VM.BlockFrame := blockFrames.getD b none

end Fn._Exit

end LinuxUserProofs.Musl.UnderscoreExit.Generated
