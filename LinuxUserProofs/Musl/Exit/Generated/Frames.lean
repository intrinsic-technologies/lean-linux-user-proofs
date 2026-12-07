import X86Proofs.VM.Frame
import X86Proofs.VM.Table

namespace LinuxUserProofs.Musl.Exit.Generated

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

namespace Fn.__funcs_on_exit

noncomputable def frameInfo : VM.FrameInfo where
  frameBytes := 0x0
  stackBytes := some 0x0
  slots := []
  preserved := [3, 5, 12, 13, 14, 15]
  fpPreserved := [50, 51]
  clobbers := []
  mxcsrControls := ⟨[0], true⟩

noncomputable def blockFrames : Table (Option VM.BlockFrame) :=
  (.node (some ⟨0x0, [(1, 1), (2, 2), (3, 3), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12),
    (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) .nil .nil)

noncomputable def blockFrame (b : Nat) : Option VM.BlockFrame := blockFrames.getD b none

end Fn.__funcs_on_exit

namespace Fn.__libc_exit_fini

noncomputable def frameInfo : VM.FrameInfo where
  frameBytes := 0x18
  stackBytes := none
  slots := [(3, 0x10), (5, 0x8)]
  preserved := [3, 5, 12, 13, 14, 15]
  fpPreserved := [50, 51]
  clobbers := [0, 1, 2, 6, 7, 8, 9, 10, 11]
  mxcsrControls := ⟨[0, 1, 2, 3], true⟩

noncomputable def blockFrames : Table (Option VM.BlockFrame) :=
  (.node (some ⟨0x0, [(1, 1), (2, 2), (3, 3), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12),
    (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) (.node (some ⟨0x18, [(12, 12), (13, 13),
    (14, 14), (15, 15), (50, 50), (51, 51)], [(0x10, 3), (0x8, 5)]⟩) (.node (some ⟨0x18, [(12, 12),
    (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], [(0x10, 3), (0x8, 5)]⟩) .nil .nil) .nil)
    (.node (some ⟨0x18, [(12, 12), (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], [(0x10, 3),
    (0x8, 5)]⟩) .nil .nil))

noncomputable def blockFrame (b : Nat) : Option VM.BlockFrame := blockFrames.getD b none

end Fn.__libc_exit_fini

namespace Fn.exit

noncomputable def frameInfo : VM.FrameInfo where
  frameBytes := 0x8
  stackBytes := none
  slots := [(3, 0x8)]
  preserved := [3, 5, 12, 13, 14, 15]
  fpPreserved := [50, 51]
  clobbers := []
  mxcsrControls := ⟨[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], true⟩

noncomputable def blockFrames : Table (Option VM.BlockFrame) :=
  (.node (some ⟨0x0, [(1, 1), (2, 2), (3, 3), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12),
    (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) (.node (some ⟨0x8, [(1, 1), (5, 5),
    (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50),
    (51, 51)], [(0x8, 3)]⟩) (.node (some ⟨0x8, [(5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12),
    (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], [(0x8, 3)]⟩) (.node (some ⟨0x8, [(1, 1),
    (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50),
    (51, 51)], [(0x8, 3)]⟩) .nil .nil) (.node (some ⟨0x8, [(5, 5), (12, 12), (13, 13), (14, 14),
    (15, 15), (50, 50), (51, 51)], [(0x8, 3)]⟩) .nil .nil)) (.node (some ⟨0x8, [(5, 5), (6, 6),
    (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50),
    (51, 51)], [(0x8, 3)]⟩) (.node (some ⟨0x8, [(5, 5), (12, 12), (13, 13), (14, 14), (15, 15),
    (50, 50), (51, 51)], [(0x8, 3)]⟩) .nil .nil) .nil)) (.node (some ⟨0x8, [(1, 1), (5, 5), (6, 6),
    (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50),
    (51, 51)], [(0x8, 3)]⟩) (.node (some ⟨0x8, [(5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12),
    (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], [(0x8, 3)]⟩) (.node (some ⟨0x8, [(5, 5),
    (12, 12), (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], [(0x8, 3)]⟩) .nil .nil) .nil)
    (.node (some ⟨0x8, [(1, 1), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13),
    (14, 14), (15, 15), (50, 50), (51, 51)], [(0x8, 3)]⟩) (.node (some ⟨0x8, [(5, 5), (12, 12),
    (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], [(0x8, 3)]⟩) .nil .nil) .nil)))

noncomputable def blockFrame (b : Nat) : Option VM.BlockFrame := blockFrames.getD b none

end Fn.exit

end LinuxUserProofs.Musl.Exit.Generated
