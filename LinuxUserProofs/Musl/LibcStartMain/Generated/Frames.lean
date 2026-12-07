import X86Proofs.VM.Frame
import X86Proofs.VM.Table

namespace LinuxUserProofs.Musl.LibcStartMain.Generated

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM

namespace Fn._init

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

end Fn._init

namespace Fn.__init_ssp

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

end Fn.__init_ssp

namespace Fn.__init_libc

noncomputable def frameInfo : VM.FrameInfo where
  frameBytes := 0x158
  stackBytes := none
  slots := []
  preserved := [3, 5, 12, 13, 14, 15]
  fpPreserved := [50, 51]
  clobbers := [0, 1, 2, 6, 7, 8, 9, 10, 11]
  mxcsrControls := ⟨[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], true⟩

noncomputable def blockFrames : Table (Option VM.BlockFrame) :=
  (.node (some ⟨0x0, [(1, 1), (2, 2), (3, 3), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12),
    (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) (.node (some ⟨0x158, [(2, 6), (3, 3),
    (5, 5), (6, 6), (8, 7), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) (.node
    (some ⟨0x158, [(2, 6), (3, 3), (5, 5), (6, 6), (8, 7), (12, 12), (13, 13), (14, 14), (15, 15),
    (50, 50), (51, 51)], []⟩) (.node (some ⟨0x158, [(2, 6), (3, 3), (5, 5), (8, 7), (12, 12),
    (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) (.node (some ⟨0x158, [(3, 3), (5, 5),
    (8, 7), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) (.node
    (some ⟨0x158, [(3, 3), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50),
    (51, 51)], []⟩) .nil .nil) .nil) (.node (some ⟨0x158, [(3, 3), (5, 5), (12, 12), (13, 13),
    (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) .nil .nil)) (.node (some ⟨0x158, [(2, 6), (3, 3),
    (5, 5), (8, 7), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) (.node
    (some ⟨0x158, [(3, 3), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩)
    (.node (some ⟨0x158, [(3, 3), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50),
    (51, 51)], []⟩) .nil .nil) .nil) (.node (some ⟨0x158, [(3, 3), (5, 5), (12, 12), (13, 13),
    (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) .nil .nil))) (.node (some ⟨0x158, [(2, 6), (3, 3),
    (5, 5), (8, 7), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) (.node
    (some ⟨0x158, [(2, 6), (3, 3), (5, 5), (8, 7), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50),
    (51, 51)], []⟩) (.node (some ⟨0x158, [(3, 3), (5, 5), (8, 7), (12, 12), (13, 13), (14, 14),
    (15, 15), (50, 50), (51, 51)], []⟩) (.node (some ⟨0x158, [(3, 3), (5, 5), (12, 12), (13, 13),
    (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) .nil .nil) .nil) (.node (some ⟨0x158, [(3, 3),
    (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) .nil .nil)) (.node
    (some ⟨0x158, [(2, 6), (3, 3), (5, 5), (8, 7), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50),
    (51, 51)], []⟩) (.node (some ⟨0x158, [(3, 3), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15),
    (50, 50), (51, 51)], []⟩) .nil .nil) (.node (some ⟨0x158, [(3, 3), (5, 5), (12, 12), (13, 13),
    (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) .nil .nil)))) (.node (some ⟨0x158, [(2, 6),
    (3, 3), (5, 5), (6, 6), (8, 7), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50),
    (51, 51)], []⟩) (.node (some ⟨0x158, [(2, 6), (3, 3), (5, 5), (6, 6), (8, 7), (12, 12),
    (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) (.node (some ⟨0x158, [(2, 6), (3, 3),
    (5, 5), (8, 7), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) (.node
    (some ⟨0x158, [(3, 3), (5, 5), (8, 7), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50),
    (51, 51)], []⟩) (.node (some ⟨0x158, [(3, 3), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15),
    (50, 50), (51, 51)], []⟩) .nil .nil) .nil) (.node (some ⟨0x158, [(3, 3), (5, 5), (12, 12),
    (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) .nil .nil)) (.node
    (some ⟨0x158, [(3, 3), (5, 5), (8, 7), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50),
    (51, 51)], []⟩) (.node (some ⟨0x158, [(3, 3), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15),
    (50, 50), (51, 51)], []⟩) (.node (some ⟨0x158, [(3, 3), (5, 5), (12, 12), (13, 13), (14, 14),
    (15, 15), (50, 50), (51, 51)], []⟩) .nil .nil) .nil) (.node (some ⟨0x158, [(3, 3), (5, 5),
    (12, 12), (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) .nil .nil))) (.node
    (some ⟨0x158, [(2, 6), (3, 3), (5, 5), (8, 7), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50),
    (51, 51)], []⟩) (.node (some ⟨0x158, [(2, 6), (3, 3), (5, 5), (8, 7), (12, 12), (13, 13),
    (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) (.node (some ⟨0x158, [(3, 3), (5, 5), (8, 7),
    (12, 12), (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) (.node (some ⟨0x158, [(3, 3),
    (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) .nil .nil) .nil)
    (.node (some ⟨0x158, [(3, 3), (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50),
    (51, 51)], []⟩) .nil .nil)) (.node (some ⟨0x158, [(3, 3), (5, 5), (8, 7), (12, 12), (13, 13),
    (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) (.node (some ⟨0x158, [(3, 3), (5, 5), (12, 12),
    (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) .nil .nil) (.node (some ⟨0x158, [(3, 3),
    (5, 5), (12, 12), (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) .nil .nil)))))

noncomputable def blockFrame (b : Nat) : Option VM.BlockFrame := blockFrames.getD b none

end Fn.__init_libc

namespace Fn.__libc_start_init

noncomputable def frameInfo : VM.FrameInfo where
  frameBytes := 0x18
  stackBytes := none
  slots := [(3, 0x10), (5, 0x8)]
  preserved := [3, 5, 12, 13, 14, 15]
  fpPreserved := [50, 51]
  clobbers := [0, 1, 2, 6, 7, 8, 9, 10, 11]
  mxcsrControls := ⟨[0, 1, 2, 3, 4, 5], true⟩

noncomputable def blockFrames : Table (Option VM.BlockFrame) :=
  (.node (some ⟨0x0, [(1, 1), (2, 2), (3, 3), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12),
    (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) (.node (some ⟨0x18, [(3, 3), (5, 5),
    (12, 12), (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], [(0x10, 3), (0x8, 5)]⟩) (.node
    (some ⟨0x18, [(12, 12), (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], [(0x10, 3),
    (0x8, 5)]⟩) .nil .nil) (.node (some ⟨0x18, [(12, 12), (13, 13), (14, 14), (15, 15), (50, 50),
    (51, 51)], [(0x10, 3), (0x8, 5)]⟩) .nil .nil)) (.node (some ⟨0x18, [(12, 12), (13, 13),
    (14, 14), (15, 15), (50, 50), (51, 51)], [(0x10, 3), (0x8, 5)]⟩) (.node (some ⟨0x18, [(12, 12),
    (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], [(0x10, 3), (0x8, 5)]⟩) .nil .nil) .nil))

noncomputable def blockFrame (b : Nat) : Option VM.BlockFrame := blockFrames.getD b none

end Fn.__libc_start_init

namespace Fn.libc_start_main_stage2

noncomputable def frameInfo : VM.FrameInfo where
  frameBytes := 0x28
  stackBytes := none
  slots := [(3, 0x20), (5, 0x18), (12, 0x10), (13, 0x8)]
  preserved := [3, 5, 12, 13, 14, 15]
  fpPreserved := [50, 51]
  clobbers := []
  mxcsrControls := ⟨[0, 1, 2, 3], true⟩

noncomputable def blockFrames : Table (Option VM.BlockFrame) :=
  (.node (some ⟨0x0, [(1, 1), (2, 2), (3, 3), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12),
    (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) (.node (some ⟨0x28, [(5, 2), (12, 7),
    (14, 14), (15, 15), (50, 50), (51, 51)], [(0x20, 3), (0x18, 5), (0x10, 12), (0x8, 13)]⟩) (.node
    (some ⟨0x28, [(5, 2), (12, 7), (14, 14), (15, 15), (50, 50), (51, 51)], [(0x20, 3), (0x18, 5),
    (0x10, 12), (0x8, 13)]⟩) .nil .nil) .nil) (.node (some ⟨0x28, [(5, 2), (12, 7), (14, 14),
    (15, 15), (50, 50), (51, 51)], [(0x20, 3), (0x18, 5), (0x10, 12), (0x8, 13)]⟩) .nil .nil))

noncomputable def blockFrame (b : Nat) : Option VM.BlockFrame := blockFrames.getD b none

end Fn.libc_start_main_stage2

namespace Fn.__libc_start_main

noncomputable def frameInfo : VM.FrameInfo where
  frameBytes := 0x18
  stackBytes := none
  slots := [(3, 0x18), (5, 0x10), (12, 0x8)]
  preserved := [3, 5, 12, 13, 14, 15]
  fpPreserved := [50, 51]
  clobbers := [0, 1, 6, 8, 9, 10, 11]
  mxcsrControls := ⟨[0, 1], true⟩

noncomputable def blockFrames : Table (Option VM.BlockFrame) :=
  (.node (some ⟨0x0, [(1, 1), (2, 2), (3, 3), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12),
    (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], []⟩) (.node (some ⟨0x18, [(3, 2), (12, 7),
    (13, 13), (14, 14), (15, 15), (50, 50), (51, 51)], [(0x18, 3), (0x10, 5),
    (0x8, 12)]⟩) .nil .nil) .nil)

noncomputable def blockFrame (b : Nat) : Option VM.BlockFrame := blockFrames.getD b none

end Fn.__libc_start_main

end LinuxUserProofs.Musl.LibcStartMain.Generated
