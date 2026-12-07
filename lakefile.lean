import Lake
open Lake DSL

package «linux-user-proofs»

require x86proofs from git
  "https://github.com/intrinsic-technologies/lean-x86-proofs" @ "d001dfdccf7ec9796f25786ab7c11114dff9c747"

require «linux-user» from git
  "https://github.com/intrinsic-technologies/lean-linux-user" @ "35730c3c6798c383787c7e48b7e858c53d10b7e8"

@[default_target]
lean_lib LinuxUserProofs where
  globs := #[.andSubmodules `LinuxUserProofs]
  moreLeanArgs := #["-DmaxHeartbeats=2000000"]
