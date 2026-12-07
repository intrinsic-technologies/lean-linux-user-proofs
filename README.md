# lean-linux-user-proofs

Lemmas about [lean-linux-user](https://github.com/intrinsic-technologies/lean-linux-user), which runs
[lean-x86](https://github.com/intrinsic-technologies/lean-x86)'s machine as a LinuxUser process.
The library proves, for a process, what
[lean-x86-proofs](https://github.com/intrinsic-technologies/lean-x86-proofs) proves for the machine:
each of its step theorems is a step of the process's engine.

Above the level of single instructions, a process is proved to refine the VM that runs its binary's
lifted functions, so contracts proved against the VM hold on the process. `LinuxUserProofs/Musl/`
proves musl 1.2.6's functions once for every program that links them.

The library requires lean-x86-proofs and lean-linux-user, at the commits that `lakefile.lean` names.

## Build

Build with the Lean toolchain named in `lean-toolchain`:

```sh
lake build
```

## Layout

| Path | Contents |
|---|---|
| `LinuxUserProofs/Memory/` | A process's memory: its address space's regions and pages, what a byte write changes by backing-page location, and the tactics for a process's memory facts |
| `LinuxUserProofs/Platform/` | The LinuxUser platform: its bindings and segments, its translation, the stages of an instruction fetch, and trap delivery |
| `LinuxUserProofs/Step/` | lean-x86-proofs' steps as steps of the engine: the attempt that wraps `step`, the instances of the memory, data, stack and string models, system calls and their replies, and stack growth |
| `LinuxUserProofs/Instructions/` | `syscall`, `hlt`, `endbr64` and the SSE instructions, as steps of a process |
| `LinuxUserProofs/Generated/` | lean-x86's generated step relates its runs: two runs from related processors take the same result and end in related processors |
| `LinuxUserProofs/Process/` | A process next to another: frames across the other process's instructions and system calls, and a child's finite prefix in the engine that runs both and in the engine that runs it alone |
| `LinuxUserProofs/Bridge/` | Carrying a contract proved at a function's return boundary over to a process, across the engine's interleavings |
| `LinuxUserProofs/Lift/` | The lifted IR on a process: its `exec` operation over the kernel data, lifted blocks stepped against the engine, locked accesses, and the forms through FS or GS |
| `LinuxUserProofs/VM/` | The LinuxUser VM, an image's threads on a process, stepped by the engine's decisions: its invariant against the machine, the loader and a process's first instruction, system calls over every answer of the kernel, signal handlers, timers, stack growth and exit, and contracts for functions that make system calls |
| `LinuxUserProofs/Musl/` | musl 1.2.6's start-up, exit and system-call wrappers, lifted and proved once for every program that links them. `LinuxUserProofs.lean` does not import them |
| `LinuxUserProofs.lean` | The library root |
