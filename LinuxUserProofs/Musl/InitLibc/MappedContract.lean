import LinuxUserProofs.Musl.InitLibc.MappedTail
import LinuxUserProofs.Musl.InitLibc.MappedReplay

namespace LinuxUserProofs.Musl.InitLibc

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs.VM LibcStartMain.Generated.Fn.__init_libc

theorem mappedCallerHandoff {img : Image KernelData} {π πt ρ : Placement}
    (entry : img.entry "__init_libc" = some ⟨fn,π⟩)
    {G : Image.Instrs engineMachine img} {c : InitLibcCall} {args m}
    (atTls : c.AtInitTls (InitLibcSyms.of π) args m)
    (word : memLoad m (c.frame-8) 64 = π.pc code 59)
    {stack tid y remaining b}
    (replies : InitTlsMappedReplies G ⟨args,m,c.phdrs⟩ (InitTlsSyms.of π) πt ρ tid
      (.call "__init_libc" 19 (some ⟨64,π.pc code 59⟩) :: stack) remaining y)
    {S : VM.CallsSpec true} {sc : S.Ctx} {outer}
    (onFault : ∀ u rs, TlsMmapLowFault G.knows img ⟨args,m,c.phdrs⟩ (InitTlsSyms.of π) tid u rs → S.fault G.knows sc tid u rs)
    (onExit : ∀ u rs, (initTlsMappedSpec img (InitTlsSyms.of π)).exit ⟨args,m,c.phdrs⟩ tid u rs → S.exit sc tid u rs)
    (tail : ∀ addr mapped v z o rs,
      (InitTlsCall.mk args m c.phdrs).Allocated (InitTlsSyms.of π) y.machine addr mapped →
      CallReturns G.lifting y [.value addr] tid "__init_tls" 20
        (.call "__init_libc" 19 (some ⟨64,π.pc code 59⟩) :: stack) (InitTls.Generated.Fn.__init_tls.b20 πt) mapped v z →
      (initTlsMappedSpec img (InitTlsSyms.of π)).post ⟨args,m,c.phdrs⟩ o ((y.machine,.reply [.value addr]) :: rs) →
      ReplyHistory img rs z.machine.external o.store →
      ∀ (α : Type) (obs : KernelState → Decision → List α) (acc : List α),
      CallsSegment G.lifting tid obs (CallsEnd (K := G.knows) img S sc outer tid obs acc) b
        (acc ++ callsObserved obs ((y.machine,.reply [.value addr]) :: rs))
        ⟨"__init_libc",19,0,⟨o.values,b19 π,o.store⟩,stack⟩) :
    MappedTlsHandoff G S sc outer ⟨args,m,c.phdrs⟩ (InitTlsSyms.of π) πt ρ tid
      (.call "__init_libc" 19 (some ⟨64,π.pc code 59⟩) :: stack) (remaining+(b+1)) y := by
  apply replies.handoffReplay onFault onExit
  intro addr mapped v z alloc call o rs u ret post hist α obs acc
  obtain ⟨_,_,_,_,_,_,_,_,_,out⟩ := id post
  have tag := out.2.2.2.1
  change o.tag = some ⟨64,memLoad m (args[4].get 64) 64⟩ at tag
  rw [atTls.rsp,word] at tag
  apply CallsStep.step (ret.step.trans (ret_call_next img _ _ _ _ _ _ _ (by rw [tag]; simp [Frame.accepts])
    (Image.func_of_entry entry) (show (ir π).blocks 19 = some (b19 π) from rfl)))
  exact tail addr mapped v z o rs alloc call post hist α obs acc

theorem mappedContract : InitLibcMappedContract := by
  intro img π πt ρ entry placed _ source deployed tls G dtv limit
  obtain ⟨cap,ssp⟩ := deployed
  obtain ⟨remTLS,replies⟩ := InitTls.MmapEntry.contractReplies tls.entry tls.placed tls.copyEntry
    tls.copyPlaced tls.libc tls.env G dtv limit
  rw [tls.syms] at replies
  let b := 2 + (cap + 1 + (9+52))
  refine ⟨136 + 24*limit + 24 + remTLS + (b+1),?_⟩
  intro c s size tlsSize pre stack
  have hf := Image.func_of_entry entry
  have enter := (Thread.enterFn_of_func hf c.args c.mem stack).trans
    (Thread.enter_of_blocks hf (b := 0) (body := b0 π) rfl ..)
  refine ⟨_,enter,?_⟩
  obtain ⟨args,m,atTls,word,back,loads,_,walkToCall⟩ := mappedMmapPrefix entry placed tls G c pre.2.2 stack
    (StepsN.zero _) enter (fun loc => loc _ _ 0 _ hf rfl)
  intro tid x run agrees one nz
  obtain ⟨n,bound,walk⟩ := walkToCall tid x run agrees one nz
  refine ⟨n,remTLS+(b+1),by omega,by omega, InitTls.runPrefix_map walk ?_⟩
  rintro y ⟨regs,hp,_,⟨ag,solo,noz⟩,start⟩
  have ok := (pre.2.2.tls args m atTls).1
  have reply := replies ⟨args,m,c.phdrs⟩ (tlsSize args m atTls) ok.1 ok.2 _ tid y regs ag solo noz hp start
  refine ⟨args,m,_,atTls,mappedCallerHandoff entry atTls word reply
    (fun u rs fault => ⟨args,m,atTls,fault⟩) (fun u rs exit => .inr ⟨args,m,atTls,exit⟩) ?_⟩
  intro addr mapped v z o rs alloc call post hist α obs acc
  have kept := (start.returnFrame hp ok alloc call post hist).1
  exact mappedAfterTls (S := initLibcMappedSpec img s) (sc := c) entry placed c pre.2.2 source ssp stack
    atTls back loads start hp alloc post rfl kept.2.1 post (fun _ _ h => h) (fun _ _ _ h => .inl h)

end LinuxUserProofs.Musl.InitLibc
