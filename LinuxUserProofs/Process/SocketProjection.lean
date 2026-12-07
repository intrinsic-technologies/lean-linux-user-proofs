import LinuxUserProofs.Process.NetworkFrame
import LinuxUserProofs.Process.Prefix

namespace LinuxUserProofs.EngineProjection

open LinuxUser

def withoutNetworkObjects (s : KernelState) : KernelState :=
  {s with external := {s.external with
    sockets.sockets := {}, openFiles.openFiles := {}}}

private def frameFile (opened : OpenFile) : OpenFile :=
  match opened.target.testEpoll with
  | .is _ => {opened with target := .epoll {}}
  | .isNot | .unknown => opened

structure EngineSocketView where
  machine : KernelState
  file : OpenFileId → Option OpenFile
  reader : PipeId → Bool
  writer : PipeId → Bool

def engineSocketView (s : KernelState) : EngineSocketView :=
  ⟨withoutNetworkObjects s, fun id => (s.external.openFiles.openFiles.get? id).map frameFile,
    s.external.pipeHasReader, s.external.pipeHasWriter⟩

theorem network_view {p s u id event log}
    (step : Engine.step p s (.network id event) = .next u log) :
    engineSocketView u = engineSocketView s := by
  obtain ⟨socket, found, enabled⟩ := network_enabled_of_step step
  rw [(network_step found enabled step).1]
  rfl

def observeChild {Obs : Type} (observe : Transition → List Obs) (tr : Transition) : List Obs :=
  match tr.decision with
  | .network .. => []
  | _ => observe tr

theorem Prefix.project_without_network {Obs : Type} {p : Machine.Platform}
    {related : EngineSocketView → KernelState → Prop}
    {observeJoint observeSolo : Transition → List Obs} {within : Transition → Prop}
    {start stop soloStart : KernelState} {steps : List Transition}
    (run : Prefix p start steps stop) (inside : ∀ t ∈ steps, within t)
    (localStep : ∀ {s u d log solo}, (∀ id event, d ≠ .network id event) →
      related (engineSocketView s) solo → within ⟨s, d, u, log⟩ →
      s.external.tasks.isEmpty = false → Engine.step p s d = .next u log →
      ∃ xs solo', Prefix p solo xs solo' ∧ related (engineSocketView u) solo' ∧
        xs.flatMap observeSolo = observeJoint ⟨s, d, u, log⟩)
    (initial : related (engineSocketView start) soloStart) :
    ∃ xs soloStop, Prefix p soloStart xs soloStop ∧ related (engineSocketView stop) soloStop ∧
      xs.flatMap observeSolo = steps.flatMap (observeChild observeJoint) := by
  apply run.project inside (related := fun s solo => related (engineSocketView s) solo) _ initial
  intro s u d log solo rel inside live step
  cases d with
  | network id event => exact ⟨[], solo, .nil _, network_view step ▸ rel, rfl⟩
  | _ => exact localStep (by intro id event eq; cases eq) rel inside live step

end LinuxUserProofs.EngineProjection
