import LinuxUserProofs.Process.RegularReadvCopy
import LinuxUser.Syscalls.Files.Readv.Targets

namespace LinuxUserProofs.EngineProjection

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

def viewReadvChoice {k table c} : Readv.Choice k (table := table) c → ReadChoiceView
  | .failedBeforeTransfer reason => .failed reason
  | .transferred x => .transferred x.count.val
  | .stoppedDuringTransfer x => .stopped x.copied.val

inductive ReadvPacketPair (j s : Syscalls.Context) {jt st} (a : Readv.Context j.kernel jt) (b : Readv.Context s.kernel st) :
    Except Stop (Readv.Choice j.kernel a × Syscalls.Context) →
    Except Stop (Readv.Choice s.kernel b × Syscalls.Context) → Prop where
  | refused (e : Stop) : ReadvPacketPair j s a b (.error e) (.error e)
  | parsed {x y rest} (same : viewReadvChoice x = viewReadvChoice y) :
    ReadvPacketPair j s a b (.ok (x,{j with answers := rest})) (.ok (y,{s with answers := rest}))

local macro "readv_branch" : tactic => `(tactic| first | exact .refused _ | exact .parsed rfl)
local macro "readv_parse" : tactic => `(tactic| simp only [Readv.Choice.read,readAnswer,
  StateT.run,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,set,StateT.set,MonadStateOf.set,
  pure,StateT.pure,Except.pure,Except.bind,Option.any_some])

set_option backward.isDefEq.respectTransparency false in
theorem paired_readv_choice {j s : Syscalls.Context} {jt st}
    {a : Readv.Context j.kernel jt} {b : Readv.Context s.kernel st}
    (ja : ReadIovecRegularContext j.kernel a.toTransfer) (sb : ReadIovecRegularContext s.kernel b.toTransfer)
    (answers : j.answers = s.answers) (request : a.iovecs.request = b.iovecs.request)
    (offset : a.openFile.offset = b.openFile.offset) (size : ja.size = sb.size) (bound : ja.bound = sb.bound) :
    ReadvPacketPair j s a b ((Readv.Choice.read j.kernel a (some ja)).run j)
      ((Readv.Choice.read s.kernel b (some sb)).run s) := by
  rcases a with ⟨⟨⟨jd,jen,⟨jtgt,joff,jflags⟩,jdAt,jfAt⟩,jid,jmeta,jtgtAt,jmetaAt⟩,jsp,⟨jvec,jreq⟩,jr,jrange⟩
  rcases b with ⟨⟨⟨sd,sen,⟨stgt,soff,sflags⟩,sdAt,sfAt⟩,sid,smeta,stgtAt,smetaAt⟩,ssp,⟨svec,sreq⟩,sr,srange⟩
  rcases ja with ⟨jsz,jpages,jreg,jcontents,jbound,jboundAt⟩
  rcases sb with ⟨ssz,spages,sreg,scontents,sbound,sboundAt⟩
  change jreq = sreq at request
  change joff = soff at offset
  change jsz = ssz at size
  change jbound = sbound at bound
  subst sreq soff ssz sbound
  rcases j with ⟨jk,js,je,jg,jcpu⟩
  rcases s with ⟨sk,ss,se,sg,scpu⟩
  change js = ss at answers
  subst ss
  cases js with
  | nil => readv_branch
  | cons head tail =>
    cases head <;> first | readv_branch | skip
    case error err =>
      readv_parse
      cases ReadError.ofErrno? err with
      | none => readv_branch
      | some reason =>
        dsimp only
        cases (reason == .copyFault && faultsAtFirstByte jreq jsz joff jbound) <;> readv_branch
    case value count =>
      by_cases small : count ≤ jbound
      · cases tail with
        | nil =>
          simp only [Readv.Choice.read,readAnswer,StateT.run,bind,StateT.bind,get,getThe,MonadStateOf.get,
            StateT.get,set,StateT.set,MonadStateOf.set,pure,StateT.pure,Except.pure,Except.bind,small,↓reduceDIte]
          readv_branch
        | cons answer rest =>
          simp only [Readv.Choice.read,readAnswer,StateT.run,bind,StateT.bind,get,getThe,MonadStateOf.get,
            StateT.get,set,StateT.set,MonadStateOf.set,pure,StateT.pure,Except.pure,Except.bind,small,↓reduceDIte]
          cases answer <;> dsimp only [Readv.Context.toTransfer] <;> first | readv_branch | skip
          case ok =>
            cases faultsAtFirstByte jreq jsz joff jbound <;> simp only [↓reduceIte,Bool.false_eq_true]
            · cases transferCount? count jbound (jreq = 0 ∨ jsz ≤ joff) <;> readv_branch
            · readv_branch
          case error err =>
            by_cases fault : faultsAtFirstByte jreq jsz joff jbound = true <;>
              by_cases efault : err = Errno.EFAULT <;> simp only [fault,efault,↓reduceIte,↓reduceDIte] <;> readv_branch
      · simp only [Readv.Choice.read,readAnswer,StateT.run,bind,StateT.bind,get,getThe,MonadStateOf.get,
          StateT.get,set,StateT.set,MonadStateOf.set,pure,StateT.pure,Except.pure,Except.bind,small,↓reduceDIte]
        readv_branch

end LinuxUserProofs.EngineProjection
