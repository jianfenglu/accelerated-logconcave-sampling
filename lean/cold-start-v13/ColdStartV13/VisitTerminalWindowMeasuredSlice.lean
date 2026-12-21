import ColdStartV13.VisitGeneralSideFrame
import ColdStartV13.VisitPositionMixedScore
namespace ColdStartV13.VisitTerminalWindowMeasuredSlice
open MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGeneralSideFrame (Frame)
open ColdStartV13.VisitPositionMixedScore (posScore)
noncomputable section
set_option maxHeartbeats 570000
section Product
variable {N T Y O E:Type*}
  [MeasurableSpace N][MeasurableSpace T][MeasurableSpace Y][MeasurableSpace O][MeasurableSpace E]
private theorem fixedParam (t:T)(G:(N×T)×Y→E)(mG:Measurable G):
    Measurable (fun z:N×Y=>G ((z.1,t),z.2)):=by
  have l:Measurable (Prod.fst:N×Y→N):=measurable_fst
  have c:Measurable (fun _ : N×Y=>t):=measurable_const
  have r:Measurable (Prod.snd:N×Y→Y):=measurable_snd
  exact mG.comp ((l.prodMk c).prodMk r)

private theorem fixedSide (n:N)(G:N×Y→E)(mG:Measurable G):
    Measurable (fun y:Y=>G (n,y)):=mG.comp (measurable_prodMk_left (x:=n))

private theorem retainedFirst (G:N×(Y×O)→E)(mG:Measurable G):
    Measurable (fun q:(Y×N)×O=>G (q.1.2,(q.1.1,q.2))):=by
  have l:Measurable (Prod.fst:(Y×N)×O→Y×N):=measurable_fst
  have mr:Measurable (Prod.snd:Y×N→N):=measurable_snd
  have ml:Measurable (Prod.fst:Y×N→Y):=measurable_fst
  have r:Measurable (Prod.snd:(Y×N)×O→O):=measurable_snd
  exact mG.comp ((mr.comp l).prodMk ((ml.comp l).prodMk r))
end Product

attribute [local irreducible] ColdStartV13.VisitGeneralSideFrame.Frame.pay
  ColdStartV13.VisitGeneralSideFrame.Frame.lo ColdStartV13.VisitPositionMixedScore.posScore

variable {I:Type*}[Fintype I]
local notation "X" => V I

/-- Exact fixed precision slice of the same original frame fields.
Only input coordinate insertion and permutation are used. -/
theorem actual (D:X→Frame I I)(L:X→X×X→ℝ)(v p:ℝ)
    (eL:∀N,(D N).lo v p=L N)
    (mPay:Measurable (fun q:(X×ℝ)×(X×X)=>(D q.1.1).pay v q.1.2 q.2))
    (mU:Measurable (fun q:(X×ℝ)×(X×X)=>posScore ((D q.1.1).lo v q.1.2) q.2))
    (mF:Measurable (fun q:(X×ℝ)×(X×X)=>(D q.1.1).φ q.1.2 q.2)):
    (∀N,Measurable ((D N).pay v p)) ∧
    Measurable (fun q:X×(X×X)=>posScore (L q.1) q.2) ∧
    Measurable (fun q:X×(X×X)=>(D q.1).φ p q.2) ∧
    Measurable (fun q:(X×X)×X=>(D q.1.2).φ p (q.1.1,q.2)):=by
  let Gp:=fun q:(X×ℝ)×(X×X)=>(D q.1.1).pay v q.1.2 q.2
  have mGp:Measurable Gp:=mPay
  have mpJ:=fixedParam (N:=X) (Y:=X×X) p Gp mGp
  have mp(N:X):Measurable ((D N).pay v p):=
    fixedSide N (fun q:X×(X×X)=>Gp ((q.1,p),q.2)) mpJ
  let Gu:=fun q:(X×ℝ)×(X×X)=>posScore ((D q.1.1).lo v q.1.2) q.2
  have mGu:Measurable Gu:=mU
  have mPos':Measurable (fun q:X×(X×X)=>posScore ((D q.1).lo v p) q.2):=
    fixedParam (N:=X) (Y:=X×X) p Gu mGu
  have mop:(fun q:X×(X×X)=>posScore ((D q.1).lo v p) q.2)=
      (fun q:X×(X×X)=>posScore (L q.1) q.2):=
    funext fun q=>congrArg (fun f:X×X→ℝ=>posScore f q.2) (eL q.1)
  have mPos:Measurable (fun q:X×(X×X)=>posScore (L q.1) q.2):=mop ▸ mPos'
  let Gf:=fun q:(X×ℝ)×(X×X)=>(D q.1.1).φ q.1.2 q.2
  have mGf:Measurable Gf:=mF
  let Φ:=fun q:X×(X×X)=>(D q.1).φ p q.2
  have mPhi:Measurable Φ:=fixedParam (N:=X) (Y:=X×X) p Gf mGf
  exact ⟨mp,mPos,mPhi,retainedFirst Φ mPhi⟩
end
end ColdStartV13.VisitTerminalWindowMeasuredSlice
#print axioms ColdStartV13.VisitTerminalWindowMeasuredSlice.actual
