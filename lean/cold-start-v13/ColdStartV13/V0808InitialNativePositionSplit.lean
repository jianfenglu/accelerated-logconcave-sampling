import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHEBPositionCotangent
import ColdStartV13.V0808InitialNativePositionGauge
import ColdStartV13.V0808InitialNativeVerticalScore
import ColdStartV13.V0808InitialOldPositionRead
import ColdStartV13.VisitFullArrayThirdChart

/-! True position split on the native initial chart. The lag reads only
the physical triple (old position, original root, normalized momentum),
not the spare or spectator array. This module makes no L² payment. -/
namespace ColdStartV13.V0808InitialNativePositionSplit
open MeasureTheory ProbabilityTheory WithLp InnerProductSpace ContinuousLinearMap
open scoped Gradient RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift lift_isometry)
open ColdStartV13.VisitNativeAncestralDensity (State vol)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitSparePhysical (basis basis_unit)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitInitialReferencePDE (rdens)
open ColdStartV13.VisitNativeTranslatedReference (reference_density)
open ColdStartV13.VisitFullArrayChart (replaceRow read_replaceRow positive_C2_density_of_chart)
open ColdStartV13.FisherHeatPointwise (logDensity)
open ColdStartV13.V0808InitialRawPhase (rawRead)
open ColdStartV13.V0808InitialSourceScoreMatch (score)
open ColdStartV13.V0808ZeroClockProduct (momentum)
open ColdStartV13.V0808InitialNativePositionGauge (gauge)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n

def carry (D : X→X≃X) (x z : X) : X→L[ℝ]X :=
  (fderiv ℝ (fun q : X×X=>(D q.1).symm q.2) (x,D x z)).comp (inl ℝ X X)

def lag (P : Measure X) (D : X→X≃X) (t s : ℝ) (q : X×(X×X)) : X :=
  let K := carry D q.1 q.2.1
  let g := gauge P (fun w : X×X=>D w.1 w.2) t
  (toDual ℝ X).symm (((fderiv ℝ g (q.1,q.2.1)).comp ((ContinuousLinearMap.id ℝ X).prod K))+
    s • (innerSL ℝ q.2.2).comp K)

theorem actual (P : Measure X) [IsProbabilityMeasure P] {t : ℝ} (ht : 0<1-t^2)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y)
    {β : ℝ} (hβ : 0<β) (b : Fin n→ℝ) (j : Fin n) {s : ℝ} (hs : β*b j=s)
    (D : X→X≃X) (hD : ContDiff ℝ 3 (fun y : X×X=>D y.1 y.2))
    (hDi : ContDiff ℝ 3 (fun y : X×X=>(D y.1).symm y.2))
    (E : S≃S) (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm) :
    let R := lift (d:=d) (basis j)
    (∀y,E y=replaceRow R (fun x z=>D x z) y) →
    let J₀ := fun x=>-logDensity P 1 x
    let L := fun y=>Real.log (obs E (raw k b) y / rdens P R t y)
    ContDiff ℝ 2 (gauge P (fun y : X×X=>D y.1 y.2) t) ∧
    ∀ y,gradient (fun x=>L (x,(E y).2)) (E y).1 =
      score k J₀ (rawRead b y)+lag P D t s (y.1,(R.adjoint y.2,momentum k β (rawRead b y))) := by
  intro R he J₀ L
  let L₀ := fun y=>Real.log (raw k b y / rdens P R 0 y)
  let G := gauge P (fun w : X×X=>D w.1 w.2) t
  let Q : S→L[ℝ](X×X) := (fst ℝ X A).prod (R.adjoint.comp (snd ℝ X A))
  let I : (X×X)→L[ℝ]S := (fst ℝ X X).prod (R.comp (snd ℝ X X))
  let J := G ∘ Q
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X :=
    lift_isometry _ (basis_unit j)
  have hR' (v : X) : (R.adjoint (R v))=v := DFunLike.congr_fun hR v
  have hd := hE.differentiable (by norm_num)
  have hi := hEi.differentiable (by norm_num)
  have hDi' := hDi.differentiable (by norm_num)
  obtain ⟨hf,hfp⟩ := raw_jets k hk hkP b
  obtain ⟨_,hq,hqp⟩ := reference_density P ht (t • R.adjoint)
  obtain ⟨_,hq0,hqp0⟩ := reference_density P (show (0:ℝ)<1-0^2 by norm_num) ((0:ℝ) • R.adjoint)
  let : (vol d n).IsAddHaarMeasure := by unfold vol; infer_instance
  obtain ⟨_,hO,hOp⟩ := positive_C2_density_of_chart (vol d n) E hE hEi (raw k b) hf hfp
  have hL : ContDiff ℝ 2 L :=
    (hO.div hq (fun x=>(hqp x).ne')).log (fun x=>(div_pos (hOp x) (hqp x)).ne')
  have hL₀ : ContDiff ℝ 2 L₀ :=
    (hf.div hq0 (fun x=>(hqp0 x).ne')).log (fun x=>(div_pos (hfp x) (hqp0 x)).ne')
  have hPull : L ∘ E=fun y=>L₀ y+J y := funext (fun y=>
    V0808InitialNativePositionGauge.actual P ht R hR _ (hD.differentiable (by norm_num))
      E he hd hi (raw k b) hfp y)
  have hJ : ContDiff ℝ 2 J := by
    have h : J=(fun y=>L (E y)-L₀ y) := by
      funext y
      have h := congrFun hPull y
      change L (E y)=L₀ y+J y at h
      linarith only [h]
    rw [h]
    exact (hL.comp (hE.of_le (by norm_num))).sub hL₀
  have hG : ContDiff ℝ 2 G := by
    have h : G=J ∘ I := by
      funext v
      change G v=G (v.1,R.adjoint (R v.2))
      rw [hR']
    rw [h]
    exact hJ.comp I.contDiff
  refine ⟨hG,?_⟩
  intro y
  let x := y.1
  let z := R.adjoint y.2
  let zβ := momentum k β (rawRead b y)
  have hRead : R.adjoint (E y).2=D x z := by
    rw [he y]
    exact read_replaceRow R hR (fun x z=>D x z) y
  have hRaw (w : X) : fderiv ℝ L₀ y (0,R w)=s*inner ℝ zβ w :=
    V0808InitialNativeVerticalScore.actual P k hk hkP hβ b j hs y w
  apply ext_inner_right ℝ
  intro v
  have hlin : HasFDerivAt (fun x : X=>(x,(E y).2)) (inl ℝ X A) (E y).1 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  let ins : X→S := fun a=>(a,(E y).2)
  have hiS : HasFDerivAt ins (inl ℝ X A) (E y).1 := hlin
  have hiPt : ins (E y).1=E y := rfl
  have hdL : HasFDerivAt L (fderiv ℝ L (E y)) (ins (E y).1) := by
    rw [hiPt]
    exact (hL.differentiable (by norm_num) (E y)).hasFDerivAt
  have hcS : HasFDerivAt (L ∘ ins) ((fderiv ℝ L (E y)).comp (inl ℝ X A)) (E y).1 :=
    hdL.comp (E y).1 hiS
  have hp : fderiv ℝ (fun x=>L (x,(E y).2)) (E y).1 v=fderiv ℝ L (E y) (v,0) := by
    exact DFunLike.congr_fun hcS.fderiv v
  have hC := V0808InitialHEBPositionCotangent.actual R hR D hDi' E he hi L L₀ J
    (hL₀.differentiable (by norm_num)) (hJ.differentiable (by norm_num)) hPull y v zβ s hRaw
  dsimp only at hC
  rw [hRead] at hC
  let w := carry D x z v
  change fderiv ℝ L (E y) (v,0)=fderiv ℝ L₀ y (v,0)+
    (fderiv ℝ J y (v,R w)+s*inner ℝ zβ w) at hC
  have hG' : fderiv ℝ J y (v,R w)=fderiv ℝ G (x,z) (v,w) := by
    have hc := (((hG.differentiable (by norm_num) (Q y)).hasFDerivAt).comp y Q.hasFDerivAt).fderiv
    change fderiv ℝ J y=(fderiv ℝ G (Q y)).comp Q at hc
    rw [hc]
    change fderiv ℝ G (x,z) (v,R.adjoint (R w))=_
    rw [hR']
  have hLag : inner ℝ (lag P D t s (x,(z,zβ))) v=
      fderiv ℝ G (x,z) (v,w)+s*inner ℝ zβ w := by
    rw [lag,toDual_symm_apply]; rfl
  have hOld := V0808InitialOldPositionRead.actual P R k hk hkP b y v
  change fderiv ℝ L₀ y (v,0)=inner ℝ (score k J₀ (rawRead b y)) v at hOld
  change (toDual ℝ X (gradient (fun x=>L (x,(E y).2)) (E y).1)) v=_
  rw [toDual_gradient,hp,hC,hOld,hG',inner_add_left,hLag]

end
end ColdStartV13.V0808InitialNativePositionSplit

#assert_standard_axioms ColdStartV13.V0808InitialNativePositionSplit.actual
#print axioms ColdStartV13.V0808InitialNativePositionSplit.actual
