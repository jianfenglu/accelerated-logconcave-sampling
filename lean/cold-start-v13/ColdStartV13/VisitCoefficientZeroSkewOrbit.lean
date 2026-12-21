import ColdStartV13.VisitCoefficientCanonicalSkew
import ColdStartV13.VisitFreshSkewOrbit
import ColdStartV13.VisitFreshActualDM
import ColdStartV13.VisitCoefficientActualAngular
namespace ColdStartV13.VisitCoefficientZeroSkewOrbit
open Set Finset MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitCoefficientCanonicalSkew ColdStartV13.VisitCoefficientConcreteMatrices
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.GainSkewScalar
open ColdStartV13.GainForwardClock ColdStartV13.GainActualForwardClock
open ColdStartV13.VisitShift ColdStartV13.VisitCoefficientOrbitMatrix
open ColdStartV13.ClockActualAxisReadout ColdStartV13.GainAxisInverseOperator ColdStartV13.ClockAxisInverseSmooth
open ColdStartV13.VisitCoefficientActualAngular
open scoped NNReal ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Z" => V (Bool×Fin d)

def ODE (C : Data d) (r s : ℝ) (S : X×X→ℝ→X) :=
  ∀ p,S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
    (-r • axisForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a) r p.1 t (S p t)) (Icc 0 s) t

theorem agree (C : Data d) {r s : ℝ} (hr : 0<r) (hr1 : r≤1) (hs : 0<s) (hs1 : s<1)
    (S T : X×X→ℝ→X) (hS : ODE C r s S) (hT : ODE C r s T) (t : ℝ) (ht : t∈Icc 0 s) :
    (fun p=>S p t)=(fun p=>T p t) := by
  let f := meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a)
  let L : ℝ≥0:=⟨C.a,C.pars.1.le⟩
  have hL(q:ℝ)(hq:0<q)(hqr:q≤r): LipschitzWith L (f q) :=
    actual_meanForce_lipschitz C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode q hq (hqr.trans hr1)
  exact funext (fun p=>axis_paths_agree S T f hr hs hs1 L hL hS hT p t ht)

def matV (C : Data d) (x : X) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (w : X) :=
  mat (fun p=>flow C hr hr1 p (endpoint (C.q^2))) (x,w)
def driftV (C : Data d) (x : X) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (w : X) :=
  let W:=scaledPotential C.U C.a
  let μ:=gibbs W
  let s:=endpoint (C.q^2)
  meanForce μ W r x-axisForce μ W r x s (flow C hr hr1 (x,w) s)
def velocity (C : Data d) (x : X) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (y : X×X) :=
  (1/2:ℝ) • (matV C x hr hr1 y.1 y.2,driftV C x hr hr1 y.1)

theorem read (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (x : X)
    (S : X×X→ℝ→X) (hS : ODE C r (endpoint (C.q^2)) S) (φ : X≃X)
    (hφ : ∀w,φ w=S (x,w) (endpoint (C.q^2))) :
    let s := endpoint (C.q^2)
    (∀ w,matV C x hr hr1 w= -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun y=>S (y,w) s) x))) ∧
      ∀w,flow C hr hr1 (x,w) s=φ w := by
  intro s
  have hg := gain_range C
  have hs : 0<s := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hg.1
  have he := agree C hr hr1 hs hg.2 (flow C hr hr1) S (genuine C hr hr1) hS s (right_mem_Icc.mpr hs.le)
  have hB : 90≤C.A := by have := C.hA;omega
  have hqa := (ComparisonTableBounds.scheduled_row_inputs hB C.k16 rfl C.cut).2.2.1
  have ha8 : C.a≤1/8 := by
    change C.q^C.A≤1/8
    calc _≤C.q^3 := pow_le_pow_of_le_one C.frame.q_pos.le (hqa.trans (by norm_num)) (by omega)
         _≤((1/2):ℝ)^3 := pow_le_pow_left₀ C.frame.q_pos.le hqa 3
         _ = _ := by norm_num
  have hsmall : C.a*(r*s)^2≤1/8 :=
    (mul_le_of_le_one_right C.pars.1.le (pow_le_one₀ (mul_nonneg hr.le hs.le)
      ((mul_le_of_le_one_right hr.le hg.2.le).trans hr1))).trans ha8
  let A := fun z=>S z s
  have hA : ContDiff ℝ ω A := actual_axis_solution_endpoint_smooth C.hk C.pars.1 hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode hs hg.2 hsmall S hS
  have hf : ContDiff ℝ ω φ := by
    rw [show (⇑φ:X→X)=fun w=>A (x,w) from funext hφ]
    exact hA.comp (contDiff_const.prodMk contDiff_id)
  have hi := actual_axis_inverse_smooth C.hk C.pars.1 hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode hs hg.2 S hS x φ hφ (hf.of_le (by simp))
  constructor
  · intro w
    unfold matV
    rw [he]
    exact mat_formula A hA x w φ hφ (hf.differentiable (by simp)) (hi.differentiable (by simp))
  · intro w
    exact (congrFun he (x,w)).trans (hφ w).symm

theorem genuine_velocity (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (x : X) :
    let γ:=(stdGaussian X).prod (stdGaussian X)
    let v:=velocity C x hr hr1
    ContDiff ℝ 1 v ∧ (∀f:X×X→ℝ,ContDiff ℝ 1 f→HasCompactSupport f→∫z,fderiv ℝ f z (v z) ∂γ=0) := by
  intro γ v
  let s:=endpoint (C.q^2)
  have hg := gain_range C
  have hs : 0<s := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hg.1
  obtain ⟨S,φ,hφ,hS,_,hV,hStat,_⟩:=VisitFreshSkewOrbit.physical_orbit C.hk C.pars.1 hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode hs hg.2 x (1/2)
  obtain ⟨hM,he⟩:=read C hr hr1 x S hS φ hφ
  have h : v=(fun y:X×X=>(1/2:ℝ) •
    (-((fderiv ℝ φ.symm (φ y.1)).comp (fderiv ℝ (fun z=>S (z,y.1) s) x)) y.2,
     meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a) r x-
     axisForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a) r x s (φ y.1))) := by
    funext z
    simp [v,velocity,driftV,hM,he,s,ContinuousLinearMap.comp_apply]
  rw [h]
  exact ⟨hV,hStat⟩
end
end ColdStartV13.VisitCoefficientZeroSkewOrbit
#print axioms ColdStartV13.VisitCoefficientZeroSkewOrbit.genuine_velocity

