import ColdStartV13.VisitImpulseLocalInputSquare
import ColdStartV13.VisitImpulseLocalOriginJoint
import ColdStartV13.VisitCoefficientPricedTests
/-! The actual full array law sees the input tested operator and center
unchanged on an independent W refresh. The active G remains native. -/
namespace ColdStartV13.VisitImpulseLocalInputSquareTransfer
open Set MeasureTheory ProbabilityTheory Real InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientFreshRefresh
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientNativeLawCost ColdStartV13.VisitCoefficientPricedTests
open ColdStartV13.VisitCoefficientCanonicalSkew ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.VisitImpulseLocalLeadingClock ColdStartV13.VisitImpulseLocalOriginJoint
open ColdStartV13.VisitShift ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)

theorem q_adjoint (μ:Measure E) [IsProbabilityMeasure μ] {β:ℝ} (hβ:β^2<1) (x v:E):
    (Q μ β x).adjoint v=Q μ β x v:=by
  apply ext_inner_right ℝ
  intro h
  rw [(Q μ β x).adjoint_inner_left]
  exact (real_inner_comm ((Q μ β x) h) v).trans (VisitCoefficientPricedTests.Q_symmetric μ hβ x h v)

theorem vg_cont (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1):
    Continuous (fun p:E×E=>(1/2:ℝ) • driftV C p.1 hr hr1 p.2):=by
  let b:=endpoint (C.q^2)
  let S:=fun z:E×E=>flow C hr hr1 z b
  let P:=fun z:E×E=>(z.1,S z)
  let F:=fun z:E×E=>out C r z.1 z.2
  let Q:=fun z:E×E=>q0 C r z.1
  have hS:Continuous S:=canonical_endpoint_cont C hr hr1
  have hP:Continuous P:=continuous_fst.prodMk hS
  have hF:Continuous F:=out_joint_cont C hr
  have hQ₀:Continuous (q0 C r):=by
    unfold q0
    rw [←force_eq C]
    exact (force_c1 C r hr).continuous
  have hQ:Continuous Q:=hQ₀.comp continuous_fst
  have H:Continuous (fun z=>(1/2:ℝ) • (Q z-(F∘P) z)):=(hQ.sub (hF.comp hP)).const_smul (1/2:ℝ)
  exact H.congr (fun _=>rfl)

/-- The exact fresh W law and finite squared covariance are combined
before introducing dependent scheduled addresses. -/
theorem use_refresh {m:ℕ} (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1)
    (μ:Measure E) [IsProbabilityMeasure μ] {β:ℝ} (hb:0<β) (hβ:β^2<1)
    (e:Fin m→ℝ) (he:(∑ k,e k^2)=β^2) (i:Fin m) (hi:e i=0)
    (F:ArraySpace m d→ℝ≥0∞) (hF:Measurable F)
    (xₐ:ArraySpace m d→E) (Qₐ:ArraySpace m d→(E→L[ℝ]E)) (g:ℝ)
    (hQ:∀y k,(Qₐ y).adjoint k=Qₐ y k)
    (hread:∀ (y:ArraySpace m d) (w:E),
      F (refresh i w y)=ENNReal.ofReal
        (‖g^2 • Qₐ y ((1/2:ℝ) • driftV C (xₐ y) hr hr1 w)‖^2)) :
    let law:=(sourceRetainedJoint μ (axis β e) β).fst
    let M:=gibbs (scaledPotential C.U C.a)
    let b:=stdOrthonormalBasis ℝ E
    (∫⁻y,F y ∂law)≤ENNReal.ofReal ((g^4/4)*(C.a*r^2))*
      (∫⁻y,ENNReal.ofReal
        (∑k,smoothHessian M r (xₐ y) (Qₐ y (b k)) (Qₐ y (b k))) ∂law):=by
  intro law M b
  rw [expectation μ hb hβ e he i hi F hF,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  simp_rw [hread y]
  have hP:=VisitImpulseLocalInputSquare.physical C hr hr1 (xₐ y) (Qₐ y) g
  have hmul:0≤(g^4/4)*(C.a*r^2):=by have ha:=C.pars.1;positivity
  rw [←ofReal_integral_eq_lintegral_ofReal hP.1 (ae_of_all _ (fun _=>sq_nonneg _)),
    ←ENNReal.ofReal_mul hmul]
  apply ENNReal.ofReal_le_ofReal
  simpa only [hQ] using hP.2


end
end ColdStartV13.VisitImpulseLocalInputSquareTransfer
#print axioms ColdStartV13.VisitImpulseLocalInputSquareTransfer.q_adjoint
#print axioms ColdStartV13.VisitImpulseLocalInputSquareTransfer.vg_cont
#print axioms ColdStartV13.VisitImpulseLocalInputSquareTransfer.use_refresh
