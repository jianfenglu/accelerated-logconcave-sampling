import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHEBRootStarTable
import ColdStartV13.VisitTerminalCharts
import ColdStartV13.VisitFreshLiteralThird
import ColdStartV13.VisitInitialScheduledForceSmooth
import ColdStartV13.VisitInitialMomentumTimeThirdJet
import ColdStartV13.PosteriorHessianContinuity

/-! Original initial fitted root and the actual time-Hessian leading ray are jointly
Borel on the real clock, with clipping only outside the written half-clock. -/
namespace ColdStartV13.V0808DirectStarMeas
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledPathRenderer (initialB)
open ColdStartV13.VisitInitialMarkedReadWeights (identityReads)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt initialMomentumAt_contDiff_three)
open ColdStartV13.VisitInitialScheduledForceSmooth (actual_force_rows)
open ColdStartV13.VisitGrid (Clock)
open ColdStartV13.ComparisonTableTree (rootRadius)
open ColdStartV13.VisitTerminalCharts (clip clip_mem)
open ColdStartV13.V0808InitialHEBRootStarTable (star)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential gibbs_probability scaled_integrable gibbs_integrable_of_mode)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => X×(X×X)

theorem root (C : Data d) : Continuous (fun w : ℝ×(X×X)=>B C.frame w.1 w.2.1 w.2.2) := by
  have hA : 90≤C.A := by have := C.hA;omega
  have hRows (j : Clock C.p) : ContDiff ℝ 3 (C.frame.force (rootRadius C.p j)) := by
    change ContDiff ℝ 3 ((ScheduledComparisonLaw.posteriorFrame hA C.k16 rfl C.cut
      C.hk C.hsc C.hU C.hlip C.x₀ C.hmode).force (rootRadius (C.s*C.A) j))
    exact actual_force_rows (A:=C.A) (K:=C.k) (s:=C.s)
      hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode j
  let R := fun w : ℝ×(X×X)=>((2*w.1,w.2.1),w.2.2)
  have hR : Continuous R := ((continuous_const.mul continuous_fst).prodMk continuous_snd.fst).prodMk continuous_snd.snd
  have h := (initialMomentumAt_contDiff_three C.frame C.p1 hRows).continuous.comp hR
  convert h using 1
  funext w
  change initialB C.frame (identityReads C.p X) (2*w.1) w.2=_
  simp [Function.comp_apply,R,initialB,identityReads,initialMomentumAt,
    VisitFreshLiteralThird.weights_convert C.p C.p1,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem actual (C : Data d) :
    Continuous (fun w : ℝ×Q=>star C (clip (1/2) w.1) w.2) := by
  let P := gibbs (scaledPotential C.U C.a)
  let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))
  let u := fun w : ℝ×Q=>clip (1/2) w.1
  have hu : Continuous u := continuous_const.max (continuous_fst.min continuous_const)
  let V := fun w : ℝ×Q=>w.2.1+u w • B C.frame (u w) w.2.1 w.2.2.1
  have hV : Continuous V := continuous_snd.fst.add (hu.smul ((root C).comp
    (hu.prodMk (continuous_snd.fst.prodMk continuous_snd.snd.fst))))
  let Z := fun w : ℝ×Q=>(Real.sqrt (1-(u w)^2),V w)
  have hZ : Continuous Z := ((continuous_const.sub (hu.pow 2)).sqrt).prodMk hV
  let H := fun w : ℝ×X=>fderiv ℝ (fderiv ℝ (GaussianConvolution.smoothedPotential P w.1)) w.2
  have hH : Continuous (H ∘ Z) := by
    apply continuous_iff_continuousAt.2
    intro w
    have hw : u w∈Icc (0:ℝ) (1/2) := clip_mem (by norm_num) _
    have hv : 0<1-(u w)^2 := by
      nlinarith only [hw.1,hw.2,mul_nonneg hw.1 (sub_nonneg.mpr hw.2)]
    exact (PosteriorHessianContinuity.smoothed_hessian_continuousAt P (Z w) (Real.sqrt_pos.mpr hv)).comp hZ.continuousAt
  exact ENNReal.continuous_ofReal.comp ((hH.clm_apply continuous_snd.snd.snd).clm_apply continuous_snd.snd.snd)

end
end ColdStartV13.V0808DirectStarMeas

#assert_standard_axioms ColdStartV13.V0808DirectStarMeas.root
#print axioms ColdStartV13.V0808DirectStarMeas.root
#assert_standard_axioms ColdStartV13.V0808DirectStarMeas.actual
#print axioms ColdStartV13.V0808DirectStarMeas.actual
