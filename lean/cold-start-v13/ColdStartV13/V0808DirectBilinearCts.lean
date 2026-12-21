import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectStarMeas
import ColdStartV13.V0808DirectCurvatureYoung
import ColdStartV13.PosteriorHessianContinuity

/-! The actual initial smoothed Hessian, its physical bilinear pairing and its
sharp diagonal table ray are jointly continuous along the clipped clock. -/
namespace ColdStartV13.V0808DirectBilinearCts
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.VisitTerminalCharts (clip clip_mem)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential gibbs_probability scaled_integrable gibbs_integrable_of_mode)
open ColdStartV13.V0808InitialHEBRootStarTable (star)
open ColdStartV13.V0808DirectCurvatureYoung (pair)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => X×(X×X)

theorem hessian (C : Data d) :
    Continuous (fun w : ℝ×Q=>fderiv ℝ (fderiv ℝ (V0808InitialHEBRootStarTable.V C (clip (1/2) w.1)))
      (w.2.1+(clip (1/2) w.1) • B C.frame (clip (1/2) w.1) w.2.1 w.2.2.1)) := by
  let P := gibbs (scaledPotential C.U C.a)
  let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))
  let u := fun w : ℝ×Q=>clip (1/2) w.1
  have hu : Continuous u := continuous_const.max (continuous_fst.min continuous_const)
  let V := fun w : ℝ×Q=>w.2.1+u w • B C.frame (u w) w.2.1 w.2.2.1
  have hV : Continuous V := continuous_snd.fst.add (hu.smul ((V0808DirectStarMeas.root C).comp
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
  exact hH

theorem positive (C : Data d) : Continuous (fun a : ℝ×Q=>star C (clip (1/2) a.1) a.2) :=
  V0808DirectStarMeas.actual C

theorem crossed (C : Data d) : Continuous (fun a : (ℝ×Q)×X=>pair C (clip (1/2) a.1.1) a.1.2 a.2) :=
  (((hessian C).comp continuous_fst).clm_apply continuous_fst.snd.snd.snd).clm_apply continuous_snd

end
end ColdStartV13.V0808DirectBilinearCts
#assert_standard_axioms ColdStartV13.V0808DirectBilinearCts.positive
#assert_standard_axioms ColdStartV13.V0808DirectBilinearCts.crossed
#print axioms ColdStartV13.V0808DirectBilinearCts.positive
#print axioms ColdStartV13.V0808DirectBilinearCts.crossed
