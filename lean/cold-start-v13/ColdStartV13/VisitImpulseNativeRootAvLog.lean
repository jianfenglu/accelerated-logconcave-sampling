import ColdStartV13.VisitImpulseRootQuadraticLog
import ColdStartV13.VisitImpulseNativeStaticRootPack
import ColdStartV13.VisitImpulseNativeTrueAvSquare

namespace ColdStartV13.VisitImpulseNativeRootAvLog
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitImpulseNativeTypedCovector
open ColdStartV13.VisitImpulseNativeTrueAvSource ColdStartV13.VisitImpulseNativeStaticRootPack
open ColdStartV13.VisitImpulseInitialAmbientRN ColdStartV13.VisitImpulseScheduledFibrePrice
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical
open ColdStartV13.GibbsCurvature ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.FisherHeatPointwise
open ColdStartV13.VisitImpulseInitialBlockRN ColdStartV13.InitialBlockCoordinates
open ColdStartV13.ExponentialSquareMoment ColdStartV13.HeatTail
open scoped ProbabilityTheory
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def ref (C : Data d) := gibbs (scaledPotential C.U C.a)

def root (C : Data d) : X→L[ℝ]Raw C :=
  lift (d:=d) (basis (0:Fin (Total C.p C.H+1)))

def row (C : Data d) : X×Raw C→ℝ :=
  rootDefect C.frame (ref C) (root C)

def read (C : Data d) (z : Param d×Raw C) : X×Raw C := (z.1.1.2,z.2)

theorem row_meas (C : Data d) : Measurable (row C) := by
  let P := ref C
  let J := root C
  have hA : 90≤C.A := by have := C.hA; omega
  let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))
  have hForce := (scheduled (r:=1) hA C.k16 rfl C.cut C.hk one_pos le_rfl
    C.hU C.hsc C.hlip C.x₀ C.hmode).2.1
  have hF (r : ℝ) (hr : 0<r) (_ : r≤1) : ContDiff ℝ 1 (C.frame.force r) := hForce r hr
  let Q := (ContinuousLinearMap.fst ℝ X (Raw C)).prod
    (J.adjoint.comp (ContinuousLinearMap.snd ℝ X (Raw C)))
  have hB : Continuous (initialBlock C.frame) :=
    (initialBlock_contDiff C.frame hF one_ne_zero).continuous
  have hZ : Continuous (fun z : X×Raw C=>z.1+(1/2:ℝ) • initialBlock C.frame (Q z)) :=
    continuous_fst.add ((hB.comp Q.continuous).const_smul (1/2:ℝ))
  exact ((defect_joint_measurable C.frame hF).comp Q.continuous.measurable).add
    (((logDensity_contDiff P (by norm_num : (0:ℝ)<1) 1).continuous.measurable.comp measurable_fst).sub
      ((logDensity_contDiff P (by norm_num : (0:ℝ)<1-(1/2:ℝ)^2) 1).continuous.measurable.comp hZ.measurable))

/-- The original initial log is integrable on the true original sampled Av
law. Uses only the same joint raw second moment; no uniform conditional
moment is introduced for the old position or momentum. -/
theorem actual (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (hΛ : HasMoment Λ) (ζ : Reduction C.p C.H) :
    Integrable (fun z=>row C (read C z)) (joint C step Λ ζ) := by
  let μ := joint C step Λ ζ
  let T := read C
  let ν := μ.map T
  have hT : Measurable T := by unfold T read; fun_prop
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hL : MemLp T 2 μ := VisitImpulseNativeTrueAvSquare.raw_pair C step Λ hΛ ζ
  have hD : MemLp (id : X×Raw C→X×Raw C) 2 ν :=
    (memLp_map_measure_iff stronglyMeasurable_id.aestronglyMeasurable hT.aemeasurable).2 hL
  have hQ : Integrable (fun z : X×Raw C=>(1+‖z‖)^2) ν :=
    ((memLp_const (p:=2) (μ:=ν) (1:ℝ)).add hD.norm).integrable_sq
  let P := ref C
  let J := root C
  let Z := (ContinuousLinearMap.fst ℝ X (Raw C)).prod
    (J.adjoint.comp (ContinuousLinearMap.snd ℝ X (Raw C)))
  let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))
  have hA : 90≤C.A := by have := C.hA; omega
  have hF (u : ℝ) (hu : 0<u) (_ : u≤1) : ContDiff ℝ 1 (C.frame.force u) :=
    (scheduled (r:=1) hA C.k16 rfl C.cut C.hk one_pos le_rfl
      C.hU C.hsc C.hlip C.x₀ C.hmode).2.1 u hu
  have hSmall := root_small hA C.k16 rfl C.cut C.hk C.hU C.hsc C.hlip C.x₀ C.hmode
  have hRoot : Integrable (row C) ν :=
    VisitImpulseRootQuadraticLog.initial_sheared_raw hQ C.frame C.p1 hSmall hF P
      (c:=1/2) (by norm_num) (fun z=>Z z) ⟨_,Z.lipschitzWith⟩
  exact (integrable_map_measure (row_meas C).aestronglyMeasurable hT.aemeasurable).mp hRoot

end
end ColdStartV13.VisitImpulseNativeRootAvLog
#print axioms ColdStartV13.VisitImpulseNativeRootAvLog.actual
