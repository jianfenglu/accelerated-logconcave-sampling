import ColdStartV13.VisitImpulseNativeExactProjection

namespace ColdStartV13.VisitEdropActualPreNoiseMeasurable
open ContinuousLinearMap MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitOuterArithmetic
open ColdStartV13.ExponentialSquareMoment ColdStartV13.HeatTail ColdStartV13.GibbsCurvature
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitImpulseEntropyChain ColdStartV13.VisitTerminalBlockPrice
open ColdStartV13.VisitImpulseScheduledFibrePrice
open ColdStartV13.VisitImpulseInitialAmbientRN
noncomputable section
variable {h d : ℕ}
local notation "X" => Space d

/-- Measurability of the same actual Ω₁ native entropy read used in its
law. The original lifetime local RN tape and initial shear already
supply Borel versions equal everywhere to these exact formulas. -/
theorem chart (C : Data d) (hh : h≤C.k) (g₁ g₂ : ℝ)
    (μ : Measure (State d (M C.p h))) [IsProbabilityMeasure μ] (hμ : HasMoment μ) :
    let J := lift (d:=d) (basis (slot (p:=C.p) (h:=h) none))
    Measurable (VisitImpulseNativeExactHead.formula C.frame J ∘
      VisitImpulseNativeExactLocal.formula (h:=h) C.frame g₁ g₂) := by
  intro J
  let F := C.frame
  let ν := gibbs (scaledPotential C.U C.a)
  let : IsProbabilityMeasure ν := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))
  have hA : 90≤C.A := by have := C.hA; omega
  have hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X :=
    lift_isometry _ (basis_unit _)
  have hF (v : ℝ) (hv : 0<v) (_ : v≤1) : ContDiff ℝ 1 (F.force v) :=
    (scheduled (r:=1) hA C.k16 rfl C.cut C.hk one_pos le_rfl
      C.hU C.hsc C.hlip C.x₀ C.hmode).2.1 v hv
  have hsmall := root_small hA C.k16 rfl C.cut C.hk
    C.hU C.hsc C.hlip C.x₀ C.hmode
  have hRaw : IsProbabilityMeasure μ := inferInstance
  have hRef : IsProbabilityMeasure ν := inferInstance
  obtain ⟨tape,_,hRun,_⟩ := @VisitImpulseNativeExactLocal.actual d C.A C.k C.s C.κ
    hA C.k16 rfl C.cut C.U C.hk C.hU C.hsc C.hlip C.x₀ C.hmode
    h hh g₁ g₂ ν hRef μ hRaw hμ
  have hRun' : run tape = VisitImpulseNativeExactLocal.formula (h:=h) F g₁ g₂ := hRun
  have hLocal : Measurable
      (VisitImpulseNativeExactLocal.formula (h:=h) F g₁ g₂) := by
    rw [←hRun']
    exact run_measurable tape
  obtain ⟨A,_,hRead,_⟩ := VisitImpulseInitialAmbientRN.shear F C.p1 hsmall hF ν J hJ
    (c:=1/2) (by norm_num)
  have hHead : Measurable (VisitImpulseNativeExactHead.formula F J) := by
    rw [←VisitImpulseNativeExactHead.shape F J hJ A hRead]
    exact A.measurable
  exact hHead.comp hLocal

end
end ColdStartV13.VisitEdropActualPreNoiseMeasurable
#print axioms ColdStartV13.VisitEdropActualPreNoiseMeasurable.chart
