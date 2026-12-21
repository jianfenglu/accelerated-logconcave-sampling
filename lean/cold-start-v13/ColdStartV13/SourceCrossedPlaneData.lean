import ColdStartV13.StandardAxiomAudit
import ColdStartV13.ActualMeanSlope
import ColdStartV13.SourcePlaneMomentUse
import Mathlib.Probability.Kernel.CondDistrib

/-! The exact original physical phase and table tape are the input of
the randomized supporting-plane wrapper. The actual conditional mean
of P−W is b times the already validated mean slope. -/
namespace ColdStartV13.SourceCrossedPlaneData
open MeasureTheory ProbabilityTheory InformationTheory Filter Set InnerProductSpace
open ColdStartV13.PastShiftedPlane ColdStartV13.ActualMeanSlope ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitArrayConditioning ColdStartV13.PhysicalLengthReplay
open ColdStartV13.RandomLengthDisintegration ColdStartV13.ExponentialSquareMoment
open ColdStartV13.SourceShiftedPlane ColdStartV13.EntropyJacobian ColdStartV13.GibbsCurvature
open ColdStartV13.SourcePlaneMomentUse ColdStartV13.HeatTail ColdStartV13.HeatEquation
open ColdStartV13.HeatPosteriorUpper ColdStartV13.ScoreAlgebra
open scoped ENNReal ProbabilityTheory RealInnerProductSpace MeasureTheory
noncomputable section

variable {p d : ℕ} {q L : ℝ}

def sourceInputLaw (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (h : ℕ→ℝ×ℝ) (j : ℕ) : Measure (Input p (n+1) d) :=
  (phaseLaw F n ξ h j).prod (baseLaw p (n+1) d)

instance sourceInputLaw_probability (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (h : ℕ→ℝ×ℝ) (j : ℕ) : IsProbabilityMeasure (sourceInputLaw F n ξ h j) := by
  let : IsProbabilityMeasure (phaseLaw F n ξ h j) := (phaseLaw_hasMoment F n ξ h j).1
  unfold sourceInputLaw
  infer_instance

def sourcePosition (n : ℕ) (z : Input p (n+1) d) : Space d := z.1.1

theorem sourcePosition_measurable (n : ℕ) :
    Measurable (sourcePosition (p:=p) (d:=d) n) := measurable_fst.comp measurable_fst

def physicalMomentumDefect (F : Frame p q L (Space d)) (n : ℕ) (h : ℕ→ℝ×ℝ)
    (j : ℕ) (z : Input p (n+1) d) : Space d := z.1.2-frozenImpulse F n (h j).1 (h j).2 z

theorem sourcePosition_map (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (h : ℕ→ℝ×ℝ) (j : ℕ) :
    (sourceInputLaw F n ξ h j).map (sourcePosition n) =
      pastPosition F n ξ j (pastLengths j h) := by
  unfold sourceInputLaw pastPosition
  rw [pastKernel_eq_frozenPhase]
  change ((phaseLaw F n ξ h j).prod (baseLaw p (n+1) d)).map (Prod.fst ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_fst measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]

theorem sourceDefect_condExp (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ) (h : ℕ→ℝ×ℝ) (j : ℕ) :
    let μ := sourceInputLaw F n ξ h j
    let f := physicalMomentumDefect F n h j
    let X := sourcePosition (p:=p) (d:=d) n
    let b := length (h j).1 (h j).2
    MemLp f 2 μ ∧
      μ[f | (inferInstance : MeasurableSpace (Space d)).comap X] =ᵐ[μ]
      fun ω => b • meanSlope F n ξ h j (X ω) := by
  intro μ f X b
  let φ := slopeGraph F n (h j).1 (h j).2
  let S := Prod.snd ∘ φ
  let ρ := slopeJoint F n ξ h j
  have hP : μ.map φ = ρ := rfl
  obtain ⟨_,hΦ⟩ := slopeGraph_lipschitz F n (h j).1 (h j).2
  have hS : Measurable S := measurable_snd.comp hΦ.continuous.measurable
  have hX : Measurable X := sourcePosition_measurable n
  have hM := hasMoment_memLp_two ρ (slopeJoint_hasMoment F n ξ h j)
  have hLp : MemLp (Prod.snd : Space d×Space d→Space d) 2 ρ :=
    hM.norm.mono' continuous_snd.aestronglyMeasurable (Eventually.of_forall fun z => le_max_right _ _)
  have hSL : MemLp S 2 μ := by
    change MemLp (Prod.snd ∘ φ) 2 μ
    apply (memLp_map_measure_iff continuous_snd.aestronglyMeasurable hΦ.continuous.measurable.aemeasurable).1
    rwa [hP]
  have hfEq : f = b • S := by
    funext z
    change physicalMomentumDefect F n h j z = b • (b⁻¹ • physicalMomentumDefect F n h j z)
    rw [smul_smul,mul_inv_cancel₀ (length_pos _ _).ne',one_smul]
  refine ⟨hfEq.symm ▸ hSL.const_smul b,?_⟩
  have hDis : μ.map (fun z => (X z,S z)) = μ.map X ⊗ₘ ρ.condKernel := by
    have hF := slopeJoint_fst F n ξ h j
    have hXL := sourcePosition_map F n ξ h j
    change ρ = (sourceInputLaw F n ξ h j).map (sourcePosition n) ⊗ₘ ρ.condKernel
    rw [hXL,← hF,ρ.disintegrate ρ.condKernel]
  have he := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hX hS hDis
  have he' := (hX.quasiMeasurePreserving μ).ae_eq_comp he
  have hSI : Integrable S μ := hSL.integrable (by norm_num)
  have hC : μ[S | (inferInstance : MeasurableSpace (Space d)).comap X] =ᵐ[μ]
      (fun z => meanSlope F n ξ h j (X z)) := by
    refine (condExp_ae_eq_integral_condDistrib hX hS.aemeasurable continuous_id.stronglyMeasurable
      hSI).trans ?_
    filter_upwards [he'] with z hz
    change (∫ g, g ∂condDistrib S X μ (X z)) = ∫ g, g ∂ρ.condKernel (X z)
    exact congrArg (fun m : Measure (Space d) => ∫ g, g ∂m) hz
  rw [hfEq]
  exact (condExp_smul b S _).trans (hC.mono fun ω hω => congrArg (fun l : Space d => b • l) hω)

theorem physical_crossed_plane_data (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (h : ℕ→ℝ×ℝ) (j : ℕ) {V : Space d→ℝ} (hV : ContDiff ℝ 1 V)
    {m : ℝ} {C : NNReal} (hm : 0 < m) (hSC : StrongConvexOn univ m V)
    (hLip : LipschitzWith C (fderiv ℝ V)) :
    let μ := sourceInputLaw F n ξ h j
    let f := physicalMomentumDefect F n h j
    let X := sourcePosition (p:=p) (d:=d) n
    let b := length (h j).1 (h j).2
    let g := meanSlope F n ξ h j
    ∃ U : Space d→ℝ, ContDiff ℝ 1 U ∧ Integrable (fun x => Real.exp (-U x)) volume ∧
      DensityTail (normalizedDensity U) ∧ μ.map X = gibbs U ∧
      MemLp f 2 μ ∧ (μ[f | (inferInstance : MeasurableSpace (Space d)).comap X] =ᵐ[μ]
        fun ω => b • g (X ω)) ∧ MemLp g 2 (gibbs U) ∧
      Integrable (gibbsLogRatio U V) (gibbs U) ∧
      Integrable (fun x => forceGap V x (gradient V x) (g x) ξ) (gibbs U) ∧
      Integrable (fun x => ‖gradient V x-gradient U x‖^2) (gibbs U) := by
  intro μ f X b g
  obtain ⟨U,hU,hIU,hUeq,hTail⟩ := pastPosition_gibbs F n ξ j h
  have hX := (sourcePosition_map F n ξ h j).trans hUeq.symm
  have hG : MemLp g 2 (gibbs U) := hUeq.symm ▸ meanSlope_memLp F n ξ h j
  obtain ⟨hf,hfC⟩ := sourceDefect_condExp F n ξ h j
  have hLog := logRatio_integrable hU hIU hTail hV hLip
  have hGap := forceGap_integrable hU hIU hTail hV hm hSC hLip hG ξ
  obtain ⟨hFI,_,_⟩ := actual_fisher_finite hU hV hIU hTail hLip
  exact ⟨U,hU,hIU,hTail,hX,hf,hfC,hG,hLog,hGap,
    (memLp_two_iff_integrable_sq_norm hFI.aestronglyMeasurable).1 hFI⟩

end
end ColdStartV13.SourceCrossedPlaneData

#assert_standard_axioms ColdStartV13.SourceCrossedPlaneData.sourceDefect_condExp
#assert_standard_axioms ColdStartV13.SourceCrossedPlaneData.physical_crossed_plane_data
