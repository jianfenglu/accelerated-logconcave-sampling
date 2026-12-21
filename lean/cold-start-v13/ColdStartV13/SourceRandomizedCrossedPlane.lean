import ColdStartV13.SourceCrossedPlaneData
import ColdStartV13.KineticCrossedPlane
import ColdStartV13.SourceScheduledFisher
import ColdStartV13.SourceSeedFisher
import ColdStartV13.ShiftedPlaneCurrent
import ColdStartV13.ConvexGibbsSecondMoment

/-! Actual randomized source crossed plane with the complete
physical conditional force, in both the seed and subsequent phases. -/
namespace ColdStartV13.SourceRandomizedCrossedPlane
open MeasureTheory ProbabilityTheory InformationTheory Filter Set InnerProductSpace
open ColdStartV13.SourceCrossedPlaneData ColdStartV13.KineticCrossedPlane
open ColdStartV13.SourceScheduledFisher ColdStartV13.SourceSeedFisher ColdStartV13.SourcePhaseFisher
open ColdStartV13.ActualMeanSlope ColdStartV13.ConvexGibbsSecondMoment
open ColdStartV13.ShiftedPlaneCurrent ColdStartV13.SourcePlaneMomentUse
open ColdStartV13.SourcePlaneIntegrability ColdStartV13.SourceShiftedPlane ColdStartV13.EntropyJacobian
open ColdStartV13.PastShiftedPlane ColdStartV13.RandomLengthDisintegration
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitArrayConditioning
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.HeatEquation
open ColdStartV13.GibbsCurvature ColdStartV13.HeatPosteriorUpper ColdStartV13.ScoreAlgebra
open scoped ENNReal RealInnerProductSpace ProbabilityTheory MeasureTheory
noncomputable section
variable {p d : ℕ} {q L : ℝ}

theorem source_phase_jointFisher_renderer (F : Frame p q L (Space d)) (n : ℕ)
    {ξ : ℝ} (hξ : 0 < ξ) (h : ℕ→ℝ×ℝ) (j : ℕ)
    {U V : Space d→ℝ} (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (hIU : Integrable (fun x => Real.exp (-U x)) volume)
    (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    (hTail : DensityTail (normalizedDensity U))
    (hUeq : gibbs U = (phaseLaw F n ξ h j).fst)
    {C : NNReal} (hLip : LipschitzWith C (fderiv ℝ V)) :
    let Λ := phaseLaw F n ξ h j
    ∃ R : Space d×Space d→ℝ, llr Λ ((gibbs V).prod (stdGaussian (Space d))) =ᵐ[Λ] R ∧
      Integrable (fun z : Space d×Space d => ‖gradient (fun y => R (y,z.2)) z.1‖^2) Λ ∧
      (gibbsFisher U V (gibbs U)).toReal ≤
        ∫ z : Space d×Space d, ‖gradient (fun y => R (y,z.2)) z.1‖^2 ∂Λ := by
  cases j with
  | zero =>
    intro Λ
    let γ := stdGaussian (Space d)
    have hΛ : Λ = γ.prod γ := rfl
    have hpos : gibbs U = γ := by
      rw [hUeq]
      change Λ.fst = _
      rw [hΛ,Measure.fst_prod]
    obtain ⟨hR,hI,hF⟩ := product_gibbs_positionFisher hU hV hIU hIV hTail hLip γ
    have hLP : Λ = (gibbs U).prod γ := by rw [hΛ,hpos]
    rw [hLP]
    exact ⟨_,hR,hI,hF.le⟩
  | succ j =>
    intro Λ
    obtain ⟨hSI,hF,R,hRN,hD⟩ :=
      scheduled_source_positionFisher F n hξ h j hU.continuous hV hIU hIV hUeq hLip
    have hEq : (fun z : Space d×Space d => ‖gradient (fun y => R (y,z.2)) z.1‖^2) =ᵐ[Λ]
        (fun z : Space d×Space d => ‖retainedPositionScore (scheduledPreNoise F n ξ h j)
          (length (h j).1 (h j).2) ξ V z‖^2) :=
      hD.mono fun z hz => congrArg (fun e : Space d => ‖e‖^2) (hz z.1)
    refine ⟨R,hRN,hSI.congr hEq.symm,?_⟩
    rw [hUeq,integral_congr_ae hEq]
    exact hF

theorem actual_randomized_crossed_plane (F : Frame p q L (Space d)) (n : ℕ) {ξ : ℝ}
    (hξ : 0 < ξ) (h : ℕ→ℝ×ℝ) (j : ℕ)
    {V : Space d→ℝ} (hV : ContDiff ℝ 1 V)
    (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    {m : ℝ} {C : NNReal} (hm : 0 < m) (hSC : StrongConvexOn univ m V)
    (hLip : LipschitzWith C (fderiv ℝ V)) {v : ℝ} (hv : 0 < v) (hwindow : 2*ξ*v ≤ 1)
    (K : Kernel (Space d) (Space d)) [IsMarkovKernel K]
    (hPlan : (heatLaw (pastPosition F n ξ j (pastLengths j h)) v ⊗ₘ K).snd =
      heatLaw (gibbs V) v) :
    let μ := sourceInputLaw F n ξ h j
    let p₀ := pastPosition F n ξ j (pastLengths j h)
    let Λ := phaseLaw F n ξ h j
    let b := length (h j).1 (h j).2
    let Γ := heatLaw p₀ v ⊗ₘ K
    let B := fun z : Input p (n+1) d×Space d => sourcePosition n z.1+Real.sqrt v • z.2
    let hB : Measurable B := by dsimp only [B,sourcePosition]; fun_prop
    let M := (μ.prod (stdGaussian (Space d))) ⊗ₘ K.comap B hB
    let g := meanSlope F n ξ h j
    ∃ R : Space d×Space d→ℝ, llr Λ ((gibbs V).prod (stdGaussian (Space d))) =ᵐ[Λ] R ∧
      Integrable (fun z : Space d×Space d => ‖gradient (fun y => R (y,z.2)) z.1‖^2) Λ ∧
      (klDiv p₀ (gibbs V)).toReal -
          (∫ x, forceGap V x (gradient V x) (g x) ξ ∂p₀) -
          v*(∫ z : Space d×Space d, ‖gradient (fun y => R (y,z.2)) z.1‖^2 ∂Λ) ≤
        (∫ z, Real.log (density p₀ v z.1)-Real.log (density (gibbs V) v z.2) ∂Γ) +
          (∫ z, inner ℝ (B z.1-z.2) (physicalMomentumDefect F n h j z.1.1) ∂M)/b := by
  intro μ p₀ Λ b Γ B hB M g
  obtain ⟨U,hU,hIU,hTail,hX,hDefect,hg,hG,hLog,hGap,hFI⟩ :=
    physical_crossed_plane_data F n ξ h j hV hm hSC hLip
  have hb : 0 < b := length_pos _ _
  have hUeq : gibbs U = p₀ := hX.symm.trans (sourcePosition_map F n ξ h j)
  have hp₀ : p₀ = Λ.fst := by
    unfold p₀ pastPosition Measure.fst
    rw [pastKernel_eq_frozenPhase F n ξ j h]
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hIU
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  let : IsProbabilityMeasure (heatLaw (gibbs U) v) := isProbabilityMeasure_heatLaw _ _
  let : IsProbabilityMeasure (heatLaw (gibbs V) v) := isProbabilityMeasure_heatLaw _ _
  let Γ' := heatLaw (gibbs U) v ⊗ₘ K
  let : IsProbabilityMeasure Γ' := inferInstanceAs (IsProbabilityMeasure (heatLaw (gibbs U) v ⊗ₘ K))
  have hΓ : Γ' = Γ := by unfold Γ' Γ; rw [hUeq]
  have hfst : Γ'.fst = heatLaw (gibbs U) v := Measure.fst_compProd _ _
  have hsnd : Γ'.snd = heatLaw (gibbs V) v := by rw [hΓ]; exact hPlan
  have hXmem := gibbs_position_memLp hU.continuous hIU hTail
  have hXheat := observed_position_memLp (gibbs U) hXmem v
  have hQV : MemLp (id : Space d→Space d) 2 (gibbs V) :=
    convex_gibbs_second_moment hV.continuous (hSC.convexOn (fun _ => by positivity)) hIV
  have hYheat := observed_position_memLp (gibbs V) hQV v
  have hZLp : MemLp (Prod.fst : Space d×Space d→Space d) 2 Γ' := by
    have h := (show MemLp (id : Space d→Space d) 2 (Γ'.map Prod.fst) by
      change MemLp (id : Space d→Space d) 2 Γ'.fst; rwa [hfst])
    exact h.comp_of_map measurable_fst.aemeasurable
  have hBLp : MemLp (Prod.snd : Space d×Space d→Space d) 2 Γ' := by
    have h := (show MemLp (id : Space d→Space d) 2 (Γ'.map Prod.snd) by
      change MemLp (id : Space d→Space d) 2 Γ'.snd; rwa [hsnd])
    exact h.comp_of_map measurable_snd.aemeasurable
  have hLogZM : Integrable (fun x => Real.log (density (gibbs U) v x)) (Γ'.map Prod.fst) := by
    change Integrable _ Γ'.fst
    exact hfst.symm ▸ log_density_integrable_on_L2 (gibbs U) hv hXheat
  have hLogBM : Integrable (fun x => Real.log (density (gibbs V) v x)) (Γ'.map Prod.snd) := by
    change Integrable _ Γ'.snd
    exact hsnd.symm ▸ log_density_integrable_on_L2 (gibbs V) hv hYheat
  have hLL := (hLogZM.comp_aemeasurable measurable_fst.aemeasurable).sub
    (hLogBM.comp_aemeasurable measurable_snd.aemeasurable)
  have hPlane := physical_randomized_shifted_plane μ hU hV hIU hIV hTail hm hSC hLip hv hξ
    hwindow hb K (sourcePosition_measurable n) hX hDefect g hg hG hLog hGap hFI hLL (hZLp.sub hBLp)
  obtain ⟨R,hRN,hIR,hBound⟩ := source_phase_jointFisher_renderer F n hξ h j hU hV hIU
    hIV hTail (hUeq.trans hp₀) hLip
  have hComp : (∫ x, ‖gradient V x-gradient U x‖^2 ∂gibbs U) ≤
      ∫ z : Space d×Space d, ‖gradient (fun y => R (y,z.2)) z.1‖^2 ∂Λ := by
    have hF := (actual_fisher_finite hU hV hIU hTail hLip).2.2
    rwa [hF] at hBound
  have hScale := mul_le_mul_of_nonneg_left hComp hv.le
  dsimp only at hPlane
  rw [hUeq] at hPlane hScale
  exact ⟨R,hRN,hIR,by linarith only [hPlane,hScale]⟩

end
end ColdStartV13.SourceRandomizedCrossedPlane
