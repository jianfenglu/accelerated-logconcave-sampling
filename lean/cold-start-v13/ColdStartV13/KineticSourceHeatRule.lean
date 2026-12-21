import ColdStartV13.V13HeatRuleFiniteMoment
import ColdStartV13.ComparisonRefreshLink
import ColdStartV13.KineticSourcePhaseClock

/-! The generic heat/OU entropy drop is exactly the two Gaussian noises
of the source physical phase law. -/
namespace ColdStartV13.KineticSourceHeatRule
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonMomentStep
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.PhysicalLengthReplay
open ColdStartV13.KineticSourcePhaseClock
open ColdStartV13.V13HeatRuleFiniteMoment ColdStartV13.V13HeatRule
open ColdStartV13.ComparisonRefreshLink ColdStartV13.TwoNoiseDissipation ColdStartV13.HeatConditionalDissipation
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.GibbsCurvature
open ColdStartV13.ExponentialSquareMoment
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section

section Swap
variable {E : Type*} [MeasurableSpace E]

theorem klDiv_swap (μ : Measure (E×E)) (p q : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    klDiv (μ.map Prod.swap) (q.prod p) = klDiv μ (p.prod q) := by
  have h₁ := klDiv_map_le μ (p.prod q) measurable_swap
  rw [Measure.prod_swap] at h₁
  have hμ : (μ.map Prod.swap).map Prod.swap = μ := by
    rw [Measure.map_map measurable_swap measurable_swap]
    exact Measure.map_id
  have h₂ := klDiv_map_le (μ.map Prod.swap) (q.prod p) measurable_swap
  rw [hμ,Measure.prod_swap] at h₂
  exact le_antisymm h₁ h₂

end Swap

private theorem moment_id_memLp_two {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) (hM : HasMoment μ) : MemLp (id : E→E) 2 μ := by
  obtain ⟨a,ha,hI⟩ := hM
  apply (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2
  refine (hI.const_mul a⁻¹).mono' (continuous_norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [id_eq,Real.norm_of_nonneg (sq_nonneg _)]
  have h := Real.add_one_le_exp (a*‖z‖^2)
  have h'' := mul_le_mul_of_nonneg_left (show a*‖z‖^2 ≤ Real.exp (a*‖z‖^2) by linarith) (inv_nonneg.mpr ha.le)
  rwa [← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] at h''

variable {p d : ℕ} {q L : ℝ} [Nontrivial (Space d)]

/-- Exact manuscript relation (heat) for the actual phase. K₊ is the
momentum KL relative to the actual final position marginal. -/
theorem actual_phase_heat_rule (F : Frame p q L (Space d)) (n : ℕ) {ξ : ℝ}
    (hξ : 0 ≤ ξ) (hist : ℕ→ℝ×ℝ) (j : ℕ)
    {U : Space d→ℝ} {m ell : ℝ} (hell : 0 ≤ ell) (hU : Continuous U)
    (hIU : Integrable (fun x => Real.exp (-U x)) volume)
    (hm : 0 ≤ m) (hSC : StrongConvexOn Set.univ m U) :
    let Λ := actualShiftedPhase F n ξ hist j
    let Δ := phaseLaw F n ξ hist (j+1)
    let b := length (hist j).1 (hist j).2
    let v := b^2
    let Q := gibbs U
    let M := (Λ.map Prod.swap).fst
    let κ := (Λ.map Prod.swap).condKernel
    let mid := positionAfter M κ v
    let Kmid := klDiv mid (mid.fst.prod (stdGaussian (Space d)))
    let Kout := klDiv Δ (Δ.fst.prod (stdGaussian (Space d)))
    let Imid := intermediatePositionEnergy Λ v Q
    let Iout := afterPositionEnergy Λ v ξ Q
    let As := klDiv Λ (Q.prod (stdGaussian (Space d)))
    let Hout := klDiv Δ ((heatLaw Q v).prod (stdGaussian (Space d)))
    let R := ENNReal.ofReal (ell^2/128*Iout) + ENNReal.ofReal ξ*Kout
    let D := ENNReal.ofReal (v/2*Imid) + ENNReal.ofReal (ξ/(1+ξ))*Kmid
    ell/2 ≤ b → As ≠ ⊤ → R ≤ D ∧ Hout+D ≤ As := by
  intro Λ Δ b v Q M κ mid Kmid Kout Imid Iout As Hout R D hb hAs
  let : IsProbabilityMeasure Q := gibbs_probability hIU
  let : IsProbabilityMeasure (Λ.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (Λ.map Prod.swap).fst)
  have hb' : 0 < b := length_pos _ _
  obtain ⟨_,hW⟩ := frozenImpulse_lipschitz F n (hist j).1 (hist j).2
  let : IsProbabilityMeasure (phaseLaw F n ξ hist j) := (phaseLaw_hasMoment F n ξ hist j).1
  have hΛ := moment_id_memLp_two Λ
    (beforeNoiseLaw_hasMoment (phaseLaw_hasMoment F n ξ hist j).2 (baseLaw_exponential p (n+1) d) b hW)
  have hPosLp : MemLp (Prod.fst : Space d×Space d→Space d) 2 Λ :=
    hΛ.norm.mono' continuous_fst.aestronglyMeasurable (Filter.Eventually.of_forall (fun z => le_max_left _ _))
  have hKL : klDiv (Λ.map Prod.swap) ((stdGaussian (Space d)).prod Q) = As :=
    klDiv_swap Λ Q (stdGaussian (Space d))
  have hA := heat_rule_v13_of_memLp Λ hPosLp hb' hell hb hξ hU hIU hm hSC
    (hKL.symm ▸ hAs)
  have hD : M ⊗ₘ κ = Λ.map Prod.swap := (Λ.map Prod.swap).disintegrate κ
  have hswap : ((Λ.map Prod.swap).map Prod.swap) = Λ := by
    rw [Measure.map_map measurable_swap measurable_swap]
    exact Measure.map_id
  have hstep : Δ = phaseAfter M κ v ξ := by
    have hs := noisyPhase_eq_phaseAfter M κ hb'.le hξ
    rw [hD,hswap] at hs
    exact hs
  have hFst : Δ.fst = mid.fst := by rw [hstep]; exact phaseAfter_fst M κ v ξ
  dsimp only at hA
  change ENNReal.ofReal (ell^2/128*Iout) +
        ENNReal.ofReal ξ * klDiv (phaseAfter M κ v ξ) (mid.fst.prod (stdGaussian (Space d))) ≤ D ∧
      klDiv (phaseAfter M κ v ξ) ((heatLaw Q v).prod (stdGaussian (Space d)))+D ≤ _ at hA
  rw [← hstep,← hFst,hKL] at hA
  exact hA

end
end ColdStartV13.KineticSourceHeatRule

#print axioms ColdStartV13.KineticSourceHeatRule.actual_phase_heat_rule
