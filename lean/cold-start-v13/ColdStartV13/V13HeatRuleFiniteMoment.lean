import ColdStartV13.V13HeatRule
import ColdStartV13.HeatRuleMoments

/-! Source eq:heat under the manuscript's ordinary finite position second moment. -/
namespace ColdStartV13.V13HeatRuleFiniteMoment
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.HeatConditionalDissipation ColdStartV13.TwoNoiseDissipation
open ColdStartV13.V13HeatRule ColdStartV13.HeatRuleMoments
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.GibbsCurvature
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

local notation "Γ" => stdGaussian E

/-- Actual v13 heat rule, with the regression mark's integrability deduced
from the manuscript's finite position second moment. -/
theorem heat_rule_v13_of_memLp
    (ρ : Measure (E×E)) [IsProbabilityMeasure ρ] (hX : MemLp (Prod.fst : E×E→E) 2 ρ)
    {W : E→ℝ} {h b ell ξ : ℝ} (hb₀ : 0 < b) (hell : 0 ≤ ell) (hb : ell/2 ≤ b) (hξ : 0 ≤ ξ)
    (hW : Continuous W) (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 ≤ h) (hsc : StrongConvexOn Set.univ h W)
    (hFin : klDiv (ρ.map Prod.swap) ((Γ).prod (gibbs W)) ≠ ⊤)
    :
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    let u := ρ.map Prod.swap
    let : IsProbabilityMeasure u := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    let v := b^2
    let q := gibbs W
    let q' := heatLaw q v
    let κ := u.condKernel
    let τ := positionAfter u.fst κ v
    let σ := phaseAfter u.fst κ v ξ
    let Kmid := klDiv τ (τ.fst.prod Γ)
    let Kout := klDiv σ (τ.fst.prod Γ)
    let Imid := intermediatePositionEnergy ρ v q
    let Iout := afterPositionEnergy ρ v ξ q
    let Aₛ := klDiv u ((Γ).prod q)
    let Hout := klDiv σ (q'.prod Γ)
    let Rout := ENNReal.ofReal (ell^2/128*Iout) + ENNReal.ofReal ξ*Kout
    let D := ENNReal.ofReal (v/2*Imid) + ENNReal.ofReal (ξ/(1+ξ))*Kmid
    Rout ≤ D ∧ Hout+D ≤ Aₛ := by
  have hv : 0 < b^2 := sq_pos_of_pos hb₀
  have hs := heatLogScore_lipschitz hW hIW hh hsc hv
  have hL := rawRelativeScore_memLp ρ hX hs
  exact heat_rule_v13 ρ (hX.integrable (by norm_num)) hb₀ hell hb hξ hW hIW hh hsc hFin hL


omit [Nontrivial E] in
/-- The retained-position marginal is literally unchanged by the second
noise, so the output momentum KL in the heat rule is conditional KL. -/
theorem phaseAfter_fst (μ : Measure E) [IsProbabilityMeasure μ] (κ : Kernel E E)
    [IsMarkovKernel κ] (v ξ : ℝ) :
    (phaseAfter μ κ v ξ).fst = (positionAfter μ κ v).fst := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [phaseAfter,ColdStartV13.OURefreshConditional.refreshJoint_eq_compProd,Measure.fst_compProd]

/-- The extended entropy-spending version and the finite real-drop version
are equivalent under the available finite initial KL. -/
theorem finite_entropy_drop_of_extended {R D H A : ℝ≥0∞}
    (hA : A ≠ ⊤) (hR : R ≤ D) (hD : H+D ≤ A) :
    R.toReal ≤ D.toReal ∧ D.toReal ≤ A.toReal-H.toReal := by
  have hS : H+D ≠ ⊤ := ne_of_lt (hD.trans_lt hA.lt_top)
  obtain ⟨hHf,hDf⟩ := ENNReal.add_ne_top.mp hS
  have hh := ENNReal.toReal_mono hA hD
  rw [ENNReal.toReal_add hHf hDf] at hh
  exact ⟨ENNReal.toReal_mono hDf hR,by linarith⟩

end
end ColdStartV13.V13HeatRuleFiniteMoment
