import ColdStartV13.QuadraticTransportDuality
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! Quadratic transport tools for the v13 finite comparison path.
The gluing construction is the regular-conditional proof used by
Samplinglib's `TransportGluing` and `WassersteinTriangle`; here it is
written for the exact half-cost used by the posterior T₂ results. -/

namespace ColdStartV13.VisitPathMetric
open MeasureTheory ProbabilityTheory
open ColdStartV13.TransportFromLSI
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

abbrev Plan (p q : Measure E) := {π : Measure (E × E) // π.fst = p ∧ π.snd = q}

def planDisplacement (π : Measure (E×E)) : ℝ≥0∞ :=
  eLpNorm (fun z : E×E => z.1-z.2) 2 π

def distance (p q : Measure E) : ℝ≥0∞ :=
  ⨅ π : Plan p q, planDisplacement π.1

theorem planDisplacement_sq (π : Measure (E×E)) :
    planDisplacement π ^ 2 =
      2*(∫⁻ z, ENNReal.ofReal (halfQuadraticCost z.1 z.2) ∂π) := by
  have hM : Measurable (fun z : E×E => z.1-z.2) := measurable_fst.sub measurable_snd
  have hC : Measurable (fun z : E×E => ENNReal.ofReal (halfQuadraticCost z.1 z.2)) := by
    unfold halfQuadraticCost
    fun_prop
  unfold planDisplacement
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hM.aestronglyMeasurable]
  rw [show (2:ℝ≥0∞).toReal = 2 by simp, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num only [one_div_mul_cancel (by norm_num : (2:ℝ) ≠ 0), ENNReal.rpow_one]
  rw [← lintegral_const_mul _ hC]
  apply lintegral_congr
  intro z
  rw [ENNReal.rpow_two, ← ofReal_norm]
  change ENNReal.ofReal ‖z.1-z.2‖ ^ 2 = 2*ENNReal.ofReal (‖z.1-z.2‖^2/2)
  rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

omit [BorelSpace E] in
private theorem plan_nonempty (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    Nonempty (Plan p q) := ⟨⟨p.prod q, by simp [Measure.fst], by simp [Measure.snd]⟩⟩

theorem distance_sq (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    distance p q ^ 2 = 2*primalHalfW2Sq p q := by
  let := plan_nonempty p q
  let g := ENNReal.orderIsoRpow 2 (by norm_num)
  change (⨅ π : Plan p q, planDisplacement π.1)^2 =
    2*(⨅ π : Plan p q, ∫⁻ z, ENNReal.ofReal (halfQuadraticCost z.1 z.2) ∂π.1)
  rw [← ENNReal.rpow_two]
  change g (⨅ π : Plan p q, planDisplacement π.1) = _
  rw [g.map_iInf, ENNReal.mul_iInf (by simp)]
  congr 1
  funext π
  change planDisplacement π.1 ^ (2:ℝ) = _
  rw [ENNReal.rpow_two,planDisplacement_sq]

theorem distance_le_of_half_cost (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {ε : ℝ} (hε : 0 ≤ ε) (h : primalHalfW2Sq p q ≤ ENNReal.ofReal (ε^2/2)) :
    distance p q ≤ ENNReal.ofReal ε := by
  have hh : distance p q ^ 2 ≤ (ENNReal.ofReal ε)^2 := by
    rw [distance_sq p q, ← ENNReal.ofReal_pow hε]
    calc
      2*primalHalfW2Sq p q ≤ 2*ENNReal.ofReal (ε^2/2) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        congr 1
        ring
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_two, ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ)<2)] at hh
  exact hh

theorem distance_le_map (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    {X Y : Ω→E} (hX : Measurable X) (hY : Measurable Y) :
    distance (μ.map X) (μ.map Y) ≤ eLpNorm (fun z => X z-Y z) 2 μ := by
  let P := μ.map (fun z => (X z,Y z))
  have hM := hX.prodMk hY
  have hP₁ : P.fst = μ.map X := by rw [Measure.fst,Measure.map_map measurable_fst hM]; rfl
  have hP₂ : P.snd = μ.map Y := by rw [Measure.snd,Measure.map_map measurable_snd hM]; rfl
  apply (iInf_le _ (⟨P,hP₁,hP₂⟩ : Plan (μ.map X) (μ.map Y))).trans_eq
  exact eLpNorm_map_measure (measurable_fst.sub measurable_snd).aestronglyMeasurable hM.aemeasurable

theorem distance_self (p : Measure E) : distance p p = 0 := by
  apply le_antisymm _ bot_le
  simpa using distance_le_map E p measurable_id measurable_id

variable [StandardBorelSpace E] [Nonempty E]

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E]
  [StandardBorelSpace E] [Nonempty E] in
private theorem measure_plan_probability {p q : Measure E} [IsProbabilityMeasure p] (π : Plan p q) :
    IsProbabilityMeasure π.1 :=
  ⟨by
    have h := congrArg (fun m : Measure E => m Set.univ) π.2.1
    simpa only [Measure.fst, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      measure_univ] using h⟩

omit [BorelSpace E] in
private theorem glue_plans (p q s : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (π : Plan p q) (ρ : Plan q s) :
    ∃ γ : Measure ((E×E)×E), γ.fst = π.1 ∧ γ.map (fun z => (z.1.2,z.2)) = ρ.1 := by
  let := measure_plan_probability π
  let := measure_plan_probability ρ
  let γ := π.1 ⊗ₘ Kernel.prodMkLeft E ρ.1.condKernel
  refine ⟨γ,Measure.fst_compProd _ _,?_⟩
  have hm : Measurable (fun z : (E×E)×E => (z.1.2,z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  ext t ht
  rw [Measure.map_apply hm ht, Measure.compProd_apply (ht.preimage hm)]
  change (∫⁻ z : E×E, ρ.1.condKernel z.2 (Prod.mk z.2 ⁻¹' t) ∂π.1) = ρ.1 t
  rw [← lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := ρ.1.condKernel) ht) measurable_snd]
  change (∫⁻ y, ρ.1.condKernel y (Prod.mk y ⁻¹' t) ∂π.1.snd) = _
  have he := π.2.2.trans ρ.2.1.symm
  rw [he, ← Measure.compProd_apply ht,Measure.disintegrate]

theorem distance_triangle (p q s : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    distance p s ≤ distance p q+distance q s := by
  unfold distance
  rw [ENNReal.add_iInf]
  apply le_iInf
  intro ρ
  rw [add_comm,ENNReal.add_iInf]
  apply le_iInf
  intro π
  obtain ⟨γ,hγ₁,hγ₂⟩ := glue_plans p q s π ρ
  let R (z : (E×E)×E) := (z.1.1,z.2)
  let Q (z : (E×E)×E) := (z.1.2,z.2)
  have hR : Measurable R := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hQ : Measurable Q := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hp : (γ.map R).fst = p := by
    rw [← π.2.1,← hγ₁]
    simp only [Measure.fst,Measure.map_map measurable_fst hR,Measure.map_map measurable_fst measurable_fst]
    rfl
  have hs : (γ.map R).snd = s := by
    rw [← ρ.2.2,← hγ₂]
    change (γ.map R).map Prod.snd = (γ.map Q).map Prod.snd
    rw [Measure.map_map measurable_snd hR, Measure.map_map measurable_snd hQ]
    rfl
  have hD : Measurable (fun z : E×E => z.1-z.2) := measurable_fst.sub measurable_snd
  have F {f : (E×E)×E → E×E} (hf : Measurable f) :
      planDisplacement (γ.map f) = eLpNorm ((fun z : E×E => z.1-z.2) ∘ f) 2 γ :=
    eLpNorm_map_measure hD.aestronglyMeasurable hf.aemeasurable
  refine (iInf_le (fun t : Plan p s => planDisplacement t.1) ⟨γ.map R,hp,hs⟩).trans ?_
  rw [← hγ₁,← hγ₂,add_comm]
  change planDisplacement (γ.map R) ≤ planDisplacement (γ.map Prod.fst)+planDisplacement (γ.map Q)
  rw [F hR,F measurable_fst,F hQ]
  have hd :
      (fun z : E×E => z.1-z.2) ∘ R =
      ((fun z : E×E => z.1-z.2) ∘ Prod.fst) + ((fun z : E×E => z.1-z.2) ∘ Q) := by
    funext z
    simp only [R,Q,Function.comp_apply,Pi.add_apply]
    abel
  rw [hd]
  exact eLpNorm_add_le (by norm_num)

end
end ColdStartV13.VisitPathMetric

#print axioms ColdStartV13.VisitPathMetric.distance_triangle
#print axioms ColdStartV13.VisitPathMetric.distance_le_of_half_cost
#print axioms ColdStartV13.VisitPathMetric.distance_le_map
