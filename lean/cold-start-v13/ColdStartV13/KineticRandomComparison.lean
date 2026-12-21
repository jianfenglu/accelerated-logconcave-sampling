import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticGaussianEndpoints
import ColdStartV13.KineticRandomEndpoint
import ColdStartV13.KineticGaussianTransport
import ColdStartV13.KineticVariancePlan
import ColdStartV13.HeatReverseMoments
import Mathlib.MeasureTheory.Function.L2Space

/-! # Actual cancellation with randomized endpoint couplings -/
namespace ColdStartV13.KineticRandomComparison
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.KineticGaussianEndpoints ColdStartV13.KineticRandomEndpoint
open ColdStartV13.KineticGaussianTransport ColdStartV13.KineticVariancePlan
open ColdStartV13.HeatReverseMoments ColdStartV13.HeatReverseDual
open ColdStartV13.TransportFromLSI ColdStartV13.GibbsCurvature
open scoped NNReal ENNReal ProbabilityTheory
open ColdStartV13.ApproxLMCTransfer
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem integrable_inner (μ : Measure ((E×E)×E)) {f g : (E×E)×E→E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z => inner ℝ (f z) (g z)) μ := by
  have h := L2.integrable_inner (𝕜:=ℝ) (hf.toLp f) (hg.toLp g)
  exact h.congr ((hf.coeFn_toLp.and hg.coeFn_toLp).mono (fun z ⟨h₁,h₂⟩ => by
    change inner ℝ (hf.toLp f z) (hg.toLp g z) = _
    rw [h₁,h₂]))

/-- In any retained old–new pair, the old endpoint, moved endpoint and
retained observation have L² from their exact scalar marginals. -/
private theorem lifted_memLp (Γ : Measure (E×E)) [IsProbabilityMeasure Γ]
    (κ : Kernel E E) [IsMarkovKernel κ]
    (h₁ : MemLp id 2 Γ.fst) (h₂ : MemLp id 2 Γ.snd)
    (hy : MemLp id 2 (Γ.fst ⊗ₘ κ).snd) :
    MemLp (fun z : (E×E)×E => z.1.1) 2 (retainedMove Γ κ) ∧
      MemLp (fun z : (E×E)×E => z.1.2) 2 (retainedMove Γ κ) ∧
        MemLp (Prod.snd : (E×E)×E→E) 2 (retainedMove Γ κ) := by
  let T := retainedMove Γ κ
  have hT : T.map Prod.fst = Γ := Measure.fst_compProd Γ _
  have hc₁ : T.map (fun z : (E×E)×E => z.1.1) = Γ.fst := by
    change T.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hT]
    rfl
  have hc₂ : T.map (fun z : (E×E)×E => z.1.2) = Γ.snd := by
    change T.map (Prod.snd ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_snd measurable_fst,hT]
    rfl
  have hc₃ : T.map Prod.snd = (Γ.fst ⊗ₘ κ).snd := by
    rw [← retainedMove_old Γ κ,Measure.snd,
      Measure.map_map measurable_snd
        (show Measurable (fun z : (E×E)×E => (z.1.1,z.2)) from
          (measurable_fst.comp measurable_fst).prodMk measurable_snd)]
    rfl
  exact ⟨(show MemLp id 2 _ from hc₁.symm ▸ h₁).comp_of_map
      (measurable_fst.comp measurable_fst).aemeasurable,
    (show MemLp id 2 _ from hc₂.symm ▸ h₂).comp_of_map
      (measurable_snd.comp measurable_fst).aemeasurable,
    (show MemLp id 2 _ from hc₃.symm ▸ hy).comp_of_map measurable_snd.aemeasurable⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem plan_cost_finite (Γ : Measure (E×E)) [IsProbabilityMeasure Γ]
    (h₁ : MemLp id 2 Γ.fst) (h₂ : MemLp id 2 Γ.snd) :
    planCost Γ ≠ ⊤ := by
  have h : MemLp (fun z : E×E => z.1-z.2) 2 Γ :=
    (h₁.comp_of_map measurable_fst.aemeasurable).sub (h₂.comp_of_map measurable_snd.aemeasurable)
  have hI : Integrable (fun z => halfQuadraticCost z.1 z.2) Γ :=
    (h.integrable_norm_pow' (p:=2)).div_const 2
  exact (lintegral_ofReal_ne_top_iff_integrable hI.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => by unfold halfQuadraticCost; positivity)).mpr hI

private theorem retained_cost_integral (Γ : Measure (E×E)) [IsProbabilityMeasure Γ]
    (κ : Kernel E E) [IsMarkovKernel κ] (b : ℝ) :
    (∫ z : (E×E)×E, ‖z.1.1-z.1.2‖^2/(2*b^2) ∂(retainedMove Γ κ)) =
      (planCost Γ).toReal/b^2 := by
  let g := fun z : E×E => halfQuadraticCost z.1 z.2
  have hg : StronglyMeasurable g := by unfold g halfQuadraticCost; fun_prop
  have hT : (retainedMove Γ κ).map Prod.fst = Γ := Measure.fst_compProd Γ _
  have hQ : (∫ z : (E×E)×E, g z.1 ∂(retainedMove Γ κ)) = (planCost Γ).toReal := by
    rw [← integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable,hT]
    exact integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun z => by unfold g halfQuadraticCost; positivity)
      hg.aestronglyMeasurable
  rw [← hQ,← integral_div]
  apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  unfold g halfQuadraticCost
  ring

private theorem lower_transfer {a c w S J : ℝ≥0∞} {b η : ℝ} (_hb : 0 < b)
    (hη : 0 ≤ η) (hJ : J ≠ ⊤) (hS : S ≠ ⊤) (hc : c ≠ ⊤)
    (ha : a = ENNReal.ofReal (b^2)⁻¹) (hNear : c ≤ w+ENNReal.ofReal η)
    (hLow : a*w+S ≤ J) :
    c.toReal/b^2+S.toReal-η/b^2 ≤ J.toReal := by
  have hd := mul_le_mul_of_nonneg_left hNear (show 0 ≤ a from bot_le)
  rw [mul_add] at hd
  have h : a*c+S ≤ J+a*ENNReal.ofReal η := by
    calc
      _ ≤ (a*w+a*ENNReal.ofReal η)+S := add_le_add_left hd _
      _ = (a*w+S)+a*ENNReal.ofReal η := by ac_rfl
      _ ≤ _ := add_le_add_left hLow _
  subst a
  have hFinA := ENNReal.ofReal_ne_top (r:=(b^2)⁻¹)
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hJ,
    ENNReal.mul_ne_top hFinA ENNReal.ofReal_ne_top⟩) h
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hFinA hc) hS,
    ENNReal.toReal_add hJ (ENNReal.mul_ne_top hFinA ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg b)),ENNReal.toReal_ofReal hη] at hh
  simpa only [div_eq_mul_inv,mul_comm _ ((b^2)⁻¹),sub_le_iff_le_add] using hh

/-- The real forward/reverse comparison for two actual randomized
endpoint plans. Exact individual costs disappear; only 2η/b² remains.
The input entropy bound A_s can be supplied by physical Gaussian DPI. -/
theorem randomized_transport_cancellation [Nontrivial E]
    (Q Γz Γb : Measure (E×E)) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure Γz] [IsProbabilityMeasure Γb]
    (p : Measure E) [IsProbabilityMeasure p] {U : E→ℝ} {L : ℝ≥0}
    (hU : ContDiff ℝ 1 U) (hconv : ConvexOn ℝ (Set.univ : Set E) U)
    (hLip : LipschitzWith L (fderiv ℝ U))
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {v b η A : ℝ} (hv : 0 < v) (hb : 0 < b) (hη : 0 ≤ η)
    (hB : Q.snd = HeatTail.heatLaw p v)
    (hz₁ : Γz.fst = Q.fst) (hz₂ : Γz.snd = gibbs U)
    (hb₁ : Γb.fst = Q.snd) (hb₂ : Γb.snd = HeatTail.heatLaw (gibbs U) (b^2))
    (hZ2 : MemLp id 2 Q.fst) (hB2 : MemLp id 2 Q.snd)
    (hρ : MemLp id 2 (gibbs U)) (hρ' : MemLp id 2 (HeatTail.heatLaw (gibbs U) (b^2)))
    (hNearZ : planCost Γz ≤ primalHalfW2Sq Q.fst (gibbs U)+ENNReal.ofReal η)
    (hNearB : planCost Γb ≤ primalHalfW2Sq Q.snd (HeatTail.heatLaw (gibbs U) (b^2))+ENNReal.ofReal η)
    (hFin : klDiv Q (forwardReference (gibbs U) b) ≠ ⊤)
    (hA : (klDiv Q (forwardReference (gibbs U) b)).toReal ≤ A) :
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    let Qs := Q.map Prod.swap
    let : IsProbabilityMeasure Qs :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
    let Tz := retainedMove Γz Q.condKernel
    let Tb := retainedMove Γb Qs.condKernel
    let zW := ∫ z : (E×E)×E, inner ℝ (z.1.1-z.1.2) (b⁻¹ • (z.1.1-z.2))/b ∂Tz
    let bW := ∫ z : (E×E)×E, inner ℝ (z.1.1-z.1.2) (b⁻¹ • (z.2-z.1.1))/b ∂Tb
    let Lb := ∫ z : (E×E)×E, (Real.log (HeatEquation.density p v z.1.1) -
      Real.log (HeatEquation.density (gibbs U) (b^2) z.1.2)) ∂Tb
    zW-bW ≤ 2*A-3/2*(klDiv Q.fst (gibbs U)).toReal-Lb+2*η/b^2 := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let ρ := gibbs U
  let : IsProbabilityMeasure ρ := gibbs_probability hi
  let Qs := Q.map Prod.swap
  let : IsProbabilityMeasure Qs :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  let R := forwardReference ρ b
  let : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let Tz := retainedMove Γz Q.condKernel
  let Tb := retainedMove Γb Qs.condKernel
  let Qz' := movedLaw Γz Q.condKernel
  let Qb' := (movedLaw Γb Qs.condKernel).map Prod.swap
  let : IsProbabilityMeasure Qb' :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  have hQ : Γz.fst ⊗ₘ Q.condKernel = Q := hz₁ ▸ Q.disintegrate Q.condKernel
  have hQs₁ : Qs.fst = Q.snd := by
    unfold Qs Measure.fst Measure.snd
    rw [Measure.map_map measurable_fst measurable_swap]
    rfl
  have hQs₂ : Qs.snd = Q.fst := by
    unfold Qs Measure.fst Measure.snd
    rw [Measure.map_map measurable_snd measurable_swap]
    rfl
  have hQs : Γb.fst ⊗ₘ Qs.condKernel = Qs := (hb₁.trans hQs₁.symm) ▸ Qs.disintegrate Qs.condKernel
  have hA₁ : Qz'.fst = ρ := (movedLaw_fst Γz Q.condKernel).trans hz₂
  have hA₂ : Qz'.snd = Q.snd := by dsimp only [Qz']; rw [movedLaw_snd,hQ]
  have hB₁ : Qb'.fst = Q.fst := by
    unfold Qb' Measure.fst
    rw [Measure.map_map measurable_fst measurable_swap]
    change (movedLaw Γb Qs.condKernel).snd = _
    rw [movedLaw_snd,hQs,hQs₂]
    rfl
  have hB₂ : Qb'.snd = HeatTail.heatLaw ρ (b^2) := by
    unfold Qb' Measure.snd
    rw [Measure.map_map measurable_snd measurable_swap]
    change (movedLaw Γb Qs.condKernel).fst = _
    rw [movedLaw_fst,hb₂]
  have hR₁ : gaussianJoint ρ id (b^2) = R := by
    unfold gaussianJoint R forwardReference
    rw [Real.sqrt_sq hb.le]
    rfl
  have hR₂ : heatReferenceJoint ρ (b^2) = R := by
    unfold heatReferenceJoint R forwardReference
    rw [Real.sqrt_sq hb.le]
  have hULz := forward_random_endpoint_upper Q Γz ρ hb hz₁ hz₂ hZ2 hB2 hρ hFin
  have hULb := reverse_random_endpoint_upper Q Γb p ρ hv hb hB hb₁ hb₂ hZ2 hB2 hρ' hFin
  dsimp only at hULz hULb
  have hLower₁ := forward_transport_lower ρ Qz' hb hA₁ (hA₂.symm ▸ hB2) hρ'
  rw [hA₂,hR₁] at hLower₁
  have hLower₂ := reverseHeat_gibbs hU hconv hLip hi (sq_pos_of_pos hb) Qb' hB₂
  rw [hB₁,hR₂] at hLower₂
  have hHfin : klDiv Q.fst ρ ≠ ⊤ := by
    have hr : R.fst = ρ := by
      rw [← hR₂,heatReferenceJoint_fst]
    have h := klDiv_map_le Q R measurable_fst
    change klDiv Q.fst R.fst ≤ _ at h
    rw [hr] at h
    exact ne_top_of_le_ne_top hFin h
  have hCostB : planCost Γb ≠ ⊤ := plan_cost_finite Γb (hb₁.symm ▸ hB2) (hb₂.symm ▸ hρ')
  have hCostZ : planCost Γz ≠ ⊤ := plan_cost_finite Γz (hz₁.symm ▸ hZ2) (hz₂.symm ▸ hρ)
  have hLow₁ := lower_transfer hb hη hULz.1 ENNReal.zero_ne_top hCostB rfl hNearB (by simpa using hLower₁)
  simp only [ENNReal.toReal_zero,add_zero] at hLow₁
  have hSf : klDiv Q.fst ρ/2 ≠ ⊤ := ENNReal.div_ne_top hHfin (by norm_num)
  have hLow₂ := lower_transfer hb hη hULb.1 hSf hCostZ rfl hNearZ hLower₂
  rw [ENNReal.toReal_div,ENNReal.toReal_ofNat] at hLow₂
  obtain ⟨hZ,hZ',hY⟩ := lifted_memLp Γz Q.condKernel (hz₁.symm ▸ hZ2) (hz₂.symm ▸ hρ) (hQ.symm ▸ hB2)
  obtain ⟨hB₀,hB₀',hW⟩ := lifted_memLp Γb Qs.condKernel (hb₁.symm ▸ hB2) (hb₂.symm ▸ hρ')
    (hQs.symm ▸ hQs₂.symm ▸ hZ2)
  have hzW := (integrable_inner Tz (hZ.sub hZ') ((hZ.sub hY).const_smul b⁻¹)).div_const b
  have hbW := (integrable_inner Tb (hB₀.sub hB₀') ((hW.sub hB₀).const_smul b⁻¹)).div_const b
  have hZc := ((hZ.sub hZ').integrable_norm_pow' (p:=2)).div_const (2*b^2)
  have hBc := ((hB₀.sub hB₀').integrable_norm_pow' (p:=2)).div_const (2*b^2)
  change Integrable (fun z : (E×E)×E => inner ℝ (z.1.1-z.1.2) (b⁻¹ • (z.1.1-z.2))/b) Tz at hzW
  change Integrable (fun z : (E×E)×E => inner ℝ (z.1.1-z.1.2) (b⁻¹ • (z.2-z.1.1))/b) Tb at hbW
  change Integrable (fun z : (E×E)×E => ‖z.1.1-z.1.2‖^2/(2*b^2)) Tz at hZc
  change Integrable (fun z : (E×E)×E => ‖z.1.1-z.1.2‖^2/(2*b^2)) Tb at hBc
  have hEz := integral_add hzW.neg hZc
  have hEb := integral_add hbW hBc
  simp only [Pi.neg_apply] at hEz
  rw [integral_neg,retained_cost_integral] at hEz
  rw [retained_cost_integral] at hEb
  have HA := hULz.2
  have HB := hULb.2
  simp only [neg_div] at hEz HA
  rw [hEz] at HA
  rw [hEb] at HB
  dsimp only
  dsimp only [ρ,Tz,Tb,Qs,R,Qz',Qb'] at HA HB hLow₁ hLow₂
  rw [mul_div_assoc (2:ℝ) η (b^2)]
  linarith only [HA,HB,hLow₁,hLow₂,hA]

end
end ColdStartV13.KineticRandomComparison

#print axioms ColdStartV13.KineticRandomComparison.randomized_transport_cancellation

#assert_standard_axioms ColdStartV13.KineticRandomComparison.randomized_transport_cancellation
#print axioms ColdStartV13.KineticRandomComparison.randomized_transport_cancellation
