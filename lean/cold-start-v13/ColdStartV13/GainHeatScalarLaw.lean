import ColdStartV13.OrderedGainLaw

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology NNReal
open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.GainAngleRead ColdStartV13.GainAngleFlow
open ColdStartV13.OrderedGainLaw ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open private moveAncillary rotate_apply from ColdStartV13.GaussianObservationTwo

namespace ColdStartV13.GainHeatScalarLaw

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem pair_axis_first_marginal (μ : Measure E) [IsProbabilityMeasure μ] (x : E)
    {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    (pairObservationJoint μ x r t 0).fst.fst =
      (linearObservationJoint μ x r t (Real.sqrt (1-t^2))).fst := by
  have hN : gainNorm t 0 = t := by unfold gainNorm; simp [Real.sqrt_sq ht]
  have hc : rowCos t 0 = 1 := by unfold rowCos; rw [hN]; split <;> simp_all
  have hd : rowSin t 0 = 0 := by unfold rowSin; rw [hN]; split <;> simp_all
  have hs : noiseScale t 0 = Real.sqrt (1-t^2) := by unfold noiseScale; rw [hN]
  rw [pairObservationJoint_eq_rotate_scalar μ x t 0 hr,hN,hs,hc,hd]
  have hrI (p : (E×E)×E) : (rotate (1:ℝ) (0:ℝ) p.1,p.2) = p := by
    rw [rotate_apply]
    simp
  simp_rw [hrI]
  rw [Measure.map_id']
  let J := linearObservationJoint μ x r t (Real.sqrt (1-t^2))
  let Γ := stdGaussian E
  change ((J.prod Γ).map moveAncillary).fst.fst = J.fst
  have hm : Measurable (moveAncillary : (E×E)×E → (E×E)×E) := by unfold moveAncillary; fun_prop
  change (((J.prod Γ).map moveAncillary).map Prod.fst).map Prod.fst = J.map Prod.fst
  rw [Measure.map_map measurable_fst measurable_fst,
    Measure.map_map (measurable_fst.comp measurable_fst) hm]
  have he : (Prod.fst : E×E→E) ∘ (Prod.fst : (E×E)×E→E×E) ∘ moveAncillary =
      (Prod.fst : E×E→E) ∘ (Prod.fst : (E×E)×E→E×E) := rfl
  change (J.prod Γ).map ((Prod.fst : E×E→E) ∘ (Prod.fst : (E×E)×E→E×E) ∘ moveAncillary) = _
  rw [he,← Measure.map_map measurable_fst measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]

set_option maxHeartbeats 950000 in
/-- The scalar physical axis observation, with the ancillary standard
Gaussian removed from the exact ordered two-leg law. -/
theorem v13_axis_observation_map {U : E→ℝ} {κ a r s b e : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hbs : s < b)
    (he : 0 < e) (x : E)
    (A : ℝ→ℝ→E→E→E) (hA₀ : ∀ θ x w, A 0 θ x w = w)
    (hAC : ContDiffOn ℝ 1 (fun p : AngleState E => A p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Ioo (-b) b ×ˢ (Set.univ : Set (ℝ×(E×E)))))
    (hPos : ∀ u ∈ Ioo (-b) b, ∀ θ, |θ| ≤ e → 0 < 1-u^2-θ^2)
    (hDt : ∀ u ∈ Ioo (-b) b, ∀ θ, |θ| ≤ e → ∀ y w,
      HasDerivAt (fun v => A v θ y w)
        (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
          (r*Real.sqrt (1-u^2-θ^2)) (y+(r*u) • A u θ y w)) u)
    (t : ℝ) (ht : t ∈ Icc 0 s) :
    let μ := gibbs (scaledPotential U a)
    Measure.map (A t 0 x) (stdGaussian E) =
      (linearObservationJoint μ x r t (Real.sqrt (1-t^2))).fst := by
  intro μ
  let γ := stdGaussian E
  let R := fun p : E×E => (A t 0 x p.1,p.2)
  have hb : 0 < b := hs.trans hbs
  have hPr : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode))
  let _ : IsProbabilityMeasure μ := hPr
  have hR := v13_ordered_gain_law hk ha hr hr1 hU hsc hLip x₀ hmode hs hbs he x A hA₀ hAC hPos hDt
    0 t (by simpa using he.le) (by simpa using hb) ht
  change Measure.map (fun z : E×E => (orderedRead A r x z.1 z.2 t 0,A 0 0 x z.2)) (γ.prod γ) = _ at hR
  simp only [orderedRead,ColdStartV13.GainAngleRead.shiftedCenter,mul_zero,zero_smul,add_zero,hA₀] at hR
  change (γ.prod γ).map R = _ at hR
  have htI : t ∈ Ioo (-b) b := ⟨by linarith [ht.1],ht.2.trans_lt hbs⟩
  have hAcont : Continuous (A t 0 x) := by
    have hEmb : ContDiff ℝ 1 (fun w : E => (t,(0:ℝ),x,w) : E→AngleState E) := by fun_prop
    have hM : MapsTo (fun w : E => (t,(0:ℝ),x,w) : E→AngleState E) Set.univ
        (Ioo (-b) b ×ˢ (Set.univ : Set (ℝ×(E×E)))) := fun _ _ => ⟨htI,mem_univ _⟩
    exact (contDiffOn_univ.mp (hAC.comp hEmb.contDiffOn hM)).continuous
  have hmR : Measurable R := (hAcont.measurable.comp measurable_fst).prodMk measurable_snd
  have hlast := congrArg Measure.fst hR
  change (((γ.prod γ).map R).map Prod.fst) = _ at hlast
  rw [Measure.map_map measurable_fst hmR] at hlast
  change (γ.prod γ).map (A t 0 x ∘ Prod.fst) = (pairObservationJoint μ x r t 0).fst.fst at hlast
  rwa [← Measure.map_map hAcont.measurable measurable_fst,Measure.map_fst_prod,measure_univ,
    one_smul,pair_axis_first_marginal μ x hr ht.1] at hlast

end
end ColdStartV13.GainHeatScalarLaw
