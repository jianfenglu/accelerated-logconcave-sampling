import ColdStartV13.GibbsTransportAllLaws
import ColdStartV13.HeatEndpoint

/-! Common-noise Wasserstein contraction and the actual current displacement cost. -/
namespace ColdStartV13.KineticSmoothedTransport
open Filter MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.TransportFromLSI ColdStartV13.GibbsCurvature ColdStartV13.GibbsTransportAllLaws
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open scoped ENNReal ProbabilityTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A single Gaussian displacement in both coordinates contracts the
true infimum of quadratic costs. No optimal-plan existence is assumed. -/
theorem heat_transport_contraction (p q : Measure E) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (v : ℝ) :
    primalHalfW2Sq (heatLaw p v) (heatLaw q v) ≤ primalHalfW2Sq p q := by
  let Γ := stdGaussian E
  let F := fun z : (E×E)×E => (z.1.1+Real.sqrt v • z.2,z.1.2+Real.sqrt v • z.2)
  have hF : Measurable F := by unfold F; fun_prop
  unfold primalHalfW2Sq
  apply le_iInf
  intro γ
  have hγ : IsProbabilityMeasure γ.1 := by
    exact ⟨by rw [← Measure.fst_univ,γ.2.1,measure_univ]⟩
  let γ' := (γ.1.prod Γ).map F
  have hf : γ'.fst = heatLaw p v := by
    rw [← γ.2.1]
    unfold γ' Measure.fst heatLaw
    have hA : Measurable (fun z : E×E => z.1+Real.sqrt v • z.2) := by fun_prop
    have hC : ((γ.1.map Prod.fst).prod Γ) =
        (γ.1.prod Γ).map (Prod.map Prod.fst id) := by
      conv_lhs => rw [← Measure.map_id (μ:=Γ)]
      exact Measure.map_prod_map _ _ measurable_fst measurable_id
    rw [Measure.map_map measurable_fst hF]
    change _ = (((γ.1.map Prod.fst).prod Γ).map _)
    rw [hC,Measure.map_map hA (measurable_fst.prodMap measurable_id)]
    rfl
  have hs : γ'.snd = heatLaw q v := by
    rw [← γ.2.2]
    unfold γ' Measure.snd heatLaw
    have hA : Measurable (fun z : E×E => z.1+Real.sqrt v • z.2) := by fun_prop
    have hC : ((γ.1.map Prod.snd).prod Γ) =
        (γ.1.prod Γ).map (Prod.map Prod.snd id) := by
      conv_lhs => rw [← Measure.map_id (μ:=Γ)]
      exact Measure.map_prod_map _ _ measurable_snd measurable_id
    rw [Measure.map_map measurable_snd hF]
    change _ = (((γ.1.map Prod.snd).prod Γ).map _)
    rw [hC,Measure.map_map hA (measurable_snd.prodMap measurable_id)]
    rfl
  let g := fun z : E×E => ENNReal.ofReal (halfQuadraticCost z.1 z.2)
  have hg : Measurable g := by unfold g halfQuadraticCost; fun_prop
  have hL : (∫⁻ z, g z ∂γ') = ∫⁻ z, g z ∂γ.1 := by
    unfold γ'
    rw [lintegral_map hg hF]
    have H : (fun z => g (F z)) = fun z => g z.1 := by
      funext z
      simp only [F,g,halfQuadraticCost,add_sub_add_right_eq_sub]
    rw [H]
    have hG : Measurable (fun z : (E×E)×E => g z.1) := hg.comp measurable_fst
    rw [lintegral_prod _ hG.aemeasurable]
    simp
  exact (iInf_le _ ⟨γ',hf,hs⟩).trans_eq hL

/-- The original T₂ estimate continues to control the displacement
of any optimal map between the two jointly smoothed marginals. The
map and its equality with the exact cost are explicit hypotheses. -/
theorem smoothed_optimal_displacement_cost [Nontrivial E] (p : Measure E)
    [IsProbabilityMeasure p]
    {U : E→ℝ} {m : ℝ} (hm : 0 < m) (hU : Continuous U)
    (hsc : StrongConvexOn Set.univ m U)
    (hIQ : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hFin : klDiv p (gibbs U) ≠ ⊤)
    (v : ℝ) {T : E→E} (hT : Measurable T)
    (hcost : (∫⁻ z, ENNReal.ofReal (halfQuadraticCost z (T z)) ∂(heatLaw p v)) =
      primalHalfW2Sq (heatLaw p v) (heatLaw (gibbs U) v)) :
    MemLp (fun z => z-T z) 2 (heatLaw p v) ∧
      (∫ z, ‖z-T z‖^2 ∂(heatLaw p v)) ≤ 2*(klDiv p (gibbs U)).toReal/m := by
  let q := gibbs U
  let : IsProbabilityMeasure q := gibbs_probability hIQ
  let ν := heatLaw p v
  let : IsProbabilityMeasure ν := isProbabilityMeasure_heatLaw p v
  let f := fun z => halfQuadraticCost z (T z)
  have hfM : Measurable f := by unfold f halfQuadraticCost; fun_prop
  have hf0 : ∀ z, 0 ≤ f z := by intro z; unfold f halfQuadraticCost; positivity
  have hW := heat_transport_contraction p q v
  have hT2 := gibbs_quadraticTransport_all p hm hU hsc
  have hBound : ENNReal.ofReal m * (∫⁻ z, ENNReal.ofReal (f z) ∂ν) ≤ klDiv p q := by
    rw [show (∫⁻ z, ENNReal.ofReal (f z) ∂ν) =
      primalHalfW2Sq ν (heatLaw q v) from hcost]
    exact (mul_le_mul_of_nonneg_left hW bot_le).trans hT2
  have hFinI : (∫⁻ z, ENNReal.ofReal (f z) ∂ν) ≠ ⊤ := by
    intro h
    rw [h,ENNReal.mul_top (by positivity : ENNReal.ofReal m ≠ 0)] at hBound
    exact hFin (top_le_iff.mp hBound)
  have hfI := (lintegral_ofReal_ne_top_iff_integrable hfM.aestronglyMeasurable
    (Eventually.of_forall hf0)).mp hFinI
  have hSqI : Integrable (fun z => ‖z-T z‖^2) ν := by
    refine (hfI.const_mul 2).congr (Eventually.of_forall fun z => ?_)
    change 2*(‖z-T z‖^2/2) = _
    ring
  refine ⟨?_,?_⟩
  · exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hSqI
  · have h := ENNReal.toReal_mono hFin hBound
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hm.le,
      ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hfM.aestronglyMeasurable] at h
    change m*(∫ z, ‖z-T z‖^2/2 ∂ν) ≤ _ at h
    rw [integral_div] at h
    apply (le_div_iff₀ hm).mpr
    linarith only [h]

end
end ColdStartV13.KineticSmoothedTransport

#print axioms ColdStartV13.KineticSmoothedTransport.heat_transport_contraction
#print axioms ColdStartV13.KineticSmoothedTransport.smoothed_optimal_displacement_cost
