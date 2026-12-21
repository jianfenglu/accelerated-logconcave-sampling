import ColdStartV13.V0903TimeMarginalKL
import ColdStartV13.StandardAxiomAudit
namespace ColdStartV13.V0903TimeObservedWeak
open Set MeasureTheory Real Filter
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open scoped ENNReal Topology
noncomputable section

variable {E D : Type*} [MeasurableSpace E] [MeasurableSpace D]

theorem marginal (m : Measure E) [SFinite m] (q : Measure D) [SFinite q]
    (F : E×D→ℝ) (hF : Measurable F) (pf : ∀z,0≤F z)
    (hI : ∀x,Integrable (fun y=>F (x,y)) q) :
    (densityLaw (m.prod q) F).fst=densityLaw m (fun x=>∫y,F (x,y) ∂q) := by
  change (densityLaw (m.prod q) F).map Prod.fst=_
  ext B hB
  unfold densityLaw
  rw [Measure.map_apply measurable_fst hB,withDensity_apply _ (measurable_fst hB),withDensity_apply _ hB]
  change (∫⁻z in Prod.fst ⁻¹' B,ENNReal.ofReal (F z) ∂m.prod q)=_
  rw [show Prod.fst ⁻¹' B=B ×ˢ univ by ext;simp,setLIntegral_prod (μ:=m) (ν:=q) (s:=B)
    (t:=univ) _ hF.ennreal_ofReal.aemeasurable]
  apply lintegral_congr
  intro x
  rw [Measure.restrict_univ]
  exact (ofReal_integral_eq_lintegral_ofReal (hI x) (ae_of_all _ (fun y=>pf (x,y)))).symm

variable [NormedAddCommGroup E] [BorelSpace E]

/-- A single Haar tangent identifies the derivative of *every* bounded
test against the moving observed law, not just the scalar KL tangent. -/
theorem tested (m : Measure E) (gm : HasGaussianMass m) (M : ℝ→Measure E) (p j : ℝ→E→ℝ) {s a H U:ℝ}
    (ha : 0<a) (h : ∀ᶠ t in 𝓝 s,M t=densityLaw m (p t) ∧ Continuous (p t) ∧ Continuous (j t) ∧
      ∀x,HasDerivAt (fun v=>p v x) (j t x) t ∧ 0≤p t x ∧ ‖p t x‖≤U*exp (-a*‖x‖^2) ∧ ‖j t x‖≤H*exp (-a*‖x‖^2))
    (φ : E→ℝ) (hφ : Measurable φ) {K:ℝ} (hK:0≤K) (bd : ∀x,‖φ x‖≤K) :
    HasDerivAt (fun t=>∫x,φ x ∂M t) (∫x,φ x*j s x ∂m) s := by
  obtain ⟨δ,hδ,D⟩ := Metric.mem_nhds_iff.mp h
  let I := Metric.ball s δ
  have hs : s∈I := Metric.mem_ball_self hδ
  have hi : ∀ᶠ t in 𝓝 s,t∈I := Metric.ball_mem_nhds s hδ
  let F := fun t x=>φ x*p t x
  let J := fun t x=>φ x*j t x
  have if' : Integrable (p s) m := ((gm a ha).const_mul U).mono' (D hs).2.1.aestronglyMeasurable
    (ae_of_all _ fun x=>((D hs).2.2.2 x).2.2.1)
  have dm : ∀ᵐ x ∂m,∀ t∈I,‖J t x‖≤K*(H*exp (-a*‖x‖^2)) := ae_of_all _ fun x t ht=>by
    dsimp only [J];rw [norm_mul];exact mul_le_mul (bd _) ((D ht).2.2.2 x).2.2.2 (norm_nonneg _) hK
  have dh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=m) (F:=F) (F':=J)
    (Metric.ball_mem_nhds s hδ) (hi.mono fun t ht=>(hφ.mul (D ht).2.1.measurable).aestronglyMeasurable)
    (if'.bdd_mul hφ.aestronglyMeasurable (ae_of_all _ bd)) (hφ.mul (D hs).2.2.1.measurable).aestronglyMeasurable
    dm (((gm a ha).const_mul H).const_mul K) (ae_of_all _ (fun x t ht=>((D ht).2.2.2 x).1.const_mul (φ x)))).2
  apply dh.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds s hδ] with t ht
  rw [(D ht).1]
  unfold densityLaw
  rw [integral_withDensity_eq_integral_toReal_smul (D ht).2.1.measurable.ennreal_ofReal (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  exact integral_congr_ae (ae_of_all _ fun x=>by simp only [F,ENNReal.toReal_ofReal ((D ht).2.2.2 x).2.1,smul_eq_mul,mul_comm])

end
end ColdStartV13.V0903TimeObservedWeak
#assert_standard_axioms ColdStartV13.V0903TimeObservedWeak.tested
