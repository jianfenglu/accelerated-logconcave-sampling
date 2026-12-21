import ColdStartV13.VisitTerminalFiniteMarginalJets
import ColdStartV13.VisitFiniteGaussianProjection
import ColdStartV13.RelativeDeBruijn

namespace ColdStartV13.V0806RetainedGaussianTails
open Set MeasureTheory Real
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitGaussianProjectionMoments (retained_polynomial_moment marginal_lower_of_joint)
open ColdStartV13.VisitTerminalFiniteMarginalJets (marginal log_ratio)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal ContDiff
noncomputable section
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The output specifies the true retained marginal of the joint law and
a polynomial bound for the conditional discarded moments at *every*
retained input. It assumes no density lower bound on a single fibre. -/
def Retained (μ : Measure (X×V)) (m₀ : Measure X) (f : X×V→ℝ) (e : ℕ→ℕ) : Prop :=
  let m := fun x=>∫v:V,f (x,v)
  μ.fst=densityLaw m₀ m ∧ ContDiff ℝ ∞ m ∧ (∀x,0<m x) ∧
  (∃A L c b : ℝ,0<A ∧ 0<L ∧ 0<c ∧ 0<b ∧
    (∀x,m x≤A*exp (-c*‖x‖^2)) ∧ ∀x,L*exp (-b*‖x‖^2)≤m x) ∧
  (∀n,∃D≥0,∀x,‖iteratedFDeriv ℝ n m x‖≤D*(1+‖x‖)^(e n)*m x) ∧
  (∀n : ℕ,∃D≥0,∃k : ℕ,∀x,‖iteratedFDeriv ℝ (n+1) (log ∘ m) x‖≤D*(1+‖x‖)^k) ∧
  ∀k : ℕ,∃K>0,∀x,(∫v:V,‖v‖^k*f (x,v))/m x≤K*(1+‖x‖)^k

set_option maxHeartbeats 600000 in
theorem actual (μ : Measure (X×V)) (m₀ : Measure X) [SFinite m₀] (f : X×V→ℝ)
    (hμ : μ=densityLaw (m₀.prod (volume : Measure V)) f) (ht : TameRatio f 1)
    (hω : ContDiff ℝ ∞ f) (e : ℕ→ℕ)
    (hJ : ∀n,∃D≥0,∀z,‖iteratedFDeriv ℝ n f z‖≤D*(1+‖z‖)^(e n)*f z) :
    Retained μ m₀ f e := by
  let m := fun x=>∫v:V,f (x,v)
  obtain ⟨_,A,L,c,b,_,hA,hL,hc,hb,_,hU,hLow,_⟩ := ht
  obtain ⟨hm,hpos,hJets⟩ := marginal f hω hA hL hc hb hU hLow e hJ
  have g (a : ℝ) (ha : 0<a) := PosteriorEntropyEnvelope.gaussian_volume_integrable (E:=V) ha
  have hnon (x : X) (v : V) : 0≤f (x,v) :=
    (mul_nonneg hL.le (exp_nonneg _)).trans (hLow _)
  have hv (x : X) (v : V) : f (x,v)≤A*exp (-c*‖v‖^2) :=
    (hU _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (x,v)) 2) (neg_nonpos.mpr hc.le))) hA.le)
  have hInt (x : X) : Integrable (fun v : V=>f (x,v)) volume := by
    apply ((g c hc).const_mul A).mono' ((hω.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    exact ae_of_all _ (fun v=>by change ‖f (x,v)‖≤_; rw [Real.norm_of_nonneg (hnon x v)]; exact hv x v)
  obtain ⟨L',hL',hLower⟩ := marginal_lower_of_joint volume f hL hb.le hInt hLow (g b hb) (integral_exp_pos (g b hb))
  have half : 0<c/2 := by positivity
  let M := A*(∫v:V,exp (-(c/2)*‖v‖^2))
  have hM : 0<M := mul_pos hA (integral_exp_pos (g _ half))
  have hUpper (x : X) : m x≤M*exp (-(c/2)*‖x‖^2) := by
    have cmp (v : V) : f (x,v)≤(A*exp (-(c/2)*‖x‖^2))*exp (-(c/2)*‖v‖^2) := by
      refine (hU _).trans ?_
      rw [mul_assoc,←exp_add]
      apply mul_le_mul_of_nonneg_left _ hA.le
      apply exp_le_exp.mpr
      have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le (x,v)) 2
      have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (x,v)) 2
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hc.le]
    have hp := integral_mono (hInt x) ((g _ half).const_mul _) cmp
    rw [integral_const_mul] at hp
    exact hp.trans_eq (by dsimp only [M]; ring)
  refine ⟨?_,hm,hpos,⟨M,L',c/2,b,hM,hL',half,hb,hUpper,hLower⟩,hJets,
    log_ratio hm hpos e hJets,?_⟩
  · rw [hμ]
    change (densityLaw _ f).map Prod.fst=densityLaw m₀ m
    have hf : Measurable (ENNReal.ofReal ∘ f) := hω.continuous.measurable.ennreal_ofReal
    ext S hS
    unfold densityLaw
    rw [Measure.map_apply measurable_fst hS,withDensity_apply _ (measurable_fst hS),withDensity_apply _ hS]
    rw [show Prod.fst ⁻¹' S=S ×ˢ univ by ext z;simp]
    rw [setLIntegral_prod (μ:=m₀) (ν:=(volume:Measure V)) (s:=S) (t:=univ)
      (fun z=>ENNReal.ofReal (f z)) hf.aemeasurable]
    apply lintegral_congr
    intro x
    rw [Measure.restrict_univ]
    exact (ofReal_integral_eq_lintegral_ofReal (hInt x) (ae_of_all _ (hnon x))).symm
  · intro k
    obtain ⟨K,hK,hh⟩ := retained_polynomial_moment (volume : Measure V) k hA hL' hc hb.le (g _ (by positivity))
    refine ⟨K,hK,?_⟩
    intro x
    exact (hh ‖x‖ (fun v=>f (x,v)) (fun v=>‖v‖^k) (norm_nonneg _) (hInt x) (hnon x) (hv x)
      (hLower x) (continuous_norm.pow k).aestronglyMeasurable (fun _=>by positivity)
      (fun v=>pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg x]) k)).2

#print axioms actual
end
end ColdStartV13.V0806RetainedGaussianTails
