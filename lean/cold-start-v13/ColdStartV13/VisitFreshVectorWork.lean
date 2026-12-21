import ColdStartV13.VisitFreshSkewOrbit
open Set Filter MeasureTheory
open scoped Topology Interval
namespace ColdStartV13.VisitFreshVectorWork
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
/-- Stationarity along the genuine invariant autonomous orbit for any C¹ test
with integrable value and integrable *directional* derivative. No requirement
on the norm of the full test gradient or a weighted-tail product. -/
theorem work {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (γ : Measure E) [IsProbabilityMeasure γ] (V : E→E) (hV : Continuous V)
    (Ψ : ℝ→E→E) (h0 : ∀ z,Ψ 0 z=z)
    (hJ : ContinuousOn (fun p : ℝ×E=>Ψ p.1 p.2) (Icc (0:ℝ) 1 ×ˢ univ))
    (hpres : ∀ t∈Icc (0:ℝ) 1,MeasurePreserving (Ψ t) γ γ)
    (hd : ∀ t∈Icc (0:ℝ) 1,∀ z,HasDerivAt (fun u=>Ψ u z) (V (Ψ t z)) t)
    (g : E→H) (hg : ContDiff ℝ 1 g) (hi : Integrable g γ)
    (hG : Integrable (fun z=>fderiv ℝ g z (V z)) γ) :
    ∫ z, fderiv ℝ g z (V z) ∂γ=0 := by
  let J := fun z=>fderiv ℝ g z (V z)
  have hJC : Continuous J := (hg.continuous_fderiv one_ne_zero).clm_apply hV
  let c := fun t : ℝ=>max 0 (min 1 t)
  have hc (t) : c t∈Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have hc' (t : ℝ) (ht:t∈Icc (0:ℝ) 1) : c t=t := by simp [c,min_eq_right ht.2,max_eq_right ht.1]
  have hcc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  let Λ := fun p : ℝ×E=>Ψ (c p.1) p.2
  have hΛ : Continuous Λ := hJ.comp_continuous ((hcc.comp continuous_fst).prodMk continuous_snd) (fun p=>⟨hc _, mem_univ _⟩)
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  let : IsFiniteMeasure ν := by dsimp [ν];infer_instance
  let F := fun p : ℝ×E=> J (Λ p)
  have hm : Continuous F := hJC.comp hΛ
  have he (t : ℝ) (f : E→ℝ) (hf : Continuous f) : (∫ z, f (Λ (t,z)) ∂γ)=∫ z, f z ∂γ := by
    have h := hpres (c t) (hc t)
    have h' := integral_map h.measurable.aemeasurable (hf.aestronglyMeasurable (μ:=γ.map (Ψ (c t))))
    rw [h.map_eq] at h'
    exact h'.symm
  have heH (t : ℝ) (f : E→H) (hf : Continuous f) : (∫ z, f (Λ (t,z)) ∂γ)=∫ z, f z ∂γ := by
    have h := hpres (c t) (hc t)
    have h' := integral_map h.measurable.aemeasurable (hf.aestronglyMeasurable (μ:=γ.map (Ψ (c t))))
    rw [h.map_eq] at h'
    exact h'.symm
  have hL (t : ℝ) : Integrable (fun z=>F (t,z)) γ := by
    have h := hpres (c t) (hc t)
    have hi' : Integrable J (γ.map (Ψ (c t))) := by rw [h.map_eq];exact hG
    exact hi'.comp_measurable h.measurable
  have hI : Integrable F (ν.prod γ) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    refine ⟨.of_forall hL,?_⟩
    have h' : (fun t=>∫ z,‖F (t,z)‖ ∂γ)=(fun _ : ℝ=>∫ z,‖J z‖ ∂γ) :=
      funext fun t=>he t (fun z=>‖J z‖) hJC.norm
    rw [h'];exact integrable_const _
  have hFTC (z : E) : (∫ t, F (t,z) ∂ν)=g (Ψ 1 z)-g z := by
    have hC : ContinuousOn (fun u=>g (Ψ u z)) (Icc (0:ℝ) 1) :=
      hg.continuous.comp_continuousOn (fun _ h=> ((hd _ h z).continuousAt.continuousWithinAt))
    have hC' : Continuous (fun u=>F (u,z)) := hm.comp (continuous_id.prodMk continuous_const)
    have hD (u : ℝ) (hu : u∈Ioo (0:ℝ) 1) : HasDerivAt (fun u=>g (Ψ u z)) (F (u,z)) u := by
      have h := Ioo_subset_Icc_self hu
      simpa [F,Λ,J,hc' u h,Function.comp_def] using
        (hg.differentiable one_ne_zero (Ψ u z)).hasFDerivAt.comp_hasDerivAt u (hd u h z)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hC hD (hC'.intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le zero_le_one] at h
    simpa [h0,ν] using h
  have hswap := integral_integral_swap (f:=fun t z=>F (t,z)) hI
  change (∫ t, (∫ z,F (t,z) ∂γ) ∂ν)=(∫ z,(∫ t,F (t,z) ∂ν) ∂γ) at hswap
  have hJ' (t : ℝ) : (∫ z,F (t,z) ∂γ)=∫ z,J z ∂γ := heH t J hJC
  simp_rw [hJ',hFTC] at hswap
  have h1 : (1:ℝ)∈Icc (0:ℝ) 1 := by simp
  have h_1 := hpres 1 h1
  have hi1 : Integrable (fun z=>g (Ψ 1 z)) γ := by
    apply Integrable.comp_measurable (f:=Ψ 1) _ h_1.measurable
    rwa [h_1.map_eq]
  have he1 : (∫ z,g (Ψ 1 z) ∂γ)=∫ z,g z ∂γ := by simpa [Λ,hc' 1 h1] using heH 1 g hg.continuous
  rw [integral_sub hi1 hi,he1,sub_self] at hswap
  simpa [ν,Measure.real] using hswap
/-- The local fitted clock mean is small without bounding the full mean of
the comparator velocity by its RMS. Only the actual signed error is paid. -/
theorem fitted_mean {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (γ : Measure E) [IsProbabilityMeasure γ] (V : E→E) (hV : Continuous V)
    (Ψ : ℝ→E→E) (h0 : ∀ z,Ψ 0 z=z)
    (hJ : ContinuousOn (fun p : ℝ×E=>Ψ p.1 p.2) (Icc (0:ℝ) 1 ×ˢ univ))
    (hpres : ∀ t∈Icc (0:ℝ) 1,MeasurePreserving (Ψ t) γ γ)
    (hd : ∀ t∈Icc (0:ℝ) 1,∀ z,HasDerivAt (fun u=>Ψ u z) (V (Ψ t z)) t)
    (Φ dΦ : E→H) (hΦ : ContDiff ℝ 1 Φ) (hi : Integrable Φ γ)
    (hD : Integrable dΦ γ)
    (hr : MemLp (fun a=>dΦ a-fderiv ℝ Φ a (V a)) 2 γ) :
    ‖∫ z,dΦ z ∂γ‖^2≤∫ z,‖dΦ z-fderiv ℝ Φ z (V z)‖^2 ∂γ := by
  let Δ := fun z=>dΦ z-fderiv ℝ Φ z (V z)
  have hΔ : Integrable Δ γ := hr.integrable (by norm_num)
  have he : (fun z=>fderiv ℝ Φ z (V z))=dΦ-Δ := by funext z; dsimp [Δ];abel
  have hw := work γ V hV Ψ h0 hJ hpres hd Φ hΦ hi (he ▸ Integrable.sub hD hΔ)
  rw [he] at hw
  change (∫ z,dΦ z-Δ z ∂γ)=0 at hw
  rw [integral_sub hD hΔ,sub_eq_zero] at hw
  rw [hw]
  have hl : (∫ z,‖Δ z‖ ∂γ)≤Real.sqrt (∫ z,‖Δ z‖^2 ∂γ) := by
    have hh : MemLp (fun a=>‖Δ a‖) 2 γ := hr.norm
    have hc : MemLp (fun _ : E=>(1:ℝ)) 2 γ := memLp_const _
    simpa only [Real.inner_apply,one_mul,mul_one,norm_one,one_pow,integral_const,
      probReal_univ,one_smul,Real.sqrt_one,norm_norm] using ColdStartV13.VisitFreshActualSkew.work_le γ hc hh
  have h' := pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm _).trans hl) 2
  simpa only [Real.sq_sqrt (integral_nonneg fun _=>sq_nonneg _)] using h'

#print axioms work
#print axioms fitted_mean
end
end ColdStartV13.VisitFreshVectorWork
