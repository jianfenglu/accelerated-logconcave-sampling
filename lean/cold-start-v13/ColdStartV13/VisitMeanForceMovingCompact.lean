import ColdStartV13.VisitMeanForceCompactSource

/-! Actual finite-precision raw law against compact time-dependent tests.
The same compact projection supports both terms of the time derivative,
so no global density-derivative moment is needed. -/
namespace ColdStartV13.VisitMeanForceMovingCompact
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientMaterialLaw ColdStartV13.VisitCoefficientTransportEnergy
open ColdStartV13.VisitCoefficientCompactMotion ColdStartV13.RetainedWarmLikelihood
open ColdStartV13.VisitMeanForceSourceWeak ColdStartV13.VisitMeanForceCompactSource
open scoped Topology
noncomputable section
variable {m d:ℕ}
local notation "X"=>Space d
local notation "Y"=>ArraySpace m d
local notation "Γ"=>stdGaussian Y

theorem slice_support (T:ℝ×Y→ℝ) (hT:HasCompactSupport T) (t:ℝ):
    HasCompactSupport (fun y=>T (t,y)):=by
  let C:=Prod.snd '' tsupport T
  apply HasCompactSupport.intro (hT.image continuous_snd)
  intro y hy
  exact image_eq_zero_of_notMem_tsupport (fun h=>hy ⟨(t,y),h,rfl⟩)

theorem actual (μ:Measure X) [IsProbabilityMeasure μ] {β t:ℝ}
    (hb:0<β) (hβ:β^2<1) (e h:ℝ→Fin m→ℝ) {J:Set ℝ}
    (htJ:J∈𝓝 t) (hJ:IsCompact J)
    (he:∀s∈J,∀i,HasDerivAt (fun r=>e r i) (h s i) s)
    (hh:∀i,ContinuousOn (fun s=>h s i) J)
    (hm:∀s∈J,(∑i,e s i^2)=β^2)
    (T:ℝ×Y→ℝ) (hT:ContDiff ℝ 1 T) (hS:HasCompactSupport T):
    let ρ:=fun s=>rawLaw μ β (e s)
    let w:=velocity μ β (e t) (h t)
    HasDerivAt (fun s=>∫y,T (s,y) ∂ρ s)
      ((∫y,fderiv ℝ T (t,y) (1,0) ∂ρ t)+
        ∫y,fderiv ℝ (fun z=>T (t,z)) y (w y) ∂ρ t) t:=by
  intro ρ w
  have ht:=mem_of_mem_nhds htJ
  let C:=Prod.snd '' tsupport T
  have hC:IsCompact C:=hS.image continuous_snd
  have hZ (s:ℝ) (y:Y) (hy:y∉C):T (s,y)=0:=
    image_eq_zero_of_notMem_tsupport (fun h=>hy ⟨(s,y),h,rfl⟩)
  have hZD (s:ℝ) (y:Y) (hy:y∉C):fderiv ℝ T (s,y)=0:=
    image_eq_zero_of_notMem_tsupport (fun h=>hy ⟨(s,y),tsupport_fderiv_subset ℝ h,rfl⟩)
  let E:=fun s y=>T (s,y)-T (t,y)
  let F:=fun s y=>weight μ β (e s) y*E s y
  let D:=fun q:ℝ×Y=>weight μ β (e q.1) q.2 *
    (fderiv ℝ T q ((1:ℝ),(0:Y))+E q.1 q.2*
      inner ℝ (velocity μ β (e q.1) (h q.1) q.2) q.2)
  have hEc:Continuous (fun q:ℝ×Y=>E q.1 q.2):=
    hT.continuous.sub (hT.continuous.comp (continuous_const.prodMk continuous_snd))
  have hec (i:Fin m):ContinuousOn (fun s=>e s i) J:=
    fun s hs=>(he s hs i).continuousAt.continuousWithinAt
  have hD:ContinuousOn D (J×ˢuniv):=
    (wt_cont μ hβ hec).mul
      (((hT.continuous_fderiv (by norm_num)).clm_apply continuous_const).continuousOn.add
        (hEc.continuousOn.mul ((w_cont μ hβ hec hh).inner continuous_snd.continuousOn)))
  have hF0:Integrable (F t) Γ:=by simp [F,E]
  have hFs (s:ℝ):Continuous (F s):=
    ((Real.continuous_exp.comp (ell_contDiff μ hβ).continuous).comp
      (normalizedRead β (e s)).continuous).mul
      (hEc.comp (continuous_const.prodMk continuous_id))
  have hD0:Continuous (fun y=>D (t,y)):=fixed_law_slice ht hD
  have hDom:IsCompact (J×ˢC):=hJ.prod hC
  obtain ⟨K,hK⟩:=hDom.exists_bound_of_continuousOn (hD.mono (prod_mono (subset_refl _) (subset_univ _)))
  have hDzero (s:ℝ) (y:Y) (hy:y∉C):D (s,y)=0:=by
    simp only [D,E,hZD s y hy,_root_.zero_apply,hZ s y hy,hZ t y hy,
      sub_self,zero_mul,add_zero,mul_zero]
  have hDom' : ∀ᵐ y ∂Γ, ∀s∈J,‖D (s,y)‖≤max K 0:=ae_of_all _ fun y s hs=>by
    by_cases hy:y∈C
    · exact (hK (s,y) ⟨hs,hy⟩).trans (le_max_left _ _)
    · rw [hDzero s y hy,norm_zero]
      exact le_max_right _ _
  have hFderiv : ∀ᵐ y ∂Γ, ∀s∈J,HasDerivAt (fun r=>F r y) (D (s,y)) s:=ae_of_all _ fun y s hs=>by
    have ht' := ((hT.differentiable one_ne_zero (s,y)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s y))).sub_const (T (t,y))
    have hf := (weight_time μ hβ e (h s) (he s hs) y).mul ht'
    apply hf.congr_deriv
    dsimp only [F,D,E,Function.comp_apply]
    ring
  obtain ⟨_,hFx⟩:= hasDerivAt_integral_of_dominated_loc_of_deriv_le htJ
    (Eventually.of_forall fun s=>(hFs s).aestronglyMeasurable) hF0 hD0.aestronglyMeasurable
    hDom' (integrable_const _) hFderiv
  have hFeq:(fun s=>∫y,E s y ∂ρ s)=ᶠ[𝓝 t] fun s=>∫y,F s y ∂Γ:=by
    filter_upwards [htJ] with s hs
    exact expect_density μ hb hβ (e s) (hm s hs) (E s)
  have hDread:(fun y=>D (t,y))=fun y=>weight μ β (e t) y*fderiv ℝ T (t,y) (1,0):=by
    funext y
    simp [D,E]
  rw [hDread,←expect_density μ hb hβ (e t) (hm t ht)] at hFx
  have hSlice:ContDiff ℝ 1 (fun y=>T (t,y)):=hT.comp (contDiff_const.prodMk contDiff_id)
  have hg:=VisitMeanForceCompactSource.actual μ hb hβ e h J htJ hJ he hh hm
    (fun y=>T (t,y)) hSlice (slice_support T hS t)
  apply ((hFx.congr_of_eventuallyEq hFeq).add hg).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro s
  let : IsProbabilityMeasure (ρ s):=VisitImpulseLocalRawMoments.probability μ β (e s)
  have hInt (u:ℝ):Integrable (fun y=>T (u,y)) (ρ s):=
    compact_integrable (ρ s) hC (hT.continuous.comp (continuous_const.prodMk continuous_id)) (hZ u)
  change _ = ((∫y,E s y ∂ρ s)+(∫y,T (t,y) ∂ρ s))
  rw [show E s = fun y=>T (s,y)-T (t,y) from rfl,integral_sub (hInt s) (hInt t),sub_add_cancel]

end
end ColdStartV13.VisitMeanForceMovingCompact
#print axioms ColdStartV13.VisitMeanForceMovingCompact.slice_support
#print axioms ColdStartV13.VisitMeanForceMovingCompact.actual
