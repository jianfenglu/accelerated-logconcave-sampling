import ColdStartV13.StandardAxiomAudit
import ColdStartV13.HeatFlowPositiveJacobian
import ColdStartV13.HeatWeakMovingTest
import ColdStartV13.GainBackward

/-! Transport of the actual Gaussian heat law by its probability-flow
characteristics. Positive-time flow smoothness comes from the actual
Gaussian Hessian, and time zero is reached by weak convergence under the
same independent Gaussian coupling. -/
namespace ColdStartV13.HeatProbabilityTransport
open Set Filter Topology MeasureTheory ProbabilityTheory
open ColdStartV13.HeatProbabilityFlow ColdStartV13.HeatFlowVelocity
open ColdStartV13.HeatFlowPositiveJacobian ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.HeatWeakMovingTest ColdStartV13.GibbsCurvature
open ColdStartV13.GainFlowJoint ColdStartV13.GainBackward ColdStartV13.GainSmoothMeasureExt
open ColdStartV13.GaussianObservation
open scoped NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : NormedAddCommGroup ((ℝ×E) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((ℝ×E) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- Genuine backward test identity on every positive-time interval
where the flow and inverse are jointly C¹. -/
theorem heatLaw_characteristics_test {U : E → ℝ}
    (hZ : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (S : Set ℝ) (hS : IsOpen S) (hSc : IsPreconnected S) (hpos : S ⊆ Ioi 0)
    (e : ℝ → E ≃ E)
    (hE : ContDiffOn ℝ 1 (fun p : ℝ×E => e p.1 p.2) (S ×ˢ Set.univ))
    (hI : ContDiffOn ℝ 1 (fun p : ℝ×E => (e p.1).symm p.2) (S ×ˢ Set.univ))
    (hpath : ∀ s ∈ S, ∀ x, HasDerivAt (fun t => e t x)
      (heatVelocity U s (e s x)) s)
    (a b : ℝ) (ha : a ∈ S) (hb : b ∈ S)
    (φ : E → ℝ) (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) :
    let ν := fun s => heatLaw (gibbs U) s
    (∫ x, φ (e b ((e a).symm x)) ∂ν a) = ∫ x, φ x ∂ν b := by
  intro ν
  let I := fun s => ∫ x, φ (e b ((e s).symm x)) ∂ν s
  have hIt (t : ℝ) (ht : t ∈ S) : HasDerivAt I 0 t := by
    obtain ⟨T,hT,hTs,hTe⟩ := compact_backward_test_local S hS e b t hb ht hE hI φ hφ hφs
    obtain ⟨B,hB⟩ := hT.continuous.norm.bddAbove_range_of_hasCompactSupport hTs.norm
    have hTD : Continuous (fderiv ℝ T) := (contDiff_one_iff_fderiv.mp hT).2
    have hSD : HasCompactSupport (fderiv ℝ T) := HasCompactSupport.fderiv ℝ hTs
    have hCD : Continuous (fun p => ‖fderiv ℝ T p‖) := hTD.norm
    have hCSD : HasCompactSupport (fun p => ‖fderiv ℝ T p‖) := hSD.norm
    obtain ⟨C,hC⟩ := hCD.bddAbove_range_of_hasCompactSupport hCSD
    have hBB (p : ℝ×E) : ‖T p‖ ≤ B := hB (mem_range_self p)
    have hCC (p : ℝ×E) : ‖fderiv ℝ T p‖ ≤ C := hC (mem_range_self p)
    have hcs : HasCompactSupport (fun z => T (t,z)) := by
      refine HasCompactSupport.intro (hTs.image continuous_snd) fun z hz => ?_
      apply image_eq_zero_of_notMem_tsupport
      intro hz'
      exact hz ⟨(t,z),hz',rfl⟩
    have h := heatLaw_weak_moving_test hZ T hT hBB hCC (hpos ht) hcs
    let v := heatVelocity U t
    have hz (z : E) :
        fderiv ℝ T (t,z) ((1:ℝ),0) + fderiv ℝ (fun y => T (t,y)) z (v z) = 0 := by
      let y := (e t).symm z
      have hy : e t y = z := (e t).apply_symm_apply z
      have hTy : HasDerivAt (fun s => T (s,e s y))
          (fderiv ℝ T (t,z) ((1:ℝ),v z)) t := by
        have hp : HasDerivAt (fun s => (s,e s y)) ((1:ℝ),v z) t :=
          (hasDerivAt_id t).prodMk (by simpa only [hy] using hpath t ht y)
        let p := fun s : ℝ => (s,e s y)
        have hh : HasFDerivAt T (fderiv ℝ T (t,z)) (p t) := by
          change HasFDerivAt T (fderiv ℝ T (t,z)) (t,e t y)
          rw [hy]
          exact (hT.differentiable (by norm_num) _).hasFDerivAt
        exact hh.comp_hasDerivAt t hp
      have hT0 : HasDerivAt (fun s => T (s,e s y)) 0 t := by
        apply (hasDerivAt_const t (φ (e b y))).congr_of_eventuallyEq
        filter_upwards [hTe] with s hs
        rw [hs (e s y),(e s).symm_apply_apply]
      have hEq := hTy.unique hT0
      have hsp : HasFDerivAt (fun y => T (t,y))
          ((fderiv ℝ T (t,z)).comp (ContinuousLinearMap.inr ℝ ℝ E)) z :=
        (hT.differentiable (by norm_num) _).hasFDerivAt.comp z (hasFDerivAt_prodMk_right t z)
      rw [hsp.fderiv]
      change fderiv ℝ T (t,z) ((1:ℝ),0) + fderiv ℝ T (t,z) ((0:ℝ),v z) = 0
      rw [← map_add, show ((1:ℝ),(0:E)) + ((0:ℝ),v z) = (1,v z) by
        ext <;> simp]
      exact hEq
    have hi :
        (∫ z, fderiv ℝ T (t,z) ((1:ℝ),0) ∂ν t) +
         (∫ z, fderiv ℝ (fun y => T (t,y)) z (v z) ∂ν t) = 0 := by
      have hn (z : E) :
          fderiv ℝ (fun y => T (t,y)) z (v z) = -fderiv ℝ T (t,z) ((1:ℝ),0) := by
        linarith [hz z]
      simp only [hn,integral_neg,add_neg_cancel]
    have h₀ : HasDerivAt (fun s => ∫ z, T (s,z) ∂ν s) 0 t := h.congr_deriv hi
    apply h₀.congr_of_eventuallyEq
    filter_upwards [hTe] with s hs
    unfold I
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => (hs z).symm)
  have he := hS.is_const_of_deriv_eq_zero hSc
    (fun t ht => (hIt t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hIt t ht).deriv) ha hb
  simpa only [I,Equiv.apply_symm_apply] using he



/-- Pushforward between positive interior times for any coherent
initial-time family solving the actual ODE. Joint regularity is only
needed after a positive restart time, not at the original endpoint. -/
theorem actual_heat_flow_maps_between {U : E → ℝ} (hU : ContDiff ℝ 1 U)
    (hconv : ConvexOn ℝ (univ : Set E) U) {L : ℝ≥0}
    (hLip : LipschitzWith L (fderiv ℝ U))
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {b : ℝ} (T : ℝ → E ≃ E)
    (hT : ∀ x t, t ∈ Icc 0 b →
      HasDerivWithinAt (fun s => T s x) (heatVelocity U t (T t x)) (Icc 0 b) t)
    {s t : ℝ} (hs : s ∈ Ioo 0 b) (ht : t ∈ Ioo 0 b) :
    Measure.map (T t ∘ (T s).symm) (heatLaw (gibbs U) s) = heatLaw (gibbs U) t := by
  classical
  let a := min s t/2
  have ha : 0 < a := by dsimp [a]; exact div_pos (lt_min hs.1 ht.1) (by norm_num)
  have has : a < s := (div_lt_self (lt_min hs.1 ht.1) (by norm_num : (1:ℝ) < 2)).trans_le (min_le_left ..)
  have hat : a < t := (div_lt_self (lt_min hs.1 ht.1) (by norm_num : (1:ℝ) < 2)).trans_le (min_le_right ..)
  have hab := has.trans hs.2
  let S := Ioo a b
  have hS : IsOpen S := isOpen_Ioo
  have sub : Icc a b ⊆ Icc 0 b := Icc_subset_Icc_left ha.le
  let F := heatVelocity U
  let K : ℝ≥0 := L/2
  let e := fun u : ℝ => (T a).symm.trans (T u)
  let α := fun x u => e u x
  have hα₀ (x : E) : α x a = x := (T a).apply_symm_apply x
  have hα (x : E) (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt (α x) (F u (α x u)) (Icc a b) u :=
    (hT ((T a).symm x) u (sub hu)).mono sub
  have hL (u : ℝ) (_ : u ∈ Icc a b) : LipschitzWith K (F u) :=
    heatVelocity_spatial_lipschitz hU hconv hLip hi u
  have hFC : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ (univ : Set E)) :=
    (heatVelocity_joint_continuousOn hU hconv hLip hi).mono
      (fun _ h => ⟨ha.le.trans h.1.1,h.2⟩)
  let D := jacobian U
  have hD (u : ℝ) (hu : u ∈ Icc a b) (x : E) : HasFDerivAt (F u) (D (u,x)) x :=
    heatVelocity_hasFDerivAt hi (ha.trans_le hu.1) x
  have hDC (u : ℝ) (hu : u ∈ Icc a b) (x : E) : ContinuousAt D (u,x) :=
    heatVelocity_jacobian_continuousAt hi (u,x) (ha.trans_le hu.1)
  obtain ⟨J,hJ₀,hJ,_,hJD,hE⟩ := flow_joint_contDiffOn hab F K hL hFC D hD hDC α hα₀ hα
  have hpath (u : ℝ) (hu : u ∈ S) (x : E) :
      HasDerivAt (fun v => e v x) (F u (e u x)) u :=
    (hα x u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
  have hJinj (u : ℝ) (hu : u ∈ S) (x : E) :
      ∃ J' : E →L[ℝ] E, HasFDerivAt (e u) J' x ∧ Function.Injective J' := by
    let A := fun v => D (v,α x v)
    have hK (v : ℝ) (hv : v ∈ Icc a b) : ‖A v‖ ≤ K := by
      rw [show A v = fderiv ℝ (F v) (α x v) from (hD v hv _).fderiv.symm]
      exact norm_fderiv_le_of_lipschitz ℝ (hL v hv)
    exact ⟨J x u,hJD u (Ioo_subset_Icc_self hu) x,
      linear_variation_injective A (J x) hK (hJ₀ x) (hJ x) u (Ioo_subset_Icc_self hu)⟩
  have hI := inverse_family_contDiffOn S hS e hE hJinj
  have hsS : s ∈ S := ⟨has,hs.2⟩
  have htS : t ∈ S := ⟨hat,ht.2⟩
  have hM : Measurable (e t ∘ (e s).symm) := by
    have hfwd := hE.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (show MapsTo (fun z : E => (t,z)) univ (S ×ˢ univ) from fun _ _ => ⟨htS,trivial⟩)
    have hrev := hI.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (show MapsTo (fun z : E => (s,z)) univ (S ×ˢ univ) from fun _ _ => ⟨hsS,trivial⟩)
    exact (continuousOn_univ.mp hfwd.continuousOn).measurable.comp
      (continuousOn_univ.mp hrev.continuousOn).measurable
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hi
  let : IsProbabilityMeasure (heatLaw (gibbs U) s) := isProbabilityMeasure_heatLaw _ _
  let : IsProbabilityMeasure (heatLaw (gibbs U) t) := isProbabilityMeasure_heatLaw _ _
  let : IsProbabilityMeasure (Measure.map (e t ∘ (e s).symm) (heatLaw (gibbs U) s)) :=
    (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance
  have heq : e t ∘ (e s).symm = T t ∘ (T s).symm := by
    funext x
    simp [e]
  rw [← heq]
  apply probability_ext_smooth_compact
  intro φ hφ hφs
  rw [integral_map hM.aemeasurable hφ.continuous.stronglyMeasurable.aestronglyMeasurable]
  exact heatLaw_characteristics_test hi S hS isPreconnected_Ioo
    (fun _ h => ha.trans h.1) e hE hI hpath s t hsS htS φ hφ hφs


/-- The coherent heat-flow bijections carry the initial Gibbs law to
its exact Gaussian convolution. The endpoint is obtained under one
fixed coupling, not from a continuity assumption on inverse Jacobians. -/
theorem actual_heat_probability_transport {U : E → ℝ} (hU : ContDiff ℝ 1 U)
    (hconv : ConvexOn ℝ (univ : Set E) U) {L : ℝ≥0}
    (hLip : LipschitzWith L (fderiv ℝ U))
    (hi : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    {b : ℝ} (hb : 0 < b) :
    ∃ T : ℝ → E ≃ E, T 0 = Equiv.refl E ∧
      (∀ t ∈ Icc 0 b, LipschitzWith 1 (T t).symm) ∧
      (∀ t ∈ Icc 0 b, LipschitzWith ⟨Real.exp ((L:ℝ)/2*t), (Real.exp_pos _).le⟩ (T t)) ∧
      (∀ x t, t ∈ Icc 0 b →
        HasDerivWithinAt (fun s => T s x) (heatVelocity U t (T t x)) (Icc 0 b) t) ∧
      (∀ t ∈ Icc 0 b, Measure.map (T t) (gibbs U) = heatLaw (gibbs U) t) := by
  let B := b+1
  have hB : 0 < B := by dsimp [B]; linarith
  obtain ⟨T,h0,hI,hL,hP⟩ := actual_heat_probability_flow hU hconv hLip hi hB
  have sub : Icc (0:ℝ) b ⊆ Icc 0 B := Icc_subset_Icc_right (by dsimp [B]; linarith)
  refine ⟨T,h0,fun t ht => hI t (sub ht),fun t ht => hL t (sub ht),
    fun x t ht => (hP x t (sub ht)).mono sub,fun t ht => ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | htp
  · rw [h0,heatLaw_zero]
    exact Measure.map_id
  have htB : t < B := ht.2.trans_lt (by dsimp [B]; linarith)
  let p := gibbs U
  let : IsProbabilityMeasure p := gibbs_probability hi
  let : IsProbabilityMeasure (heatLaw p t) := isProbabilityMeasure_heatLaw p t
  have hTf := (hL t (sub ht)).continuous
  let : IsProbabilityMeasure (Measure.map (T t) p) :=
    (Measure.isProbabilityMeasure_map_iff hTf.measurable.aemeasurable).mpr inferInstance
  change Measure.map (T t) p = heatLaw p t
  apply probability_ext_smooth_compact
  intro φ hφ hφs
  rw [integral_map hTf.measurable.aemeasurable hφ.continuous.aestronglyMeasurable]
  obtain ⟨M,hM⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hφs.norm
  let S := Ioo (0:ℝ) t
  let l := 𝓝[S] (0:ℝ)
  have : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp (by
    change (0:ℝ) ∈ closure (Ioo 0 t)
    rw [closure_Ioo htp.ne]
    exact left_mem_Icc.mpr htp.le)
  let ν := p.prod (stdGaussian E)
  let Z := fun s (z : E×E) => z.1+Real.sqrt s • z.2
  let X := fun s (z : E×E) => (T s).symm (Z s z)
  let g := fun s (z : E×E) => φ (T t (X s z))
  have hsB (s : ℝ) (hs : s ∈ S) : s ∈ Icc 0 B := ⟨hs.1.le,(hs.2.trans htB).le⟩
  have hZ (s : ℝ) : Continuous (Z s) := by dsimp [Z]; fun_prop
  have hLIM (z : E×E) : Tendsto (fun s => X s z) l (𝓝 z.1) := by
    have hZl : Tendsto (fun s => Z s z) l (𝓝 z.1) := by
      have hc : Continuous (fun s : ℝ => Z s z) := by dsimp [Z]; fun_prop
      have hh := (hc.continuousAt (x:=0)).continuousWithinAt (s:=S)
      change Tendsto (fun s => Z s z) l (𝓝 (Z 0 z)) at hh
      simpa only [Z,Real.sqrt_zero,zero_smul,add_zero] using hh
    have hTl : Tendsto (fun s => T s z.1) l (𝓝 z.1) := by
      have h := (hP z.1 0 (left_mem_Icc.mpr hB.le)).continuousWithinAt.mono
        (show S ⊆ Icc 0 B from fun s hs => hsB s hs)
      change Tendsto (fun s => T s z.1) l (𝓝 (T 0 z.1)) at h
      simpa only [h0,Equiv.refl_apply] using h
    have hd : Tendsto (fun s => dist (Z s z) (T s z.1)) l (𝓝 0) := by
      simpa only [dist_self] using hZl.dist hTl
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd ?_ ?_
    · exact Filter.Eventually.of_forall fun _ => dist_nonneg
    · refine Filter.mem_of_superset self_mem_nhdsWithin fun s hs => ?_
      change dist (X s z) z.1 ≤ dist (Z s z) (T s z.1)
      have h := (hI s (hsB s hs)).dist_le_mul (Z s z) (T s z.1)
      simpa only [X,Equiv.symm_apply_apply,NNReal.coe_one,one_mul] using h
  have gd : Tendsto (fun s => ∫ z, g s z ∂ν) l (𝓝 (∫ z, φ (T t z.1) ∂ν)) := by
    have hmeas : ∀ᶠ s in l, AEStronglyMeasurable (g s) ν := by
      refine Filter.mem_of_superset self_mem_nhdsWithin fun s hs => ?_
      exact (hφ.continuous.comp (hTf.comp ((hI s (hsB s hs)).continuous.comp (hZ s)))).aestronglyMeasurable
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) hmeas ?_
      (integrable_const M) ?_
    · exact Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => hM (mem_range_self _)
    · exact Filter.Eventually.of_forall fun z =>
        (hφ.continuous.comp hTf).continuousAt.tendsto.comp (hLIM z)
  have hc :
      (fun s => ∫ z, g s z ∂ν) =ᶠ[l] fun _ => ∫ x, φ x ∂heatLaw p t := by
    refine Filter.mem_of_superset self_mem_nhdsWithin fun s hs => ?_
    have hmap := actual_heat_flow_maps_between hU hconv hLip hi T hP
      (show s ∈ Ioo 0 B from ⟨hs.1,hs.2.trans htB⟩) (show t ∈ Ioo 0 B from ⟨htp,htB⟩)
    have hmap₁ := (integral_map (hZ s).measurable.aemeasurable
      (hφ.continuous.comp (hTf.comp (hI s (hsB s hs)).continuous)).aestronglyMeasurable :
      (∫ x, φ (T t ((T s).symm x)) ∂ν.map (Z s)) = ∫ z, g s z ∂ν)
    have hms : Measurable (T t ∘ (T s).symm) :=
      hTf.measurable.comp (hI s (hsB s hs)).continuous.measurable
    change (∫ z, g s z ∂ν) = ∫ x, φ x ∂heatLaw p t
    rw [← hmap₁]
    change (∫ x, φ (T t ((T s).symm x)) ∂heatLaw p s) = _
    rw [← hmap,integral_map hms.aemeasurable hφ.continuous.aestronglyMeasurable]
    rfl
  have hx := tendsto_nhds_unique gd (tendsto_const_nhds.congr' hc.symm)
  rw [show (∫ z : E×E, φ (T t z.1) ∂ν) = ∫ x, φ (T t x) ∂p by
    change (∫ z : E×E, (fun x => φ (T t x)) z.1 ∂p.prod (stdGaussian E)) = _
    rw [integral_fun_fst (fun x => φ (T t x)),probReal_univ,one_smul]] at hx
  exact hx

end
end ColdStartV13.HeatProbabilityTransport

#assert_standard_axioms ColdStartV13.HeatProbabilityTransport.actual_heat_probability_transport
#print axioms ColdStartV13.HeatProbabilityTransport.actual_heat_probability_transport
