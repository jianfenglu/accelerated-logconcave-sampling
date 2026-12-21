import ColdStartV13.GainFlowDerivative

/-! Joint regularity of the variational field on a compact time interval. -/

open Set Metric Filter
open scoped NNReal Topology Uniformity

namespace ColdStartV13.GainFlowJoint

open ColdStartV13.GainFlowDerivative

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

private local instance : NormedAddCommGroup (W →L[ℝ] W) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (W →L[ℝ] W) := ContinuousLinearMap.toNormedSpace

omit [CompleteSpace W] in
private theorem linearized_unique_right {a b : ℝ} {A : ℝ → W→L[ℝ]W} {K : ℝ≥0}
    (hK : ∀ t ∈ Icc a b, ‖A t‖ ≤ K)
    {J L : ℝ → W→L[ℝ]W}
    (hJ : ∀ t ∈ Icc a b, HasDerivWithinAt J ((A t).comp (J t)) (Icc a b) t)
    (hL : ∀ t ∈ Icc a b, HasDerivWithinAt L ((A t).comp (L t)) (Icc a b) t)
    (h₀ : J a = L a) : Set.EqOn J L (Icc a b) := by
  refine ODE_solution_unique_of_mem_Icc_right (s:=fun _ => Set.univ)
    (v:=fun t Y => (A t).comp Y) (K:=K) (fun t ht => ?_)
    (fun t ht => (hJ t ht).continuousWithinAt)
    (fun t ht => (hJ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun _ _ => Set.mem_univ _)
    (fun t ht => (hL t ht).continuousWithinAt)
    (fun t ht => (hL t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun _ _ => Set.mem_univ _) h₀
  apply LipschitzWith.lipschitzOnWith
  apply LipschitzWith.of_dist_le_mul
  intro U V
  simp only [dist_eq_norm,← ContinuousLinearMap.comp_sub]
  exact ((A t).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right
    (hK t (Ico_subset_Icc_self ht)) (norm_nonneg _))

/-- A single variational trajectory supplies the true spatial derivative
at every endpoint of a compact time interval. -/
theorem family_hasFDerivAt {a b : ℝ}
    (f : ℝ → W → W) (K : ℝ≥0)
    (hL : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (D : ℝ×W → W →L[ℝ] W)
    (hD : ∀ t ∈ Icc a b, ∀ z, HasFDerivAt (f t) (D (t,z)) z)
    (hDc : ∀ t ∈ Icc a b, ∀ z, ContinuousAt D (t,z))
    (α : W → ℝ → W) (hα₀ : ∀ x, α x a = x)
    (hα : ∀ x t, t ∈ Icc a b → HasDerivWithinAt (α x) (f t (α x t)) (Icc a b) t)
    (J : W → ℝ → W→L[ℝ]W) (hJ₀ : ∀ x, J x a = ContinuousLinearMap.id ℝ W)
    (hJ : ∀ x t, t ∈ Icc a b →
      HasDerivWithinAt (J x) ((D (t,α x t)).comp (J x t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, ∀ x, HasFDerivAt (fun x => α x t) (J x t) x := by
  intro t ht x
  by_cases he : t=a
  · subst t
    rw [hJ₀]
    exact (hasFDerivAt_id x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hα₀)
  · have hat : a < t := lt_of_le_of_ne ht.1 (Ne.symm he)
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    obtain ⟨V,hV₀,hV,hVt⟩ := endpoint_hasFDerivAt hat f K (fun s hs => hL s (hsub hs)) D
      (fun s hs => hD s (hsub hs)) (fun s hs => hDc s (hsub hs)) α hα₀
      (fun z s hs => (hα z s (hsub hs)).mono hsub) x
    have hK (s : ℝ) (hs : s ∈ Icc a t) : ‖D (s,α x s)‖ ≤ K := by
      rw [← (hD s (hsub hs) (α x s)).fderiv]
      exact norm_fderiv_le_of_lipschitz ℝ (hL s (hsub hs))
    have hEq := linearized_unique_right hK hV
      (fun s hs => (hJ x s (hsub hs)).mono hsub) (hV₀.trans (hJ₀ x).symm)
      (right_mem_Icc.mpr hat.le)
    rwa [hEq] at hVt

private theorem gronwall_zero_mul' {K m T : ℝ} :
    gronwallBound 0 K m T = m * gronwallBound 0 K 1 T := by
  by_cases h : K = 0
  · simp [h,gronwallBound_K0]
  · simp only [gronwallBound_of_K_ne_0 h]
    simp only [zero_mul,zero_add,div_eq_mul_inv]
    ring

omit [CompleteSpace W] in
/-- Uniform control of coefficient change when the reference trajectory is
perturbed. The derivative need not be uniformly continuous on the entire
infinite spatial domain. -/
theorem uniform_spatial_change {a b : ℝ} (D : ℝ×W → W →L[ℝ] W)
    (hDc : ∀ t ∈ Icc a b, ∀ z, ContinuousAt D (t,z))
    (α : ℝ → W) (hα : ContinuousOn α (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ t ∈ Icc a b, ∀ z, ‖z-α t‖ < δ → ‖D (t,z)-D (t,α t)‖ ≤ ε := by
  let C := (fun t : ℝ => (t,α t)) '' Icc a b
  have hC : IsCompact C := isCompact_Icc.image_of_continuousOn (continuous_id.continuousOn.prodMk hα)
  have hDc' (p : ℝ×W) (hp : p ∈ C) : ContinuousAt D p := by
    obtain ⟨t,ht,rfl⟩ := hp
    exact hDc t ht (α t)
  have hu := hC.uniformContinuousAt_of_continuousAt D hDc'
    (dist_mem_uniformity hε : {(u,v) : (W→L[ℝ] W)×(W→L[ℝ] W) | dist u v < ε} ∈ 𝓤 _)
  obtain ⟨δ,hδ,hmod⟩ := mem_uniformity_dist.mp hu
  refine ⟨δ,hδ,fun t ht z hz => ?_⟩
  have hdist : dist (t,α t) (t,z) < δ := by
    rw [Prod.dist_eq,dist_self,dist_comm (α t) z,max_eq_right dist_nonneg,dist_eq_norm]
    exact hz
  have h := hmod hdist (mem_image_of_mem _ ht)
  change dist (D (t,α t)) (D (t,z)) < ε at h
  rw [dist_comm,dist_eq_norm] at h
  exact h.le

omit [CompleteSpace W] in
private theorem trajectories_gronwall' {a b : ℝ} {f : ℝ → W → W} {K : ℝ≥0}
    (hL : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    {α β : ℝ → W}
    (hα : ∀ t ∈ Icc a b, HasDerivWithinAt α (f t (α t)) (Icc a b) t)
    (hβ : ∀ t ∈ Icc a b, HasDerivWithinAt β (f t (β t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, dist (α t) (β t) ≤ dist (α a) (β a) * Real.exp (K*(t-a)) :=
  dist_le_of_trajectories_ODE_of_mem (s:=fun _ => Set.univ)
    (fun t ht => (hL t (Ico_subset_Icc_self ht)).lipschitzOnWith)
    (fun t ht => (hα t ht).continuousWithinAt)
    (fun t ht => (hα t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun _ _ => Set.mem_univ _)
    (fun t ht => (hβ t ht).continuousWithinAt)
    (fun t ht => (hβ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun _ _ => Set.mem_univ _) le_rfl


omit [CompleteSpace W] in
/-- Joint continuity in time and the initial value of the actual
variational solution. Grönwall controls the equation for the difference
of two variations. -/
theorem variation_joint_continuousOn {a b : ℝ} (hab : a < b)
    (f : ℝ → W → W) (K : ℝ≥0)
    (hL : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (D : ℝ×W → W →L[ℝ] W)
    (hD : ∀ t ∈ Icc a b, ∀ z, HasFDerivAt (f t) (D (t,z)) z)
    (hDc : ∀ t ∈ Icc a b, ∀ z, ContinuousAt D (t,z))
    (α : W → ℝ → W) (hα₀ : ∀ x, α x a = x)
    (hα : ∀ x t, t ∈ Icc a b → HasDerivWithinAt (α x) (f t (α x t)) (Icc a b) t)
    (J : W → ℝ → W→L[ℝ]W) (hJ₀ : ∀ x, J x a = ContinuousLinearMap.id ℝ W)
    (hJ : ∀ x t, t ∈ Icc a b →
      HasDerivWithinAt (J x) ((D (t,α x t)).comp (J x t)) (Icc a b) t) :
    ContinuousOn (fun p : ℝ×W => J p.2 p.1) (Icc a b ×ˢ Set.univ) := by
  let T := b-a
  let M := Real.exp (K*T)
  let C := gronwallBound 0 K 1 T
  have hM : 0 < M := Real.exp_pos _
  have hC : 0 ≤ C := by
    have h := gronwallBound_mono (by norm_num : 0 ≤ (0:ℝ)) (by norm_num : 0 ≤ (1:ℝ))
      K.coe_nonneg (sub_nonneg.mpr hab.le)
    simpa only [gronwallBound_x0] using h
  have hαc (x : W) : ContinuousOn (α x) (Icc a b) :=
    fun t ht => (hα x t ht).continuousWithinAt
  have hJc (x : W) : ContinuousOn (J x) (Icc a b) :=
    fun t ht => (hJ x t ht).continuousWithinAt
  have hAn (t : ℝ) (ht : t ∈ Icc a b) (y : W) : ‖D (t,α y t)‖ ≤ K := by
    rw [← (hD t ht (α y t)).fderiv]
    exact norm_fderiv_le_of_lipschitz ℝ (hL t ht)
  have hExp (s : ℝ) (hs : s ∈ Icc a b) : Real.exp ((K:ℝ)*(s-a)) ≤ M :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 a) K.coe_nonneg)
  have hJb (y : W) (s : ℝ) (hs : s ∈ Icc a b) : ‖J y s‖ ≤ M := by
    have h₀ : ‖J y a‖ ≤ 1 := by rw [hJ₀]; exact ContinuousLinearMap.norm_id_le
    have hP := norm_le_gronwallBound_of_norm_deriv_right_le (hJc y)
      (fun t ht => (hJ y t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      h₀ (K:=(K:ℝ)) (ε:=0) (fun t ht => by
        rw [add_zero]
        exact ((D (t,α y t)).opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_right (hAn t (Ico_subset_Icc_self ht) y) (norm_nonneg _))) s hs
    rw [gronwallBound_ε0,one_mul] at hP
    exact hP.trans (hExp s hs)
  rintro ⟨t,x⟩ ht
  have ht' : t ∈ Icc a b := ht.1
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  let η := ε/(2*M*(C+1))
  have hη : 0 < η := div_pos hε (mul_pos (by positivity) (by linarith))
  obtain ⟨δ,hδ,hδD⟩ := uniform_spatial_change D hDc (α x) (hαc x) hη
  obtain ⟨d,hd,hdJ⟩ := Metric.continuousWithinAt_iff.mp (hJc x t ht') (ε/2) (by positivity)
  refine ⟨min d (δ/M),lt_min hd (div_pos hδ hM),?_⟩
  rintro ⟨s,y⟩ hs hnear
  have hs' : s ∈ Icc a b := hs.1
  have htclose : dist s t < d := (le_max_left _ _).trans_lt
    ((show max (dist s t) (dist y x) < min d (δ/M) from hnear).trans_le (min_le_left _ _))
  have hxclose : dist y x < δ/M := (le_max_right _ _).trans_lt
    ((show max (dist s t) (dist y x) < min d (δ/M) from hnear).trans_le (min_le_right _ _))
  have hpath (u : ℝ) (hu : u ∈ Icc a b) : ‖α y u-α x u‖ < δ := by
    have hh := trajectories_gronwall' hL (hα y) (hα x) u hu
    rw [hα₀,hα₀,dist_eq_norm] at hh
    exact (hh.trans (mul_le_mul_of_nonneg_left (hExp u hu) dist_nonneg)).trans_lt
      ((lt_div_iff₀ hM).mp hxclose)
  let e := fun u => J y u-J x u
  let e' := fun u => (D (u,α y u)).comp (J y u)-(D (u,α x u)).comp (J x u)
  have he (u : ℝ) (hu : u ∈ Icc a b) : HasDerivWithinAt e (e' u) (Icc a b) u :=
    (hJ y u hu).sub (hJ x u hu)
  have hEb (u : ℝ) (hu : u ∈ Icc a b) : ‖e' u‖ ≤ (K:ℝ)*‖e u‖+η*M := by
    have htail := hδD u hu (α y u) (hpath u hu)
    have hform : e' u = (D (u,α y u)).comp (e u) +
        (D (u,α y u)-D (u,α x u)).comp (J x u) := by
      dsimp [e',e]
      rw [ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp]
      abel
    rw [hform]
    exact (norm_add_le _ _).trans (add_le_add
      (((D (u,α y u)).opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_right (hAn u hu y) (norm_nonneg _)))
      (((D (u,α y u)-D (u,α x u)).opNorm_comp_le _).trans
        (mul_le_mul htail (hJb x u hu) (norm_nonneg _) hη.le)))
  have hE₀ : ‖e a‖ ≤ 0 := by simp [e,hJ₀]
  have hGe := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun u hu => (he u hu).continuousWithinAt)
    (fun u hu => (he u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu))
    hE₀ (fun u hu => hEb u (Ico_subset_Icc_self hu)) s hs'
  have hGe' := hGe.trans (gronwallBound_mono (by norm_num) (by positivity) K.coe_nonneg
    (sub_le_sub_right hs'.2 a))
  rw [gronwall_zero_mul'] at hGe'
  have hv : ‖e s‖ ≤ ε/2 := by
    apply hGe'.trans
    change η*M*C ≤ ε/2
    have hm : η*M = (ε/2)/(C+1) := by dsimp [η]; field_simp
    rw [hm]
    calc
      _ = (ε/2)*(C/(C+1)) := by ring
      _ ≤ (ε/2)*1 := mul_le_mul_of_nonneg_left
        ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
      _ = _ := mul_one _
  change dist (J y s) (J x t) < ε
  have hv' : dist (J y s) (J x s) ≤ ε/2 := by rw [dist_eq_norm]; exact hv
  have hh := (dist_triangle (J y s) (J x s) (J x t)).trans_lt
    (add_lt_add_of_le_of_lt hv' (hdJ hs' htclose))
  linarith

section Partial

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [CompleteSpace W] in
/-- A continuous spatial derivative on a time-space neighborhood and the
time derivative at the point give the joint Fréchet derivative. -/
theorem joint_hasFDerivAt_of_time_space {S : Set ℝ} (hS : IsOpen S)
    (g : ℝ → W → V) (D : ℝ×W → W→L[ℝ]V)
    (hD : ∀ s ∈ S, ∀ z, HasFDerivAt (g s) (D (s,z)) z)
    {t : ℝ} (ht : t ∈ S) (x : W) (v : V)
    (htime : HasDerivAt (fun s => g s x) v t) (hC : ContinuousAt D (t,x)) :
    HasFDerivAt (fun p : ℝ×W => g p.1 p.2)
      ((ContinuousLinearMap.fst ℝ ℝ W).smulRight v +
        (D (t,x)).comp (ContinuousLinearMap.snd ℝ ℝ W)) (t,x) := by
  let A := D (t,x)
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hDC⟩ := Metric.continuousAt_iff.mp hC (ε/2) (by positivity)
  have hT := Asymptotics.isLittleO_iff.mp
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp htime.hasFDerivAt) (c:=ε/2) (by positivity)
  have hI : ∀ᶠ w : ℝ×W in 𝓝 0, t+w.1 ∈ S :=
    (show ContinuousAt (fun w : ℝ×W => t+w.1) 0 by fun_prop)
      (by simpa using hS.mem_nhds ht)
  have hTp := (continuous_fst.continuousAt (x:=(0:ℝ×W))).tendsto.eventually hT
  filter_upwards [hI,hTp,ball_mem_nhds (0:ℝ×W) hδ] with w hw htw hww
  have hww' : ‖w‖ < δ := by simpa only [mem_ball,dist_eq_norm,sub_zero] using hww
  have hfst : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
  have hsnd : ‖w.2‖ ≤ ‖w‖ := norm_snd_le w
  have hB (z : W) (hz : z ∈ ball x δ) : ‖D (t+w.1,z)-A‖ ≤ ε/2 := by
    have hh : dist (t+w.1,z) (t,x) < δ := by
      rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,add_sub_cancel_left]
      exact ⟨(show ‖w.1‖ < δ from hfst.trans_lt hww'),hz⟩
    have hh' := hDC hh
    rw [dist_eq_norm] at hh'
    exact hh'.le
  have hder (z : W) (_ : z ∈ ball x δ) :
      HasFDerivWithinAt (fun y => g (t+w.1) y-A y) (D (t+w.1,z)-A) (ball x δ) z :=
    ((hD (t+w.1) hw z).sub A.hasFDerivAt).hasFDerivWithinAt
  have hy : x+w.2 ∈ ball x δ := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact hsnd.trans_lt hww'
  have hX := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hB (convex_ball ..)
    (mem_ball_self hδ) hy
  simp only [map_add,add_sub_cancel_left] at hX
  have hX' : ‖g (t+w.1) (x+w.2)-g (t+w.1) x-A w.2‖ ≤ (ε/2)*‖w.2‖ := by
    convert hX using 1
    abel
  have hTw : ‖g (t+w.1) x-g t x-w.1 • v‖ ≤ (ε/2)*‖w.1‖ := by simpa using htw
  change ‖g (t+w.1) (x+w.2)-g t x-(w.1 • v+A w.2)‖ ≤ ε*‖w‖
  rw [show g (t+w.1) (x+w.2)-g t x-(w.1 • v+A w.2) =
    (g (t+w.1) (x+w.2)-g (t+w.1) x-A w.2)+(g (t+w.1) x-g t x-w.1 • v) by abel]
  have hF := mul_le_mul_of_nonneg_left hfst (show 0 ≤ ε/2 by positivity)
  have hQ := mul_le_mul_of_nonneg_left hsnd (show 0 ≤ ε/2 by positivity)
  exact ((norm_add_le _ _).trans (add_le_add (hX'.trans hQ) (hTw.trans hF))).trans_eq (by ring)

end Partial

/-- The genuine forward flow is jointly C¹ in time and in its initial
point on the open interior of the time interval. The displayed spatial
derivative is the single variational trajectory. -/
theorem flow_joint_contDiffOn {a b : ℝ} (hab : a < b)
    (f : ℝ → W → W) (K : ℝ≥0)
    (hL : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hfc : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Set.univ))
    (D : ℝ×W → W →L[ℝ] W)
    (hD : ∀ t ∈ Icc a b, ∀ z, HasFDerivAt (f t) (D (t,z)) z)
    (hDc : ∀ t ∈ Icc a b, ∀ z, ContinuousAt D (t,z))
    (α : W → ℝ → W) (hα₀ : ∀ x, α x a = x)
    (hα : ∀ x t, t ∈ Icc a b → HasDerivWithinAt (α x) (f t (α x t)) (Icc a b) t) :
    ∃ J : W → ℝ → W→L[ℝ]W,
      (∀ x, J x a = ContinuousLinearMap.id ℝ W) ∧
      (∀ x t, t ∈ Icc a b →
        HasDerivWithinAt (J x) ((D (t,α x t)).comp (J x t)) (Icc a b) t) ∧
      ContinuousOn (fun p : ℝ×W => J p.2 p.1) (Icc a b ×ˢ Set.univ) ∧
      (∀ t ∈ Icc a b, ∀ x, HasFDerivAt (fun z => α z t) (J x t) x) ∧
      ContDiffOn ℝ 1 (fun p : ℝ×W => α p.2 p.1) (Ioo a b ×ˢ Set.univ) := by
  choose J hJ₀ hJ _ using fun x => endpoint_hasFDerivAt hab f K hL D hD hDc α hα₀ hα x
  have hJan := family_hasFDerivAt f K hL D hD hDc α hα₀ hα J hJ₀ hJ
  have hJC := variation_joint_continuousOn hab f K hL D hD hDc α hα₀ hα J hJ₀ hJ
  refine ⟨J,hJ₀,hJ,hJC,hJan,?_⟩
  let S : Set (ℝ×W) := Ioo a b ×ˢ Set.univ
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hsub : S ⊆ Icc a b ×ˢ Set.univ := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  let A := fun p : ℝ×W => α p.2 p.1
  have hAC : ContinuousOn A (Icc a b ×ˢ Set.univ) := by
    rintro ⟨t,x⟩ hp
    have ht : t ∈ Icc a b := hp.1
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    let M := Real.exp (K*(b-a))
    have hM : 0 < M := Real.exp_pos _
    obtain ⟨δ,hδ,hcont⟩ := Metric.continuousWithinAt_iff.mp (hα x t ht).continuousWithinAt
      (ε/2) (by positivity)
    refine ⟨min δ (ε/(2*M)),lt_min hδ (by positivity),?_⟩
    rintro ⟨s,y⟩ hs hd
    have hs' : s ∈ Icc a b := hs.1
    have hsδ : dist s t < δ := (le_max_left _ _).trans_lt
      ((show max (dist s t) (dist y x) < min δ (ε/(2*M)) from hd).trans_le (min_le_left _ _))
    have hyδ : dist y x < ε/(2*M) := (le_max_right _ _).trans_lt
      ((show max (dist s t) (dist y x) < min δ (ε/(2*M)) from hd).trans_le (min_le_right _ _))
    have hh := trajectories_gronwall' hL (hα y) (hα x) s hs'
    rw [hα₀,hα₀] at hh
    have hm : Real.exp ((K:ℝ)*(s-a)) ≤ M :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hs'.2 a) K.coe_nonneg)
    have hb := (hh.trans (mul_le_mul_of_nonneg_left hm dist_nonneg)).trans_lt
      ((lt_div_iff₀ hM).mp (show dist y x < (ε/2)/M by convert hyδ using 1; ring))
    change dist (α y s) (α x t) < ε
    have h := (dist_triangle (α y s) (α x s) (α x t)).trans_lt
      (add_lt_add hb (hcont hs' hsδ))
    linarith
  let Cdt := fun p : ℝ×W => f p.1 (A p)
  let Cdx := fun p : ℝ×W => J p.2 p.1
  have hCdt : ContinuousOn Cdt S :=
    hfc.comp (continuousOn_fst.prodMk (hAC.mono hsub)) (fun p hp => ⟨(hsub hp).1,trivial⟩)
  let Ctotal := fun p : ℝ×W =>
    (ContinuousLinearMap.fst ℝ ℝ W).smulRight (Cdt p) +
      (Cdx p).comp (ContinuousLinearMap.snd ℝ ℝ W)
  let P := ContinuousLinearMap.smulRightL ℝ (ℝ×W) W (ContinuousLinearMap.fst ℝ ℝ W)
  have htotC : ContinuousOn Ctotal S := (P.continuous.comp_continuousOn hCdt).add
    ((hJC.mono hsub).clm_comp continuousOn_const)
  have htotD (p : ℝ×W) (hp : p ∈ S) : HasFDerivAt A (Ctotal p) p := by
    have hp' : p.1 ∈ Ioo a b := hp.1
    have ht : HasDerivAt (α p.2) (f p.1 (α p.2 p.1)) p.1 :=
      (hα p.2 p.1 (Ioo_subset_Icc_self hp')).hasDerivAt (Icc_mem_nhds hp'.1 hp'.2)
    have hj : ContinuousAt Cdx p := (hJC p (hsub hp)).continuousAt
      (Filter.mem_of_superset (hS.mem_nhds hp) hsub)
    exact joint_hasFDerivAt_of_time_space isOpen_Ioo (fun t z => α z t) Cdx
      (fun s hs z => hJan s (Ioo_subset_Icc_self hs) z) hp' p.2 (Cdt p) ht hj
  intro p hp
  exact (contDiffAt_one_iff.mpr ⟨Ctotal,S,hS.mem_nhds hp,htotC,htotD⟩).contDiffWithinAt

/-- Every time slice of a compact-interval flow is a bi-Lipschitz
bijection with one common bound. Solutions outside the chosen interval
are irrelevant. -/
theorem family_bilipschitz_slices {a b : ℝ}
    (f : ℝ → W → W) (K B : ℝ≥0)
    (hL : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hC : ∀ z, ContinuousOn (fun t => f t z) (Icc a b))
    (hB : ∀ t ∈ Icc a b, ‖f t 0‖ ≤ B)
    (α : W → ℝ → W) (hα₀ : ∀ x, α x a = x)
    (hα : ∀ x t, t ∈ Icc a b → HasDerivWithinAt (α x) (f t (α x t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, ∃ Φ : W ≃ W, ∀ x, Φ x = α x t := by
  intro t ht
  by_cases he : t = a
  · subst t
    exact ⟨Equiv.refl W,fun x => (hα₀ x).symm⟩
  · have hat : a < t := lt_of_le_of_ne ht.1 (Ne.symm he)
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    obtain ⟨Φ,_,_,hpaths⟩ := ColdStartV13.GainGlobal.compact_flow_bilipschitz f hat K B
      (fun s hs => hL s (hsub hs)) (fun y => (hC y).mono hsub) (fun s hs => hB s (hsub hs))
    refine ⟨Φ,fun x => ?_⟩
    obtain ⟨β,hβ₀,hβ₁,hβ⟩ := hpaths x
    have hh := trajectories_gronwall' (fun s hs => hL s (hsub hs)) hβ
      (fun s hs => (hα x s (hsub hs)).mono hsub) t (right_mem_Icc.mpr hat.le)
    rw [hβ₀,hα₀,dist_self,zero_mul,dist_le_zero] at hh
    exact hβ₁.symm.trans hh

section Actual

open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.GainPath ColdStartV13.GainFlow ColdStartV13.GainGlobal
open ColdStartV13.GainFieldLipschitz ColdStartV13.GaussianConvolution
open ColdStartV13.GibbsCurvature ColdStartV13.CurvatureBridge ColdStartV13.ForceContinuity
open ColdStartV13.PosteriorHessianContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace

/-- Actual normalized posterior flow on a compact interval inside the gain
disk, jointly C¹ in time and the initial observation on the interval's
interior. Its spatial derivative is the exact variational trajectory. -/
theorem v13_gain_flow_jointC1 {U : E → ℝ} {κ a r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (x : E)
    (G : ℝ → Gain) (hG : ContDiff ℝ 1 G) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hgain : ∀ t ∈ Icc t₀ t₁, G t ∈ disk) :
    let F := scaledPotential U a
    let μ := gibbs F
    let v := actualVelocity μ F r x G
    let D := fun t z => fieldJacobian μ x r (G t) (deriv G t) z
    ∃ α : (E×E) → ℝ → E×E, ∃ J : (E×E) → ℝ → (E×E) →L[ℝ] (E×E),
      (∀ y, α y t₀ = y ∧
        ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt (α y) (v t (α y t)) (Icc t₀ t₁) t) ∧
      (∀ t ∈ Icc t₀ t₁, ∃ Φ : (E×E) ≃ (E×E), ∀ y, Φ y = α y t) ∧
      (∀ y, J y t₀ = ContinuousLinearMap.id ℝ (E×E)) ∧
      (∀ y t, t ∈ Icc t₀ t₁ →
        HasDerivWithinAt (J y) ((D t (α y t)).comp (J y t)) (Icc t₀ t₁) t) ∧
      ContinuousOn (fun p : ℝ×(E×E) => J p.2 p.1) (Icc t₀ t₁ ×ˢ Set.univ) ∧
      (∀ t ∈ Icc t₀ t₁, ∀ y, HasFDerivAt (fun z => α z t) (J y t) y) ∧
      ContDiffOn ℝ 1 (fun p : ℝ×(E×E) => α p.2 p.1) (Ioo t₀ t₁ ×ˢ Set.univ) := by
  intro F μ v D
  have hk' : 0 < κ := zero_lt_one.trans_le hk
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  have hFs : ContDiff ℝ 1 F := hU.comp (contDiff_const.smul contDiff_id)
  have hF : LipschitzWith a₀ (gradient F) :=
    lipschitz_scaled_gradient (hU.differentiable (by norm_num)) hLip a₀
  have hDg : Continuous (deriv G) := by
    have hf := (contDiff_one_iff_fderiv.mp hG).2
    simpa only [fderiv_apply_one_eq_deriv] using hf.clm_apply (continuous_const (y := (1:ℝ)))
  have hne : (Icc t₀ t₁).Nonempty := ⟨t₀,left_mem_Icc.mpr ht.le⟩
  obtain ⟨td,_,hd⟩ := isCompact_Icc.exists_isMaxOn hne hDg.nnnorm.continuousOn
  let K : ℝ≥0 := 2*‖r‖₊^2*a₀*‖deriv G td‖₊
  have hL (t : ℝ) (ht' : t ∈ Icc t₀ t₁) : LipschitzWith K (v t) :=
    (v13_gainField_space_uniform hk ha hr hr1 hU hsc hLip x₀ hmode x (hgain t ht')
      (deriv G t)).weaken (mul_le_mul_of_nonneg_left (hd ht') zero_le)
  have hvc : ContinuousOn (Function.uncurry v) (Icc t₀ t₁ ×ˢ Set.univ) :=
    fun p hp => (gainField_continuousAt μ hF hr x G hG p (hgain p.1 hp.1)).continuousWithinAt
  have hCt (y : E×E) : ContinuousOn (fun t => v t y) (Icc t₀ t₁) :=
    hvc.comp (continuous_id.continuousOn.prodMk continuousOn_const) (fun _ h => ⟨h,trivial⟩)
  obtain ⟨tb,_,hb⟩ := isCompact_Icc.exists_isMaxOn hne (hCt 0).nnnorm
  have hB (t : ℝ) (ht' : t ∈ Icc t₀ t₁) : ‖v t 0‖ ≤ ‖v tb 0‖₊ := by exact_mod_cast hb ht'
  choose α hα₀ hα using ode_on_compact_right v ht K ‖v tb 0‖₊ hL hCt hB
  have hD (t : ℝ) (ht' : t ∈ Icc t₀ t₁) (z : E×E) : HasFDerivAt (v t) (D t z) z :=
    gainField_hasFDerivAt_space hFs hF hZ x hr G t (hgain t ht') z
  let c := fun p : ℝ×(E×E) => (G p.1,deriv G p.1,p.2)
  have hc : Continuous c :=
    (hG.continuous.comp continuous_fst).prodMk ((hDg.comp continuous_fst).prodMk continuous_snd)
  have hDc (t : ℝ) (ht' : t ∈ Icc t₀ t₁) (z : E×E) :
      ContinuousAt (fun p : ℝ×(E×E) => D p.1 p.2) (t,z) :=
    (fieldJacobian_continuousAt μ x hr (c (t,z)) (hgain t ht')).comp
      (show ContinuousAt c (t,z) from hc.continuousAt)
  obtain ⟨J,hJ₀,hJ,hJc,hJd,hCd⟩ := flow_joint_contDiffOn ht v K hL hvc
    (fun p => D p.1 p.2) hD hDc α hα₀ hα
  exact ⟨α,J,fun y => ⟨hα₀ y,hα y⟩,
    family_bilipschitz_slices v K ‖v tb 0‖₊ hL hCt hB α hα₀ hα,hJ₀,hJ,hJc,hJd,hCd⟩

end Actual

end
end ColdStartV13.GainFlowJoint
