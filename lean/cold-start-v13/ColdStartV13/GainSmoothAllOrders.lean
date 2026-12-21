import ColdStartV13.GainSmoothCutoff

/-! Arbitrary finite order of spatial smoothness for actual ODE paths.
The proof recursively augments a trajectory with its variational equation
and uses a common compact cutoff only for the local augmented flow. -/

open Set Filter MeasureTheory Metric
open scoped Topology NNReal
namespace ColdStartV13.GainSmoothAllOrders

noncomputable section
universe u
/-- Endpoint smoothness principle, quantified over the finite-dimensional
state space so the induction can use the augmented variational space. -/
def SpatialEndpointOrder (n : ℕ) : Prop :=
  ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W],
    ∀ (f : ℝ → W → W) {a b : ℝ} (_hab : a < b) (T : Set ℝ) (_hT : IsOpen T)
      (_hTime : Icc a b ⊆ T)
      (_hF : ContDiffOn ℝ (n:WithTop ℕ∞) (Function.uncurry f) (T ×ˢ Set.univ))
      (K : ℝ≥0) (_hL : ∀ t ∈ Icc a b, LipschitzWith K (f t))
      (α : W → ℝ → W) (_hα₀ : ∀ x, α x a = x)
      (_hα : ∀ x t, t ∈ Icc a b → HasDerivWithinAt (α x) (f t (α x t)) (Icc a b) t),
      ∀ t ∈ Icc a b, ContDiff ℝ (n:WithTop ℕ∞) (fun z => α z t)

section Cutoff
variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
local instance : CompleteSpace W := FiniteDimensional.complete ℝ W
open private trajectories_eq trajectories_gronwall from ColdStartV13.GainGlobal

set_option maxHeartbeats 1000000 in
private theorem local_endpoint_of_common_bound {n : ℕ} (hn : 1 ≤ n)
    (ih : SpatialEndpointOrder.{u} n)
    (f : ℝ → W → W) {a b : ℝ} (hab : a < b) (T : Set ℝ) (hT : IsOpen T)
    (hTime : Icc a b ⊆ T)
    (hSmooth : ContDiffOn ℝ (n:WithTop ℕ∞) (Function.uncurry f) (T ×ˢ Set.univ))
    (U : Set W) (_hU : IsOpen U) {R : ℝ} (hR : 0 < R)
    (α : W → ℝ → W) (hα₀ : ∀ z ∈ U, α z a = z)
    (hα : ∀ z ∈ U, ∀ t ∈ Icc a b,
      HasDerivWithinAt (α z) (f t (α z t)) (Icc a b) t)
    (hBound : ∀ z ∈ U, ∀ t ∈ Icc a b, ‖α z t‖ ≤ R) :
    ∀ t ∈ Icc a b, ContDiffOn ℝ (n:WithTop ℕ∞) (fun z => α z t) U := by
  let χ : ContDiffBump (0:W) := ⟨R,R+1,hR,by linarith⟩
  let g := fun (t : ℝ) (z : W) => χ z • f t z
  let S : Set (ℝ×W) := T ×ˢ Set.univ
  have hS : IsOpen S := hT.prod isOpen_univ
  have hg : ContDiffOn ℝ (n:WithTop ℕ∞) (Function.uncurry g) S :=
    (χ.contDiff.comp contDiff_snd).contDiffOn.smul hSmooth
  have hg₁ : ContDiffOn ℝ 1 (Function.uncurry g) S := hg.of_le (by exact_mod_cast hn)
  let D := fun p : ℝ×W => (fderiv ℝ (Function.uncurry g) p).comp (ContinuousLinearMap.inr ℝ ℝ W)
  have hD (t : ℝ) (ht : t ∈ T) (z : W) : HasFDerivAt (g t) (D (t,z)) z := by
    have H : HasFDerivAt (Function.uncurry g) (fderiv ℝ (Function.uncurry g) (t,z)) (t,z) :=
      ((hg₁ (t,z) ⟨ht,trivial⟩).contDiffAt (hS.mem_nhds ⟨ht,trivial⟩)).differentiableAt one_ne_zero
        |>.hasFDerivAt
    exact H.comp z (hasFDerivAt_prodMk_right t z)
  have hDC : ContinuousOn D S := by
    have hWithin := (hg₁.fderivWithin hS.uniqueDiffOn (m:=0) (by norm_num)).continuousOn
    refine (hWithin.clm_comp (continuousOn_const (c:=ContinuousLinearMap.inr ℝ ℝ W))).congr fun p hp => ?_
    have hp' := ((hg₁ p hp).contDiffAt (hS.mem_nhds hp)).differentiableAt one_ne_zero
    change (fderiv ℝ (Function.uncurry g) p).comp (ContinuousLinearMap.inr ℝ ℝ W) =
      (fderivWithin ℝ (Function.uncurry g) S p).comp (ContinuousLinearMap.inr ℝ ℝ W)
    rw [fderivWithin_eq_fderiv (hS.uniqueDiffOn p hp) hp']
  have hDAt (t : ℝ) (ht : t ∈ Icc a b) (z : W) : ContinuousAt D (t,z) :=
    (hDC _ ⟨hTime ht,trivial⟩).continuousAt (hS.mem_nhds ⟨hTime ht,trivial⟩)
  let K₀ : Set (ℝ×W) := Icc a b ×ˢ closedBall (0:W) (R+1)
  have hK₀ : IsCompact K₀ := isCompact_Icc.prod (isCompact_closedBall ..)
  have hsubset : K₀ ⊆ S := Set.prod_mono hTime (subset_univ _)
  obtain ⟨L,hL⟩ := ((hK₀.image_of_continuousOn (hDC.norm.mono hsubset)).bddAbove)
  let K : ℝ≥0 := ⟨max 0 L,le_max_left ..⟩
  have hNorm (t : ℝ) (ht : t ∈ Icc a b) (z : W) : ‖D (t,z)‖ ≤ (K:ℝ) := by
    by_cases hZ : z ∈ closedBall (0:W) (R+1)
    · exact (hL ⟨(t,z),⟨ht,hZ⟩,rfl⟩).trans (le_max_right ..)
    · have hh : ∀ᶠ y in 𝓝 z, y ∉ tsupport (⇑χ) := by
        rw [χ.tsupport_eq]
        exact isClosed_closedBall.isOpen_compl.mem_nhds hZ
      have hEq : g t =ᶠ[𝓝 z] 0 := by
        filter_upwards [hh] with y hy
        simp [g,image_eq_zero_of_notMem_tsupport hy]
      rw [← (hD t (hTime ht) z).fderiv, hEq.fderiv_eq]
      simp
  have hgLip (t : ℝ) (ht : t ∈ Icc a b) : LipschitzWith K (g t) :=
    lipschitzWith_of_nnnorm_fderiv_le
      (fun z => (hD t (hTime ht) z).differentiableAt) (fun z => by
        rw [(hD t (hTime ht) z).fderiv]
        exact hNorm t ht z)
  have hgC : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Set.univ) :=
    hg.continuousOn.mono (Set.prod_mono hTime (subset_univ _))
  have hgCt (z : W) : ContinuousOn (fun t => g t z) (Icc a b) :=
    hgC.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,trivial⟩)
  obtain ⟨tm,_,hm⟩ := isCompact_Icc.exists_isMaxOn
    ⟨a,left_mem_Icc.mpr hab.le⟩ (hgCt 0).nnnorm
  have hB (t : ℝ) (ht : t ∈ Icc a b) : ‖g t 0‖ ≤ ‖g tm 0‖₊ := by exact_mod_cast hm ht
  choose β hβ₀ hβ using ColdStartV13.GainGlobal.ode_on_compact_right g hab K ‖g tm 0‖₊ hgLip hgCt hB
  have hβC := ih W g hab T hT hTime hg K hgLip β hβ₀ hβ
  intro t ht
  refine (hβC t ht).contDiffOn.congr (fun z hz => ?_)
  have hαg (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivWithinAt (α z) (g s (α z s)) (Icc a b) s := by
    have h : χ (α z s) = 1 := χ.one_of_mem_closedBall (by
      simpa [mem_closedBall,dist_zero_right] using hBound z hz s hs)
    simpa [g,h] using (hα z hz s hs)
  exact (trajectories_eq hgLip hαg (hβ z)
    ((hα₀ z hz).trans (hβ₀ z).symm) ht)


set_option maxHeartbeats 1000000 in
private theorem endpoint_Csucc_of_joint_variation {n : ℕ} (hn : 1 ≤ n)
    (ih : SpatialEndpointOrder.{u} n)
    (f : ℝ → W → W) (D : ℝ×W → W →L[ℝ]W) {a b : ℝ} (hab : a < b)
    (T : Set ℝ) (hT : IsOpen T) (hTime : Icc a b ⊆ T)
    (hF : ContDiffOn ℝ (n:WithTop ℕ∞) (Function.uncurry f) (T ×ˢ Set.univ))
    (hD : ContDiffOn ℝ (n:WithTop ℕ∞) D (T ×ˢ Set.univ))
    (α : W → ℝ → W) (J : W → ℝ → W →L[ℝ]W)
    (hα₀ : ∀ x, α x a = x)
    (hα : ∀ x t, t ∈ Icc a b → HasDerivWithinAt (α x) (f t (α x t)) (Icc a b) t)
    (hJ₀ : ∀ x, J x a = ContinuousLinearMap.id ℝ W)
    (hJ : ∀ x t, t ∈ Icc a b → HasDerivWithinAt (J x) ((D (t,α x t)).comp (J x t)) (Icc a b) t)
    (hαC : ContinuousOn (fun p : ℝ×W => α p.2 p.1) (Icc a b ×ˢ Set.univ))
    (hJC : ContinuousOn (fun p : ℝ×W => J p.2 p.1) (Icc a b ×ˢ Set.univ))
    (hJD : ∀ t ∈ Icc a b, ∀ x, HasFDerivAt (fun z => α z t) (J x t) x) :
    ∀ t ∈ Icc a b, ContDiff ℝ ((n+1:ℕ):WithTop ℕ∞) (fun z => α z t) := by
  let L := W→L[ℝ]W
  let V := W×L
  let aug := fun (t : ℝ) (p : V) => (f t p.1,(D (t,p.1)).comp p.2)
  let P := fun q : ℝ×V => (q.1,q.2.1)
  have hP : ContDiff ℝ (n:WithTop ℕ∞) P := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hmap : MapsTo P (T ×ˢ (Set.univ : Set V)) (T ×ˢ (Set.univ : Set W)) :=
    fun q hq => ⟨hq.1,trivial⟩
  have hAug : ContDiffOn ℝ (n:WithTop ℕ∞) (Function.uncurry aug) (T ×ˢ Set.univ) :=
    (hF.comp hP.contDiffOn hmap).prodMk
      ((hD.comp hP.contDiffOn hmap).clm_comp (contDiff_snd.comp contDiff_snd).contDiffOn)
  let Ξ := fun q : V => fun s : ℝ => (α q.1 s,(J q.1 s).comp q.2)
  have hΞ₀ (q : V) : Ξ q a = q := by
    change (α q.1 a,(J q.1 a).comp q.2) = _
    rw [hα₀,hJ₀,ContinuousLinearMap.id_comp]
  have hΞD (q : V) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (Ξ q) (aug t (Ξ q t)) (Icc a b) t := by
    have H := (hJ q.1 t ht).clm_comp (hasDerivWithinAt_const t (Icc a b) q.2)
    have h₂ : HasDerivWithinAt (fun s => (J q.1 s).comp q.2)
        ((D (t,α q.1 t)).comp ((J q.1 t).comp q.2)) (Icc a b) t := by
      simpa only [ContinuousLinearMap.comp_zero,add_zero,ContinuousLinearMap.comp_assoc] using H
    exact (hα q.1 t ht).prodMk h₂
  have hΞC : ContinuousOn (fun q : ℝ×V => Ξ q.2 q.1)
      (Icc a b ×ˢ Set.univ) :=
    (hαC.comp hP.continuous.continuousOn (fun q hq => ⟨hq.1,trivial⟩)).prodMk
      ((hJC.comp hP.continuous.continuousOn (fun q hq => ⟨hq.1,trivial⟩)).clm_comp
        (continuous_snd.comp continuous_snd).continuousOn)
  intro t ht
  have hJC₁ : ContDiff ℝ (n:WithTop ℕ∞) (fun x => J x t) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    let q₀ : V := (x,ContinuousLinearMap.id ℝ W)
    let C : Set (ℝ×V) := Icc a b ×ˢ closedBall q₀ 1
    have hC : IsCompact C := isCompact_Icc.prod (isCompact_closedBall _ _)
    have hsub : C ⊆ Icc a b ×ˢ Set.univ := Set.prod_mono Subset.rfl (subset_univ _)
    obtain ⟨R,hR⟩ := (hC.image_of_continuousOn (hΞC.norm.mono hsub)).bddAbove
    let U := ball q₀ 1
    have hB (q : V) (hq : q ∈ U) (s : ℝ) (hs : s ∈ Icc a b) :
        ‖Ξ q s‖ ≤ max 1 R := (hR ⟨(s,q),⟨hs,ball_subset_closedBall hq⟩,rfl⟩).trans
          (le_max_right ..)
    have hΞC₁ := local_endpoint_of_common_bound hn ih aug hab T hT hTime hAug U isOpen_ball
      (zero_lt_one.trans_le (le_max_left 1 R)) Ξ (fun q _ => hΞ₀ q)
      (fun q _ => hΞD q) hB t ht
    have hx₀ : q₀ ∈ U := mem_ball_self one_pos
    have hAt := (hΞC₁ q₀ hx₀).contDiffAt (isOpen_ball.mem_nhds hx₀)
    have h := contDiffAt_snd.comp x (hAt.comp x (contDiffAt_id.prodMk contDiffAt_const))
    have hEq : (Prod.snd ∘ (fun z => Ξ z t) ∘ fun y : W =>
        (id y,ContinuousLinearMap.id ℝ W)) = fun y => J y t := by
      funext y
      exact ContinuousLinearMap.comp_id (J y t)
    rw [hEq] at h
    exact h
  rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_fderiv]
  refine ⟨fun z => (hJD t ht z).differentiableAt,by simp,?_⟩
  rw [show fderiv ℝ (fun z => α z t) = fun z => J z t from funext fun z => (hJD t ht z).fderiv]
  exact hJC₁


set_option maxHeartbeats 1000000 in
private theorem compact_spatial_flow_Csucc {n : ℕ} (ih : SpatialEndpointOrder.{u} n) (f : ℝ → W → W) {a b : ℝ} (hab : a < b)
    (T : Set ℝ) (hT : IsOpen T) (hTime : Icc a b ⊆ T)
    (hF : ContDiffOn ℝ ((n+1:ℕ):WithTop ℕ∞) (Function.uncurry f) (T ×ˢ Set.univ))
    (K : ℝ≥0) (hL : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (α : W → ℝ → W) (hα₀ : ∀ x, α x a = x)
    (hα : ∀ x t, t ∈ Icc a b → HasDerivWithinAt (α x) (f t (α x t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, ContDiff ℝ ((n+1:ℕ):WithTop ℕ∞) (fun z => α z t) := by
  let S : Set (ℝ×W) := T ×ˢ Set.univ
  have hS : IsOpen S := hT.prod isOpen_univ
  let D := fun p : ℝ×W => (fderiv ℝ (Function.uncurry f) p).comp (ContinuousLinearMap.inr ℝ ℝ W)
  have hF₁ : ContDiffOn ℝ 1 (Function.uncurry f) S := hF.of_le (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n)))
  have hD (t : ℝ) (ht : t ∈ T) (z : W) : HasFDerivAt (f t) (D (t,z)) z := by
    have H : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (t,z)) (t,z) :=
      ((hF₁ (t,z) ⟨ht,trivial⟩).contDiffAt (hS.mem_nhds ⟨ht,trivial⟩)).differentiableAt one_ne_zero
        |>.hasFDerivAt
    exact H.comp z (hasFDerivAt_prodMk_right t z)
  have hDC : ContDiffOn ℝ (n:WithTop ℕ∞) D S := by
    have hWithin := hF.fderivWithin hS.uniqueDiffOn (m:=(n:WithTop ℕ∞)) (by simp only [Nat.cast_add,Nat.cast_one,le_refl])
    refine (hWithin.clm_comp (contDiffOn_const (c:=ContinuousLinearMap.inr ℝ ℝ W))).congr
      fun p hp => ?_
    have hp' := ((hF₁ p hp).contDiffAt (hS.mem_nhds hp)).differentiableAt one_ne_zero
    change (fderiv ℝ (Function.uncurry f) p).comp (ContinuousLinearMap.inr ℝ ℝ W) =
      (fderivWithin ℝ (Function.uncurry f) S p).comp (ContinuousLinearMap.inr ℝ ℝ W)
    rw [fderivWithin_eq_fderiv (hS.uniqueDiffOn p hp) hp']
  have hDAt (t : ℝ) (ht : t ∈ Icc a b) (z : W) : ContinuousAt D (t,z) :=
    (hDC.continuousOn _ ⟨hTime ht,trivial⟩).continuousAt (hS.mem_nhds ⟨hTime ht,trivial⟩)
  have hFC : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Set.univ) :=
    hF.continuousOn.mono (Set.prod_mono hTime (subset_univ _))
  obtain ⟨J,hJ₀,hJ,hJC,hJD,_⟩ := ColdStartV13.GainFlowJoint.flow_joint_contDiffOn
    hab f K hL hFC D (fun t ht => hD t (hTime ht)) hDAt α hα₀ hα
  have hαC : ContinuousOn (fun p : ℝ×W => α p.2 p.1) (Icc a b ×ˢ Set.univ) := by
    rintro ⟨t,x⟩ hp
    have ht : t ∈ Icc a b := hp.1
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    let k := Real.exp (K*(b-a))
    have hk : 0 < k := Real.exp_pos _
    obtain ⟨d,hd,hcont⟩ := Metric.continuousWithinAt_iff.mp (hα x t ht).continuousWithinAt
      (ε/2) (by positivity)
    refine ⟨min d (ε/(2*k)),lt_min hd (by positivity),?_⟩
    rintro ⟨s,y⟩ hs hDxy
    have hs' : s ∈ Icc a b := hs.1
    have hsd : dist s t < d := (le_max_left _ _).trans_lt
      ((show max (dist s t) (dist y x) < min d (ε/(2*k)) from hDxy).trans_le (min_le_left _ _))
    have hyd : dist y x < ε/(2*k) := (le_max_right _ _).trans_lt
      ((show max (dist s t) (dist y x) < min d (ε/(2*k)) from hDxy).trans_le (min_le_right _ _))
    have hh := trajectories_gronwall hL (hα y) (hα x) s hs'
    rw [hα₀,hα₀] at hh
    have hm : Real.exp ((K:ℝ)*(s-a)) ≤ k :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hs'.2 a) K.coe_nonneg)
    have hz := (hh.trans (mul_le_mul_of_nonneg_left hm dist_nonneg)).trans_lt
      ((lt_div_iff₀ hk).mp (show dist y x < (ε/2)/k by convert hyd using 1; ring))
    change dist (α y s) (α x t) < ε
    have h := (dist_triangle (α y s) (α x s) (α x t)).trans_lt
      (add_lt_add hz (hcont hs' hsd))
    linarith
  by_cases hn : n = 0
  · subst n
    intro t ht
    simp only [Nat.zero_add,Nat.cast_one,contDiff_one_iff_fderiv]
    refine ⟨fun x => (hJD t ht x).differentiableAt,?_⟩
    rw [show fderiv ℝ (fun z => α z t) = (fun z => J z t) from
      funext (fun x => (hJD t ht x).fderiv)]
    exact continuousOn_univ.mp (hJC.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht,trivial⟩))
  · exact endpoint_Csucc_of_joint_variation (Nat.one_le_iff_ne_zero.mpr hn) ih
      f D hab T hT hTime (hF.of_le (by exact_mod_cast Nat.le_succ n)) hDC α J
      hα₀ hα hJ₀ hJ hαC hJC hJD

end Cutoff
open private trajectories_gronwall from ColdStartV13.GainGlobal

set_option maxHeartbeats 800000 in
theorem compact_spatial_endpoint_order (n : ℕ) : SpatialEndpointOrder.{u} n := by
  induction n with
  | zero =>
    intro W _ _ _ f a b hab T hT hTime hF K hL α hα₀ hα t ht
    have hLip : LipschitzWith ⟨Real.exp ((K:ℝ)*(t-a)),(Real.exp_pos _).le⟩ (fun z => α z t) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      have h := trajectories_gronwall hL (hα x) (hα y) t ht
      rw [hα₀,hα₀,mul_comm] at h
      exact h
    simpa only [Nat.cast_zero,contDiff_zero] using hLip.continuous
  | succ n ih =>
    intro W _ _ _ f a b hab T hT hTime hF K hL α hα₀ hα
    exact compact_spatial_flow_Csucc ih f hab T hT hTime hF K hL α hα₀ hα

end
end ColdStartV13.GainSmoothAllOrders
