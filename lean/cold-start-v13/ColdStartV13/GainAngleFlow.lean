import ColdStartV13.GainLinearGrowthFlow
import ColdStartV13.GainSkewScalar

/-! A classical family for the ordered two-leg gain paths. The auxiliary
cutoffs agree with the physical gains around the entire rectangle used by
the manuscript and only provide global autonomous ODE existence. -/
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace Metric
open scoped Topology NNReal
open ColdStartV13.GainLinearGrowthFlow
open ColdStartV13.GainSkewScalar
open ColdStartV13.GaussianConvolution ColdStartV13.CurvatureBridge
open ColdStartV13.SmoothGibbsCurvature ColdStartV13.GibbsCurvature
open ColdStartV13.ForceMixing ColdStartV13.ForceContinuity

namespace ColdStartV13.GainAngleFlow

noncomputable section

private def gainClip {b₁ b₂ : ℝ} (h₁ : 0 < b₁) (h₂ : b₁ < b₂) (t : ℝ) : ℝ :=
  (⟨b₁,b₂,h₁,h₂⟩ : ContDiffBump (0:ℝ)) t * t

private theorem gainClip_smooth {b₁ b₂ : ℝ} (h₁ : 0 < b₁) (h₂ : b₁ < b₂) :
    ContDiff ℝ 1 (gainClip h₁ h₂) :=
  (show ContDiff ℝ 1 (⟨b₁,b₂,h₁,h₂⟩ : ContDiffBump (0:ℝ)) from
    ContDiffBump.contDiff _).mul contDiff_id

private theorem gainClip_eq {b₁ b₂ : ℝ} (h₁ : 0 < b₁) (h₂ : b₁ < b₂) {t : ℝ}
    (ht : |t| ≤ b₁) : gainClip h₁ h₂ t = t := by
  let f : ContDiffBump (0:ℝ) := ⟨b₁,b₂,h₁,h₂⟩
  have h : t ∈ closedBall (0:ℝ) f.rIn := by simpa [f,Real.dist_eq] using ht
  change f t*t = t
  rw [f.one_of_mem_closedBall h,one_mul]

private theorem gainClip_odd {b₁ b₂ : ℝ} (h₁ : 0 < b₁) (h₂ : b₁ < b₂) (t : ℝ) :
    gainClip h₁ h₂ (-t) = - gainClip h₁ h₂ t := by
  simp [gainClip,ContDiffBump.neg]

private theorem abs_gainClip_le {b₁ b₂ : ℝ} (h₁ : 0 < b₁) (h₂ : b₁ < b₂) (t : ℝ) :
    |gainClip h₁ h₂ t| ≤ b₂ := by
  let f : ContDiffBump (0:ℝ) := ⟨b₁,b₂,h₁,h₂⟩
  change |f t*t| ≤ b₂
  by_cases ht : |t| < b₂
  · rw [abs_mul,abs_of_nonneg (f.nonneg' t)]
    exact (mul_le_of_le_one_left (abs_nonneg _) f.le_one).trans ht.le
  · have h : t ∉ Function.support f := by rw [f.support_eq]; simpa [f,Real.dist_eq] using ht
    have h' : f t = 0 := by simpa only [Function.mem_support,not_ne_iff] using h
    rw [h',zero_mul,abs_zero]
    exact (h₁.trans h₂).le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : NormedAddCommGroup (E→L[ℝ]ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem const_of_deriv_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} {p : ℝ → V} {u t : ℝ} (hu : u ∈ Icc a b) (ht : t ∈ Icc a b)
    (h : ∀ v ∈ Icc a b, HasDerivWithinAt p 0 (Icc a b) v) : p t = p u := by
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le h
    (fun _ _ => by simp : ∀ v ∈ Icc a b, ‖(0:V)‖ ≤ (0:ℝ))
    (convex_Icc a b) hu ht
  simpa only [zero_mul,norm_le_zero_iff,sub_eq_zero] using hh

/-- State coordinates: signed horizontal gain, frozen angular gain,
external center, evolving first Gaussian observation. -/
abbrev AngleState (E : Type*) := ℝ × (ℝ × (E×E))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private def angleFlip : AngleState E →L[ℝ] AngleState E :=
  let P := ContinuousLinearMap.fst ℝ ℝ (ℝ × (E×E))
  let Q := ContinuousLinearMap.snd ℝ ℝ (ℝ × (E×E))
  let R := (ContinuousLinearMap.fst ℝ ℝ (E×E)).comp Q
  let S := (ContinuousLinearMap.snd ℝ ℝ (E×E)).comp Q
  P.prod ((-R).prod S)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem angleFlip_apply (p : AngleState E) :
    angleFlip p = (p.1,-p.2.1,p.2.2.1,p.2.2.2) := rfl

set_option maxHeartbeats 800000 in
omit [MeasurableSpace E] [BorelSpace E] in
/-- Autonomous adjunction of the gain clock gives a joint C¹ two-parameter
family. The genuine horizontal evolution is even in a frozen angle when
its external center and initial first observation are held fixed. -/
theorem smooth_even_angle_flow {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hs1 : s < 1)
    (f : ℝ → E → E)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)))
    (K : ℝ≥0) (hK : ∀ q, 0 < q → q ≤ r → LipschitzWith K (f q)) :
    ∃ e b : ℝ, 0 < e ∧ s < b ∧
      ∃ A : ℝ → ℝ → E → E → E,
        ContDiffOn ℝ 1 (fun p : AngleState E => A p.1 p.2.1 p.2.2.1 p.2.2.2)
          (Ioo (-b) b ×ˢ (univ : Set (ℝ×(E×E)))) ∧
        (∀ θ x w, A 0 θ x w = w) ∧
        (∀ t ∈ Icc 0 s, ∀ θ x w, A t (-θ) x w = A t θ x w) ∧
        (∀ t ∈ Ioo (-b) b, ∀ θ, |θ| ≤ e → 0 < 1-t^2-θ^2) ∧
        (∀ t ∈ Ioo (-b) b, ∀ θ, |θ| ≤ e → ∀ x w,
          HasDerivAt (fun v => A v θ x w)
            (-r • f (r*Real.sqrt (1-t^2-θ^2)) (x + (r*t) • A t θ x w)) t) := by
  let b : ℝ := (s+1)/2
  let c : ℝ := (b+1)/2
  have hb : s < b := by dsimp [b]; linarith
  have hb0 : 0 < b := hs.trans hb
  have hc : b < c := by dsimp [c,b]; linarith
  have hc1 : c < 1 := by dsimp [c,b]; linarith
  let d : ℝ := (1-c)/2
  have hd : 0 < d := by dsimp [d]; linarith
  have hc0 : 0 < c := hb0.trans hc
  have hcd : 0 < 1-c^2-d^2 := by
    have h' : c+d < 1 := by dsimp [d]; linarith
    nlinarith [mul_pos hc0 hd,mul_pos (show 0 < 1-c-d by linarith)
      (show 0 < 1+c+d by positivity)]
  let η := gainClip hb0 hc
  let χ := gainClip (half_pos hd) (half_lt_self hd)
  let rad := fun (p : AngleState E) => r*Real.sqrt (1-(η p.1)^2-(χ p.2.1)^2)
  let ctr := fun (p : AngleState E) => p.2.2.1 + (r*η p.1) • p.2.2.2
  let ℓ := r*Real.sqrt (1-c^2-d^2)
  have hℓ : 0 < ℓ := mul_pos hr (Real.sqrt_pos.mpr hcd)
  have hrad (p : AngleState E) : ℓ ≤ rad p ∧ rad p ≤ r := by
    have hη : (η p.1)^2 ≤ c^2 := by
      rw [← sq_abs (η p.1)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_gainClip_le hb0 hc p.1) _
    have hχ : (χ p.2.1)^2 ≤ d^2 := by
      rw [← sq_abs (χ p.2.1)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_gainClip_le (half_pos hd) (half_lt_self hd) p.2.1) _
    exact ⟨mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hr.le,
      (mul_le_mul_of_nonneg_left
        (show Real.sqrt (1-(η p.1)^2-(χ p.2.1)^2) ≤ 1 from
          Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (η p.1),sq_nonneg (χ p.2.1)])) hr.le).trans_eq
        (mul_one _)⟩
  let v := fun (p : AngleState E) => ((1:ℝ),(0:ℝ),(0:E), -r • f (rad p) (ctr p))
  have hη : ContDiff ℝ 1 η := gainClip_smooth hb0 hc
  have hχ : ContDiff ℝ 1 χ := gainClip_smooth _ _
  have hctr : ContDiff ℝ 1 ctr :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).add
      ((contDiff_const.mul (hη.comp contDiff_fst)).smul
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  have hrarg : ContDiff ℝ 1
      (fun p : AngleState E => 1-(η p.1)^2-(χ p.2.1)^2) :=
    (contDiff_const.sub ((hη.comp contDiff_fst).pow 2)).sub
      ((hχ.comp (contDiff_fst.comp contDiff_snd)).pow 2)
  have hrargp (p : AngleState E) : 0 < 1-(η p.1)^2-(χ p.2.1)^2 := by
    by_contra! h
    have hh := hℓ.trans_le (hrad p).1
    simp [rad,Real.sqrt_eq_zero_of_nonpos h] at hh
  have hran : ContDiff ℝ 1 rad := contDiff_const.mul
    (hrarg.sqrt (fun p => (hrargp p).ne'))
  have hpair : ContDiff ℝ 1 (fun p => (rad p,ctr p)) := hran.prodMk hctr
  have hfc : ContDiff ℝ 1 (fun p => f (rad p) (ctr p)) := by
    rw [← contDiffOn_univ]
    exact hf.comp hpair.contDiffOn (fun p _ => ⟨hℓ.trans_le (hrad p).1,mem_univ _⟩)
  have hv : ContDiff ℝ 1 v :=
    contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.smul hfc)))
  have hℓr : ℓ ≤ r := (hrad (0:AngleState E)).1.trans (hrad 0).2
  have hfc0 : ContinuousOn (fun q => ‖f q 0‖) (Icc ℓ r) := by
    have h := hf.continuousOn.comp (continuousOn_id.prodMk
      (continuousOn_const (c:=(0:E)))) (fun q (hq : q ∈ Icc ℓ r) => ⟨hℓ.trans_le hq.1,mem_univ _⟩)
    exact h.norm
  obtain ⟨q₀,_,hq₀⟩ := isCompact_Icc.exists_isMaxOn ⟨ℓ,left_mem_Icc.mpr hℓr⟩ hfc0
  let K1 : ℝ≥0 := ⟨r*K*(1+r*c),by positivity⟩
  let B1 : ℝ≥0 := ⟨1+r*‖f q₀ 0‖,by positivity⟩
  have hgrow (p : AngleState E) : ‖v p‖ ≤ (K1:ℝ)*‖p‖+B1 := by
    have h₁ : ‖p.2.2.1‖ ≤ ‖p‖ := (le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    have h₂ : ‖p.2.2.2‖ ≤ ‖p‖ := (le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    have ht : ‖ctr p‖ ≤ (1+r*c)*‖p‖ := by
      dsimp [ctr]
      calc
        _ ≤ ‖p.2.2.1‖+ ‖(r*η p.1) • p.2.2.2‖ := norm_add_le _ _
        _ = ‖p.2.2.1‖+ (r*|η p.1|)*‖p.2.2.2‖ := by
          rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hr]
        _ ≤ ‖p‖+ (r*c)*‖p‖ := add_le_add h₁
          (mul_le_mul (mul_le_mul_of_nonneg_left (abs_gainClip_le hb0 hc _) hr.le)
            h₂ (norm_nonneg _) (by positivity))
        _ = _ := by ring
    have hl := (hK (rad p) (hℓ.trans_le (hrad p).1) (hrad p).2).dist_le_mul (ctr p) 0
    rw [dist_eq_norm,dist_zero_right] at hl
    have hn : ‖f (rad p) (ctr p)‖ ≤ (K:ℝ)*((1+r*c)*‖p‖)+‖f q₀ 0‖ := by
      calc
        _ ≤ ‖f (rad p) (ctr p) - f (rad p) 0‖+‖f (rad p) 0‖ := norm_le_norm_sub_add _ _
        _ ≤ _ := add_le_add (hl.trans (mul_le_mul_of_nonneg_left ht K.coe_nonneg)) (hq₀ (hrad p))
    have hvn : ‖v p‖ = max 1 (r*‖f (rad p) (ctr p)‖) := by
      simp only [v,Prod.norm_def,norm_one,norm_zero,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hr]
      rw [max_eq_right (by positivity : 0 ≤ r*‖f (rad p) (ctr p)‖),
        max_eq_right (by positivity : 0 ≤ r*‖f (rad p) (ctr p)‖)]
    rw [hvn]
    change max 1 (r* ‖f (rad p) (ctr p)‖) ≤ r*K*(1+r*c)*‖p‖+(1+r*‖f q₀ 0‖)
    apply max_le
    · have : 0 ≤ r*(K:ℝ)*(1+r*c)*‖p‖ := by positivity
      have : 0 ≤ r*‖f q₀ 0‖ := by positivity
      linarith
    · nlinarith [mul_le_mul_of_nonneg_left hn hr.le]
  obtain ⟨Φ,_,hΦ,hΦs,hΦi⟩ := autonomous_linear_growth_characteristics v hv K1 B1 hgrow
    (show -b < b by linarith)
  let P := fun (z : AngleState E) (t : ℝ) => Φ t ((Φ 0).symm z)
  have hP₀ (z : AngleState E) : P z 0 = z := (Φ 0).apply_symm_apply z
  have hP (z : AngleState E) (t : ℝ) (ht : t ∈ Icc (-b) b) :
      HasDerivWithinAt (P z) (v (P z t)) (Icc (-b) b) t := hΦ _ _ ht
  let T := ContinuousLinearMap.fst ℝ ℝ (ℝ × (E×E))
  let I := ContinuousLinearMap.snd ℝ ℝ (ℝ × (E×E))
  let Q := (ContinuousLinearMap.fst ℝ ℝ (E×E)).comp I
  let J := (ContinuousLinearMap.snd ℝ ℝ (E×E)).comp I
  let X := (ContinuousLinearMap.fst ℝ E E).comp J
  let W := (ContinuousLinearMap.snd ℝ E E).comp J
  have ht0 : (0:ℝ) ∈ Icc (-b) b := ⟨by linarith,hb0.le⟩
  have htime (z : AngleState E) (t : ℝ) (ht : t ∈ Icc (-b) b) :
      (P z t).1 = t+z.1 := by
    have h1 (u : ℝ) (hu : u ∈ Icc (-b) b) :
        HasDerivWithinAt (fun u => (P z u).1-u) 0 (Icc (-b) b) u := by
      have hOne : HasDerivWithinAt (fun u => (P z u).1) (1:ℝ) (Icc (-b) b) u :=
        T.hasFDerivAt.comp_hasDerivWithinAt u (hP z u hu)
      exact (hOne.sub (hasDerivWithinAt_id u (Icc (-b) b))).congr_deriv (sub_self _)
    have he := const_of_deriv_zero ht0 ht h1
    rw [hP₀,sub_zero] at he
    linarith
  have hang (z : AngleState E) (t : ℝ) (ht : t ∈ Icc (-b) b) :
      (P z t).2.1 = z.2.1 := by
    suffices he : (P z t).2.1 = (P z 0).2.1 by rwa [hP₀] at he
    exact const_of_deriv_zero ht0 ht (fun u hu => Q.hasFDerivAt.comp_hasDerivWithinAt u (hP z u hu))
  have hcenter (z : AngleState E) (t : ℝ) (ht : t ∈ Icc (-b) b) :
      (P z t).2.2.1 = z.2.2.1 := by
    suffices he : (P z t).2.2.1 = (P z 0).2.2.1 by rwa [hP₀] at he
    exact const_of_deriv_zero ht0 ht (fun u hu => X.hasFDerivAt.comp_hasDerivWithinAt u (hP z u hu))
  have hFlip (z : AngleState E) : v (angleFlip z) = angleFlip (v z) := by
    have hr' : rad (angleFlip z) = rad z := by
      simp [rad,angleFlip_apply,χ,gainClip_odd]
    change ((1:ℝ), (0:ℝ),(0:E),-r • f (rad (angleFlip z)) (ctr (angleFlip z))) =
      angleFlip (v z)
    rw [hr',angleFlip_apply]
    simp [v,ctr,angleFlip_apply]
  let A := fun (t θ : ℝ) (x w : E) => (P (0,θ,x,w) t).2.2.2
  refine ⟨d/2,b,half_pos hd,hb,A,?_,?_,?_,?_,?_⟩
  · have h0C : ContDiff ℝ 1 (fun z : AngleState E => (Φ 0).symm z) := by
      rw [← contDiffOn_univ]
      have hB := (show ContDiffOn ℝ 1 (fun p : ℝ × AngleState E => (Φ p.1).symm p.2)
        (Ioo (-b) b ×ˢ Set.univ) from hΦi)
      exact hB.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ _ => ⟨⟨by linarith,hb0⟩,mem_univ _⟩)
    have hC : ContDiff ℝ 1 (fun z : AngleState E => ((0:ℝ),z.2)) :=
      contDiff_const.prodMk contDiff_snd
    have h : ContDiff ℝ 1 (fun p : AngleState E => (p.1,(Φ 0).symm (0,p.2))) :=
      contDiff_fst.prodMk (h0C.comp hC)
    have hp := hΦs.comp h.contDiffOn
      (fun p (hp : p ∈ Ioo (-b) b ×ˢ (univ : Set (ℝ×(E×E)))) => ⟨hp.1,mem_univ _⟩)
    exact W.contDiff.comp_contDiffOn hp
  · intro θ x w
    simp [A,hP₀]
  · intro t ht θ x w
    have hin : Icc 0 b ⊆ Icc (-b) b := Icc_subset_Icc_left (by linarith)
    let z : AngleState E := (0,θ,x,w)
    have h1 (u : ℝ) (hu : u ∈ Icc 0 b) : HasDerivWithinAt (P (angleFlip z))
        (v (P (angleFlip z) u)) (Icc 0 b) u := (hP _ _ (hin hu)).mono hin
    have h2 (u : ℝ) (hu : u ∈ Icc 0 b) : HasDerivWithinAt (fun u => angleFlip (P z u))
        (v (angleFlip (P z u))) (Icc 0 b) u := by
      rw [hFlip]
      exact angleFlip.hasFDerivAt.comp_hasDerivWithinAt u ((hP _ _ (hin hu)).mono hin)
    have he := autonomous_unique v hv hb0.le h1 h2 (by rw [hP₀,hP₀])
      (show t ∈ Icc 0 b from ⟨ht.1,ht.2.trans hb.le⟩)
    exact (show (P (angleFlip z) t).2.2.2 = (angleFlip (P z t)).2.2.2 from
      congrArg (fun p : AngleState E => p.2.2.2) he)
  · intro t ht θ hθ
    have hηt := gainClip_eq hb0 hc (abs_le.mpr ⟨ht.1.le,ht.2.le⟩)
    have hχθ := gainClip_eq (half_pos hd) (half_lt_self hd) hθ
    change η t = t at hηt
    change χ θ = θ at hχθ
    have hh := hrargp (t,θ,0,0)
    change 0 < 1-(η t)^2-(χ θ)^2 at hh
    rwa [hηt,hχθ] at hh
  · intro t ht θ hθ x w
    let z : AngleState E := (0,θ,x,w)
    have ht' := Ioo_subset_Icc_self ht
    have hηt : η (P z t).1 = t := by
      rw [htime z t ht',show z.1 = 0 from rfl,add_zero]
      exact gainClip_eq hb0 hc (abs_le.mpr ⟨ht.1.le,ht.2.le⟩)
    have hχθ : χ (P z t).2.1 = θ := by
      rw [hang z t ht',show z.2.1 = θ from rfl]
      exact gainClip_eq _ _ hθ
    have hW := W.hasFDerivAt.comp_hasDerivWithinAt t (hP z t ht')
    have h := hW.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hx : (P z t).2.2.1 = x := hcenter z t ht'
    have heq : W (v (P z t)) = -r • f (r*Real.sqrt (1-t^2-θ^2))
        (x + (r*t) • A t θ x w) := by
      change -r • f (rad (P z t)) (ctr (P z t)) = _
      simp only [rad,ctr,hηt,hχθ,hx]
      rfl
    exact h.congr_deriv heq

end
end ColdStartV13.GainAngleFlow
