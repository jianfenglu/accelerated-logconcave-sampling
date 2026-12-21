import ColdStartV13.GainAngleRead

/-! Exact force-integral and forward-clock reconstruction from the ordered
local read, without differentiating under an unverified integral. -/

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace Metric
open scoped Topology NNReal
open ColdStartV13.GainAngleFlow ColdStartV13.GainAngleRead
open ColdStartV13.ForceMixing
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.GainSkewScalar ColdStartV13.CurvatureBridge

open private gradient_lipschitz_of_bounds from ColdStartV13.GainFieldLipschitz

namespace ColdStartV13.GainForwardClock

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def angleImpulse (A : ℝ→ℝ→E→E→E) (f : ℝ→E→E) (r s : ℝ) (x w g : E) (θ : ℝ) : E :=
  ∫ t in (0:ℝ)..s, orderedForce A f r x w g t θ

omit [MeasurableSpace E] [BorelSpace E] in
theorem angleImpulse_eq_endpoint (A : ℝ→ℝ→E→E→E) (f : ℝ→E→E)
    {r s b e : ℝ} (hr : 0 < r) (hs : 0 < s) (hb : s < b)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)))
    (hA : ContDiffOn ℝ 1 (fun p : AngleState E => A p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Ioo (-b) b ×ˢ (univ : Set (ℝ×(E×E)))))
    (hA₀ : ∀ θ x w, A 0 θ x w = w)
    (hPos : ∀ t ∈ Ioo (-b) b, ∀ θ, |θ| ≤ e → 0 < 1-t^2-θ^2)
    (hDt : ∀ t ∈ Ioo (-b) b, ∀ θ, |θ| ≤ e → ∀ x w,
      HasDerivAt (fun v => A v θ x w)
        (-r • f (r*Real.sqrt (1-t^2-θ^2)) (x + (r*t) • A t θ x w)) t)
    (x w g : E) {θ : ℝ} (hθ : |θ| ≤ e) :
    angleImpulse A f r s x w g θ = (-r)⁻¹ • (orderedRead A r x w g s θ - w) := by
  let X := shiftedCenter A r x g θ
  let B := fun t => orderedRead A r x w g t θ
  let F := fun t => orderedForce A f r x w g t θ
  have hT (t : ℝ) (ht : t ∈ Icc 0 s) : t ∈ Ioo (-b) b := ⟨by linarith [ht.1],ht.2.trans_lt hb⟩
  have hD (t : ℝ) (ht : t ∈ Icc 0 s) : HasDerivAt B (-r • F t) t :=
    hDt t (hT t ht) θ hθ X w
  have hB : ContinuousOn B (Icc 0 s) := hA.continuousOn.comp
    (show ContinuousOn (fun t : ℝ => (t,θ,X,w) : ℝ→AngleState E) (Icc 0 s) from
      continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨hT t ht,mem_univ _⟩)
  have hR : ContinuousOn (fun t : ℝ => r*Real.sqrt (1-t^2-θ^2)) (Icc 0 s) :=
    (show Continuous (fun t : ℝ => r*Real.sqrt (1-t^2-θ^2)) by fun_prop).continuousOn
  have hZ : ContinuousOn (fun t : ℝ => X+(r*t) • B t) (Icc 0 s) :=
    continuousOn_const.add ((continuousOn_const.mul continuousOn_id).smul hB)
  have hF : ContinuousOn F (Icc 0 s) := hf.continuousOn.comp (hR.prodMk hZ)
    (fun t ht => ⟨mul_pos hr (Real.sqrt_pos.mpr (hPos t (hT t ht) θ hθ)),mem_univ _⟩)
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.le hB
    (fun t ht => hD t (Ioo_subset_Icc_self ht)) ((hF.intervalIntegrable_of_Icc hs.le).smul (-r))
  have hB₀ : B 0 = w := hA₀ θ X w
  rw [intervalIntegral.integral_smul,hB₀] at hI
  rw [← hI,smul_smul,inv_mul_cancel₀ (neg_ne_zero.mpr hr.ne'),one_smul]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem angleImpulse_hasDerivAt (A : ℝ→ℝ→E→E→E) (f : ℝ→E→E)
    {r s b e : ℝ} (hr : 0 < r) (hs : 0 < s) (hb : s < b) (he : 0 < e)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)))
    (hA : ContDiffOn ℝ 1 (fun p : AngleState E => A p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Ioo (-b) b ×ˢ (univ : Set (ℝ×(E×E)))))
    (hA₀ : ∀ θ x w, A 0 θ x w = w)
    (hEven : ∀ t ∈ Icc 0 s, ∀ θ x w, A t (-θ) x w = A t θ x w)
    (hPos : ∀ t ∈ Ioo (-b) b, ∀ θ, |θ| ≤ e → 0 < 1-t^2-θ^2)
    (hDt : ∀ t ∈ Ioo (-b) b, ∀ θ, |θ| ≤ e → ∀ x w,
      HasDerivAt (fun v => A v θ x w)
        (-r • f (r*Real.sqrt (1-t^2-θ^2)) (x + (r*t) • A t θ x w)) t)
    (x w g : E) :
    HasDerivAt (angleImpulse A f r s x w g)
      (-(fderiv ℝ (fun y => A s 0 y w) x) g) 0 := by
  have hD := ordered_read_hasDerivAt A (r:=r) hs hb hA hA₀ hEven (right_mem_Icc.mpr hs.le) x w g
  have h := (hD.sub_const w).const_smul ((-r)⁻¹)
  have hCorr : ∀ᶠ θ : ℝ in 𝓝 0, angleImpulse A f r s x w g θ =
      (-r)⁻¹ • (orderedRead A r x w g s θ-w) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) he] with θ hθ
    have hθ' : |θ| ≤ e := le_of_lt (by simpa [Real.dist_eq] using hθ)
    exact angleImpulse_eq_endpoint A f hr hs hb hf hA hA₀ hPos hDt x w g hθ'
  refine (h.congr_of_eventuallyEq hCorr).congr_deriv ?_
  rw [smul_smul,inv_neg,neg_mul,inv_mul_cancel₀ hr.ne',neg_one_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem axis_paths_agree (A B : E×E→ℝ→E) (f : ℝ→E→E)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hs1 : s < 1)
    (K : ℝ≥0) (hK : ∀ q, 0 < q → q ≤ r → LipschitzWith K (f q))
    (hA : ∀ p, A p 0 = p.2 ∧ ∀ t ∈ Icc 0 s, HasDerivWithinAt (A p)
      (-r • f (r*Real.sqrt (1-t^2)) (p.1+(r*t) • A p t)) (Icc 0 s) t)
    (hB : ∀ p, B p 0 = p.2 ∧ ∀ t ∈ Icc 0 s, HasDerivWithinAt (B p)
      (-r • f (r*Real.sqrt (1-t^2)) (p.1+(r*t) • B p t)) (Icc 0 s) t) :
    ∀ p t, t ∈ Icc 0 s → A p t = B p t := by
  intro p t ht
  let v := fun (t : ℝ) (w : E) => -r • f (r*Real.sqrt (1-t^2)) (p.1+(r*t) • w)
  let C : ℝ≥0 := ⟨r*K*r,by positivity⟩
  have hL (t : ℝ) (ht : t ∈ Ico 0 s) : LipschitzWith C (v t) := by
    have hpos : 0 < 1-t^2 := by
      nlinarith [mul_pos (show 0 < 1-t from sub_pos.mpr (ht.2.trans hs1))
        (show 0 < 1+t by linarith [ht.1])]
    have hle : Real.sqrt (1-t^2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
    have h := hK (r*Real.sqrt (1-t^2)) (mul_pos hr (Real.sqrt_pos.mpr hpos))
      ((mul_le_mul_of_nonneg_left hle hr.le).trans_eq (mul_one _))
    refine LipschitzWith.of_dist_le_mul (fun y z => ?_)
    dsimp [v,C]
    rw [dist_comm _ _,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hr]
    have hD := h.dist_le_mul (p.1+(r*t) • z) (p.1+(r*t) • y)
    rw [dist_eq_norm,dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hr.le ht.1)] at hD
    have hmul := mul_le_mul_of_nonneg_left hD hr.le
    rw [dist_comm y z,dist_eq_norm]
    have hlim := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show t ≤ 1 from (ht.2.trans hs1).le) hr.le) (norm_nonneg (z-y)))
      (show 0 ≤ r*(K:ℝ) by positivity)
    change r*‖f (r*Real.sqrt (1-t^2)) (p.1+(r*t) • z) -
      f (r*Real.sqrt (1-t^2)) (p.1+(r*t) • y)‖ ≤ r*K*r*‖z-y‖
    exact hmul.trans (by simpa only [mul_one,mul_assoc] using hlim)
  have he : EqOn (A p) (B p) (Icc 0 s) :=
    ODE_solution_unique_of_mem_Icc_right (s:=fun _ => Set.univ)
      (fun t ht => (hL t ht).lipschitzOnWith)
      (fun t ht => ((hA p).2 t ht).continuousWithinAt)
      (fun t ht => ((hA p).2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)) (fun _ _ => mem_univ _)
      (fun t ht => ((hB p).2 t ht).continuousWithinAt)
      (fun t ht => ((hB p).2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)) (fun _ _ => mem_univ _)
      ((hA p).1.trans (hB p).1.symm)
  exact he ht

end
end ColdStartV13.GainForwardClock
