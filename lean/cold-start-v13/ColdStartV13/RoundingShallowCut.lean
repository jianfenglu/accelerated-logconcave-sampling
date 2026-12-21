import ColdStartV13.ProxEllipsoid

/-!
# Ou–Wang's fixed shallow ellipsoid cut at offset 1/(4d)

Reference: W. Ou and X. Wang, *Tight Sampling Complexity with Stochastic
Gradient Oracles in Fixed Dimensions*, arXiv:2609.12590, Lemma C.3.
This proves retained-ball containment and determinant contraction for
the exact rank-one update, including the exceptional interval case.
-/

namespace ColdStartV13.RoundingShallowCut

open Set InnerProductSpace Metric
open ColdStartV13.ProxEllipsoid
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def offset (n : ℝ) : ℝ := 1/(4*n)
def centerShift (n : ℝ) : ℝ := 3/(4*(n+1))
def axialScale (n : ℝ) : ℝ := (4*n+1)/(4*(n+1))
def lateralScale (n : ℝ) : ℝ := if n = 1 then 1 else Real.sqrt (1+15/(16*(n^2-1)))

/-- The normalized shallow-cap containment inequality in dimensions ≥2. -/
theorem cap_ball_large {n : ℝ} (hn : 2 ≤ n) (u x : E)
    (hu : ‖u‖ = 1) (hx : ‖x‖ ≤ 1) (hs : inner ℝ u x ≤ offset n) :
    ∃ y : E, ‖y‖ ≤ 1 ∧ axialMap u (lateralScale n) (axialScale n) y = x+centerShift n • u := by
  let s := inner ℝ u x
  let v := x-s • u
  let a := lateralScale n
  let b := axialScale n
  let e := centerShift n
  let α := offset n
  have hn0 : 0 < n := by linarith
  have hn1 : 1 < n := by linarith
  have hn₁ : 0 < n+1 := by positivity
  have hn₂ : 0 < n^2-1 := by nlinarith only [hn,sq_nonneg (n-2)]
  have hn₃ : 0 < 16*n^2-1 := by nlinarith only [hn₂]
  have hb : 0 < b := by unfold b axialScale; positivity
  have ha : 0 < a := by unfold a lateralScale; rw [ite_eq_right hn1.ne']; positivity
  have hba : b ≤ a := by
    have hb1 : b ≤ 1 := by
      unfold b axialScale
      apply (div_le_one (by positivity : 0 < 4*(n+1))).2
      linarith
    have ha1 : 1 ≤ a := by
      unfold a lateralScale
      rw [ite_eq_right hn1.ne']
      have h := Real.sqrt_le_sqrt (show 1 ≤ 1+15/(16*(n^2-1)) from
        le_add_of_nonneg_right (by positivity))
      simpa only [Real.sqrt_one] using h
    exact hb1.trans ha1
  have hs1 : -1 ≤ s := by
    have h := abs_real_inner_le_norm u x
    rw [hu,one_mul,abs_le] at h
    exact (neg_le_neg hx).trans h.1
  have hu' : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
  have ho : inner ℝ u v = 0 := by
    simp only [v,inner_sub_right,real_inner_smul_right,← show s = inner ℝ u x from rfl,hu',mul_one,sub_self]
  have hv : ‖v‖^2 = ‖x‖^2-s^2 := by
    rw [show v = x-s • u from rfl,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs,hu,one_pow,mul_one,real_inner_smul_right,real_inner_comm u x]
    change ‖x‖^2-2*(s*s)+s^2 = ‖x‖^2-s^2
    ring
  have hvl : ‖v‖^2 ≤ 1-s^2 := by
    rw [hv]
    exact sub_le_sub_right (by nlinarith [norm_nonneg x]) _
  let z := (s+e)/b
  let y := a⁻¹ • v+z • u
  have hyNorm : ‖y‖^2 = (a⁻¹)^2*‖v‖^2+z^2 := by
    rw [show y = a⁻¹ • v+z • u from rfl,norm_add_sq_real,norm_smul,norm_smul,
      Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,hu,one_pow,mul_one,
      real_inner_smul_left,real_inner_smul_right,real_inner_comm u v,ho,
      mul_zero,mul_zero,mul_zero,add_zero]
  have haInv : (a⁻¹)^2 = (16*(n^2-1))/(16*n^2-1) := by
    unfold a lateralScale
    rw [ite_eq_right hn1.ne',inv_pow,Real.sq_sqrt (by positivity)]
    field_simp [hn₂.ne',hn₃.ne']
    ring
  have hbInv : (b⁻¹)^2 = (4*(n+1))^2/(4*n+1)^2 := by
    unfold b axialScale
    rw [inv_div,div_pow]
  have hnum : (a⁻¹)^2*(1-s^2)+z^2 =
      1+((b⁻¹)^2-(a⁻¹)^2)*(s+1)*(s-α) := by
    have hz : z^2 = (b⁻¹)^2*(s+e)^2 := by
      unfold z
      rw [div_eq_inv_mul,mul_pow]
    rw [hz,haInv,hbInv]
    unfold α e offset centerShift
    field_simp [hn0.ne',hn₁.ne',hn₃.ne',show 4*n+1 ≠ 0 by positivity]
    ring
  have hyB : ‖y‖^2 ≤ 1 := by
    rw [hyNorm]
    apply (add_le_add_left (mul_le_mul_of_nonneg_left hvl (sq_nonneg a⁻¹)) _).trans
    rw [hnum]
    have hb' := pow_le_pow_left₀ (inv_nonneg.mpr ha.le) (inv_anti₀ hb hba) 2
    have hsum : 0 ≤ s+1 := by linarith only [hs1]
    have hneg := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hb') hsum)
      (sub_nonpos.mpr (show s ≤ α from hs))
    linarith only [hneg]
  refine ⟨y,by nlinarith [norm_nonneg y],?_⟩
  change axialMap u a b y = _
  have hyInner : inner ℝ u y = z := by
    simp only [y,inner_add_right,real_inner_smul_right,ho,hu',mul_zero,mul_one,zero_add]
  rw [axialMap_apply,hyInner]
  change a • (a⁻¹ • (x-s • u)+z • u)+((b-a)*z) • u = x+e • u
  rw [smul_add,smul_smul,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  have hz : b*z = s+e := by dsimp only [z]; field_simp [hb.ne']
  calc
    x - s • u + (a*z) • u + ((b-a)*z) • u = x-s • u+(b*z) • u := by module
    _ = _ := by rw [hz]; module

section Finite

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Exact normalized containment for the shallow cut, including d=1. -/
theorem cap_ball (hn : 1 ≤ Module.finrank ℝ E) (u x : E)
    (hu : ‖u‖ = 1) (hx : ‖x‖ ≤ 1)
    (hs : inner ℝ u x ≤ offset (Module.finrank ℝ E)) :
    let n : ℝ := Module.finrank ℝ E
    ∃ y : E, ‖y‖ ≤ 1 ∧ axialMap u (lateralScale n) (axialScale n) y = x+centerShift n • u := by
  by_cases h1 : Module.finrank ℝ E = 1
  · let B := FiniteDimensional.orthonormalBasisSingleton Unit ℝ h1 u hu
    let t := inner ℝ u x
    have hrepr : t • u = x := by
      simpa only [B,t,Fintype.sum_unique,OrthonormalBasis.repr_apply_apply,
        FiniteDimensional.orthonormalBasisSingleton_apply] using B.sum_repr x
    have hb : -1 ≤ t := by
      have h := abs_real_inner_le_norm u x
      rw [hu,one_mul,abs_le] at h
      exact (neg_le_neg hx).trans h.1
    have htu : t ≤ 1/4 := by simpa [h1,t,offset] using hs
    refine ⟨((t+3/8)/(5/8)) • u,?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,hu,mul_one,abs_le]
      constructor <;> linarith only [hb,htu]
    · simp only [h1,Nat.cast_one,lateralScale,ite_eq_left]
      have hu' : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
      rw [axialMap_apply,real_inner_smul_right,hu',mul_one,← hrepr]
      norm_num [axialScale,centerShift]
      module
  · have h2 : 2 ≤ Module.finrank ℝ E := by omega
    exact cap_ball_large (by exact_mod_cast h2) u x hu hx hs

/-- Dimension-uniform determinant bound for the exact shallow update. -/
theorem cap_det (u : E) (hu : ‖u‖ = 1) (hn : 1 ≤ Module.finrank ℝ E) :
    let n : ℝ := Module.finrank ℝ E
    let M : E →ₗ[ℝ] E := axialMap u (lateralScale n) (axialScale n)
    0 < LinearMap.det M ∧ LinearMap.det M ≤ Real.exp (-(1/(8*n))) := by
  intro n M
  let a := lateralScale n
  let b := axialScale n
  have hn1 : 1 ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  have hb : 0 < b := by unfold b axialScale; positivity
  have hb1 : b-1 = -3/(4*(n+1)) := by unfold b axialScale; field_simp; ring
  have ha : 0 < a := by
    unfold a lateralScale
    split
    · norm_num
    · have h : 0 < n^2-1 := by
        have h' : 1 < n := lt_of_le_of_ne hn1 (Ne.symm ‹n ≠ 1›)
        nlinarith only [h',sq_nonneg (n-1)]
      positivity
  have hd := axialMap_det u hu ha.ne' (b := b)
  change LinearMap.det M = _ at hd
  have hp : 0 < LinearMap.det M := by rw [hd]; positivity
  refine ⟨hp,(Real.log_le_iff_le_exp hp).mp ?_⟩
  rw [hd,Real.log_mul (pow_ne_zero _ ha.ne') (div_ne_zero hb.ne' ha.ne'),Real.log_pow,
    Real.log_div hb.ne' ha.ne']
  change n*Real.log a+(Real.log b-Real.log a) ≤ -(1/(8*n))
  have hlb := Real.log_le_sub_one_of_pos hb
  rw [hb1] at hlb
  by_cases h1 : n = 1
  · have ha1 : a = 1 := by simp [a,lateralScale,h1]
    rw [ha1,h1,Real.log_one]
    rw [h1] at hlb
    linarith only [hlb]
  · have hn2 : 1 < n := lt_of_le_of_ne hn1 (Ne.symm h1)
    have hh : 0 < n^2-1 := by nlinarith only [hn2,sq_nonneg (n-1)]
    have he : a^2-1 = 15/(16*(n^2-1)) := by unfold a lateralScale; rw [ite_eq_right h1,Real.sq_sqrt (by positivity)]; ring
    have hla := Real.log_le_sub_one_of_pos (sq_pos_of_pos ha)
    have hlog : Real.log (a^2) = 2*Real.log a := by rw [pow_two,Real.log_mul ha.ne' ha.ne']; ring
    rw [hlog,he] at hla
    have h := mul_le_mul_of_nonneg_left hla (show 0 ≤ n-1 by linarith)
    have hcomp : (n-1)*(15/(16*(n^2-1))) = 15/(16*(n+1)) := by
      field_simp [hh.ne',show n+1 ≠ 0 by positivity]
      ring
    rw [hcomp] at h
    have hlast : -(9/(32*(n+1))) ≤ -(1/(8*n)) := by
      apply neg_le_neg
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      linarith only [hn1]
    apply le_trans _ hlast
    have hterm₁ : -(3/(4*(n+1))) = -3/(4*(n+1)) := by ring
    rw [← hterm₁] at hlb
    rw [show 15/(16*(n+1)) = 15*(1/(n+1))/16 by field_simp] at h
    rw [show -(3/(4*(n+1))) = -3*(1/(n+1))/4 by field_simp] at hlb
    rw [show -(9/(32*(n+1))) = -9*(1/(n+1))/32 by field_simp]
    linarith only [h,hlb]

end Finite

section Actual

variable [FiniteDimensional ℝ E] [CompleteSpace E]

/-- Actual source ellipsoid update with exactly the fixed shallow offset. -/
def shallowStep (S : Ellipsoid E) (g : E) : Ellipsoid E :=
  let n : ℝ := Module.finrank ℝ E
  let u := S.direction g
  ⟨S.center-centerShift n • S.factor u,S.factor.comp (axialMap u (lateralScale n) (axialScale n))⟩

theorem shallow_step_contains {S : Ellipsoid E} {g : E} (hS : S.det ≠ 0) (hg : g ≠ 0)
    (hd : 1 ≤ Module.finrank ℝ E) {x : E} (hx : x ∈ S.region)
    (hcut : inner ℝ g (x-S.center) ≤ offset (Module.finrank ℝ E)*‖S.factor.adjoint g‖) :
    x ∈ (shallowStep S g).region := by
  obtain ⟨v,hv,he⟩ := Ellipsoid.mem_region.mp hx
  let u := S.direction g
  let d : ℝ := Module.finrank ℝ E
  have hu : ‖u‖ = 1 := S.direction_norm hS hg
  have hp := norm_pos_iff.mpr (S.pullback_ne_zero hS hg)
  rw [he,add_sub_cancel_left] at hcut
  have hcut' : inner ℝ u v ≤ offset d := by
    unfold u Ellipsoid.direction
    rw [real_inner_smul_left,S.factor.adjoint_inner_left v g]
    have h := mul_le_mul_of_nonneg_left hcut (inv_nonneg.mpr hp.le)
    have he' : ‖S.factor.adjoint g‖⁻¹*(offset d*‖S.factor.adjoint g‖) = offset d := by
      field_simp [hp.ne']
    exact h.trans_eq he'
  obtain ⟨w,hw,hrep⟩ := cap_ball hd u v hu hv hcut'
  refine Ellipsoid.mem_region.mpr ⟨w,hw,?_⟩
  change x = S.center-centerShift d • S.factor u +
    S.factor (axialMap u (lateralScale d) (axialScale d) w)
  rw [hrep,map_add,map_smul,he]
  module

theorem shallow_step_det {S : Ellipsoid E} {g : E} (hS : 0 < S.det) (hg : g ≠ 0)
    (hd : 1 ≤ Module.finrank ℝ E) :
    0 < (shallowStep S g).det ∧
      (shallowStep S g).det ≤ S.det*Real.exp (-(1/(8*(Module.finrank ℝ E : ℝ)))) := by
  let n : ℝ := Module.finrank ℝ E
  let u := S.direction g
  have hu := S.direction_norm hS.ne' hg
  obtain ⟨hpos,hdec⟩ := cap_det u hu hd
  have hdet : (shallowStep S g).det = S.det*LinearMap.det
      (axialMap u (lateralScale n) (axialScale n) : E →ₗ[ℝ] E) := by
    simp only [Ellipsoid.det,shallowStep,ContinuousLinearMap.toLinearMap_comp,LinearMap.det_comp]
    rfl
  rw [hdet]
  exact ⟨mul_pos hS hpos,mul_le_mul_of_nonneg_left hdec hS.le⟩

end Actual
end
end ColdStartV13.RoundingShallowCut
