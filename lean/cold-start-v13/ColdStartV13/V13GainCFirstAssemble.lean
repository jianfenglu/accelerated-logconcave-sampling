import ColdStartV13.V13GainCFirstSandwich
import ColdStartV13.V13GainCFirstIntegral

/-!
# First angular C derivative assembly and exact L budget

J and H are the true prefix inverse and physical Hessian lifts.
This theorem derives the first cut of their coefficient, keeping
the domination/measurability premises for the actual path explicit.
It needs no pre-existing C₁ split estimate.
-/
namespace ColdStartV13.V13GainCFirstAssemble

open Set MeasureTheory Filter ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.V13GainCFirstTensor ColdStartV13.V13GainCFirstCalculus
open ColdStartV13.V13GainCFirstIntegral ColdStartV13.V13GainCFirstSandwich
open ColdStartV13.V13GainPhysicalC
open private ColdStartV13.V13GainPhysicalC.skew_norm from ColdStartV13.V13GainPhysicalC
open scoped Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private local instance : NormedAddCommGroup (Endo I) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Endo I) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (Jacobian I) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Jacobian I) := ContinuousLinearMap.toNormedSpace

/-- Actual angular skew middle factor: the gain columns are
constant in the spatial derivative, and only the true Hessian
derivative carries the extra Gaussian slot. -/
theorem firstCuts_skew {H : V I→Endo I} {x : V I} {ρ a b c d : ℝ}
    (hH : DifferentiableAt ℝ H x) (h dg : Endo I)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (h₀ : ‖H x‖≤a) (h₁ : firstCuts ρ H x b)
    (hT : ‖h‖≤c) (hG : ‖dg‖≤d) :
    firstCuts ρ (fun y=>skew h dg (H y)) x (2*c*d*b) := by
  have hd' : ‖dg.adjoint‖≤d := by simpa only [LinearIsometryEquiv.norm_map] using hG
  have hc' : ‖h.adjoint‖≤c := by simpa only [LinearIsometryEquiv.norm_map] using hT
  let R := fun y=>(H y).comp dg.adjoint
  let R' := fun y=>(H y).comp h.adjoint
  have hR : DifferentiableAt ℝ R x := hH.clm_comp (differentiableAt_const _)
  have hR' : DifferentiableAt ℝ R' x := hH.clm_comp (differentiableAt_const _)
  have hR₀ : ‖R x‖≤a*d := (opNorm_comp_le _ _).trans
    (mul_le_mul h₀ hd' (norm_nonneg _) ha)
  have hR₀' : ‖R' x‖≤a*c := (opNorm_comp_le _ _).trans
    (mul_le_mul h₀ hc' (norm_nonneg _) ha)
  have hR₁ : firstCuts ρ R x (b*d) := by
    simpa only [mul_zero,zero_add] using firstCuts_comp ρ hH (differentiableAt_const (dg.adjoint))
      ha hd hb (le_refl (0:ℝ)) h₀ hd' h₁ (firstCuts_const dg.adjoint x ρ)
  have hR₁' : firstCuts ρ R' x (b*c) := by
    simpa only [mul_zero,zero_add] using firstCuts_comp ρ hH (differentiableAt_const (h.adjoint))
      ha hc hb (le_refl (0:ℝ)) h₀ hc' h₁ (firstCuts_const h.adjoint x ρ)
  let F := fun y=>h.comp (R y)
  let G := fun y=>dg.comp (R' y)
  have hF : DifferentiableAt ℝ F x := (differentiableAt_const h).clm_comp hR
  have hG' : DifferentiableAt ℝ G x := (differentiableAt_const dg).clm_comp hR'
  have hF₁ : firstCuts ρ F x (c*(b*d)) := by
    simpa only [zero_mul,add_zero] using firstCuts_comp ρ (differentiableAt_const h) hR
      hc (mul_nonneg ha hd) (le_refl (0:ℝ)) (mul_nonneg hb hd) hT hR₀
      (firstCuts_const h x ρ) hR₁
  have hG₁ : firstCuts ρ G x (d*(b*c)) := by
    simpa only [zero_mul,add_zero] using firstCuts_comp ρ (differentiableAt_const dg) hR'
      hd (mul_nonneg ha hc) (le_refl (0:ℝ)) (mul_nonneg hb hc) hG hR₀'
      (firstCuts_const dg x ρ) hR₁'
  rw [show 2*c*d*b=c*(b*d)+d*(b*c) by ring]
  exact firstCuts_sub hF hG' hF₁ hG₁

/-- Angular C expression with physical coefficient H and actual
path inverse J. Gain columns already include the endpoint ρ²
normalization of the angular tangent. -/
def assembly (μ : Measure ℝ) (r : ℝ) (M h : Endo I) (dg : ℝ→Endo I)
    (J H : ℝ→V I→Endo I) (x : V I) : Endo I :=
  skewRead (J 1 x) M + r^2 •
    ∫ t,skewRead (J t x) (skew h (dg t) (H t x)) ∂μ

set_option maxHeartbeats 1200000 in
/-- Actual first coefficient bound from the original angular C
composition, using the source constants and an exact dominated
path derivative. Actual B/H witness bounds are separate lemmas. -/
theorem firstCuts_angular_assembly {μ : Measure ℝ} {r ρ L a : ℝ} (x : V I)
    (hr : 0≤r) (hr₁ : r≤1) (ha : 0≤a) (ha₁ : a≤1/128) (hL : 2≤L)
    (M h : Endo I) (dg : ℝ→Endo I) (J H : ℝ→V I→Endo I)
    (hM : ‖M‖≤2/L) (hh : ‖h‖≤2/L)
    (hJ : ∀ t,Differentiable ℝ (J t)) (hH : ∀ t,Differentiable ℝ (H t))
    (hJ₀ : ∀ t,‖J t x‖≤2) (hJ₁ : ∀ t,firstCuts ρ (J t) x 128)
    (hH₀ : ∀ t,‖H t x‖≤a) (hH₁ : ∀ t,firstCuts ρ (H t) x (24*a))
    (hi : Integrable (fun t=>‖dg t‖) μ) (hm : (∫ t,‖dg t‖ ∂μ)≤2)
    {s : Set (V I)} (hs : s∈𝓝 x) (bound : ℝ→ℝ)
    (hmeas : ∀ᶠ y in 𝓝 x,AEStronglyMeasurable
      (fun t=>skewRead (J t y) (skew h (dg t) (H t y))) μ)
    (hInt : Integrable (fun t=>skewRead (J t x) (skew h (dg t) (H t x))) μ)
    (hD : AEStronglyMeasurable
      (fun t=>fderiv ℝ (fun y=>skewRead (J t y) (skew h (dg t) (H t y))) x) μ)
    (hbound : Integrable bound μ)
    (hDom : ∀ᵐ t ∂μ,∀ y∈s,‖fderiv ℝ (fun z=>skewRead (J t z) (skew h (dg t) (H t z))) y‖≤bound t) :
    firstCuts ρ (assembly μ r M h dg J H) x (L^10) := by
  have hl : 0<L := by linarith
  let S (t : ℝ) (y : V I) := skew h (dg t) (H t y)
  let F (y : V I) (t : ℝ) := skewRead (J t y) (S t y)
  let D (y : V I) (t : ℝ) := fderiv ℝ (fun z=>F z t) y
  let P := fun y=>∫ t,F y t ∂μ
  let c (t : ℝ) := 2432*a/L*‖dg t‖
  have hS (t : ℝ) : Differentiable ℝ (S t) := by
    unfold S skew
    fun_prop
  have hF (t : ℝ) : Differentiable ℝ (fun y=>F y t) := by
    have hd : Differentiable ℝ (fun y=>(J t y).adjoint) :=
      (realAdjoint (I:=I)).differentiable.comp (hJ t)
    exact (hJ t).clm_comp ((hS t).clm_comp hd)
  have hC (t : ℝ) : firstCuts ρ (fun y=>F y t) x (c t) := by
    have hS₀ : ‖S t x‖≤2*a*(2/L)*‖dg t‖ := ColdStartV13.V13GainPhysicalC.skew_norm h _ _ ha (hH₀ t) hh
    have hS₁ := firstCuts_skew (hH t x) h (dg t) ha
      (by positivity : 0≤24*a) (by positivity : 0≤2/L) (norm_nonneg (dg t))
      (hH₀ t) (hH₁ t) hh le_rfl
    have Hc := firstCuts_skewRead (hJ t x) (hS t x) (by norm_num : (0:ℝ)≤2)
      (show 0≤2*a*(2/L)*‖dg t‖ by positivity) (by norm_num : (0:ℝ)≤128)
      (show 0≤2*(2/L)*‖dg t‖*(24*a) by positivity)
      (hJ₀ t) hS₀ (hJ₁ t) hS₁
    convert Hc using 1
    dsimp [c]
    ring
  have hDiff : ∀ᵐ t ∂μ,∀ y∈s,HasFDerivAt (fun z=>F z t) (D y t) y :=
    Eventually.of_forall fun t y _=>(hF t y).hasFDerivAt
  have hP : DifferentiableAt ℝ P x :=
    differentiableAt_path_integral F D x hs hmeas hInt hD bound hbound hDom hDiff
  have hPc : firstCuts ρ P x (∫ t,c t ∂μ) :=
    firstCuts_integral F D x ρ hs hmeas hInt hD bound hbound hDom hDiff
    c (hi.const_mul _) (Eventually.of_forall hC)
  have hP₁ : firstCuts ρ (fun y=>r^2 • P y) x (38/L) := by
    have h := firstCuts_smul hP hPc (r^2)
    have hSum : (∫ t,c t ∂μ)≤38/L := calc
      _ = (2432*a/L)*(∫ t,‖dg t‖ ∂μ) := integral_const_mul _ _
      _ ≤ (2432*a/L)*2 := mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ (2432*(1/128:ℝ)/L)*2 := by gcongr
      _ = _ := by ring
    have hlt : |r^2| * (∫ t,c t ∂μ)≤38/L := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left hSum (sq_nonneg _)).trans
        (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hr hr₁))
    exact twoCuts_mono hlt h
  have hEnd : firstCuts ρ (fun y=>skewRead (J 1 y) M) x (1024/L) := by
    have h := firstCuts_endpoint (hJ 1 x) (by norm_num : (0:ℝ)≤2)
      (by norm_num : (0:ℝ)≤128) (show 0≤2/L by positivity) (hJ₀ 1) (hJ₁ 1) M hM
    convert h using 1
    ring
  have hE : DifferentiableAt ℝ (fun y=>skewRead (J 1 y) M) x := by
    have hd : DifferentiableAt ℝ (fun y=>(J 1 y).adjoint) x :=
      (realAdjoint (I:=I)).differentiableAt.comp x (hJ 1 x)
    exact (hJ 1 x).clm_comp ((differentiableAt_const M).clm_comp hd)
  have hF' := firstCuts_add' hE (hP.const_smul (r^2)) hEnd hP₁
  have hL10 : 1024/L+38/L≤L^10 := by
    rw [← add_div]
    apply (div_le_iff₀ hl).mpr
    have hp : (2:ℝ)^11≤L^11 := pow_le_pow_left₀ (by norm_num) hL 11
    rw [show (11:ℕ)=10+1 by decide,pow_succ] at hp
    norm_num at hp ⊢
    linarith
  exact twoCuts_mono hL10 hF'

end
end ColdStartV13.V13GainCFirstAssemble
