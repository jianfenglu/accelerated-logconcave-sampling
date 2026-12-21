import ColdStartV13.V13GainCFirstCalculus
import ColdStartV13.V13GainPhysicalC
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Exact first C sandwich product rule with both Hilbert cuts

This file handles the original two-legged expression's algebra:
the endpoint term is a fixed middle operator, and the integral
uses the same double-sided conjugation on its skew term.
-/
namespace ColdStartV13.V13GainCFirstSandwich

open Finset ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.V13GainCFirstTensor ColdStartV13.V13GainCFirstCalculus
open ColdStartV13.V13GainPhysicalC

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem firstCuts_const (a : Endo I) (x : V I) (ρ : ℝ) :
    firstCuts ρ (fun _=>a) x 0 := by
  rw [firstCuts,show (fun _ : V I=>a)=Function.const (V I) a from rfl,fderiv_const,Pi.zero_apply]
  constructor <;> intro u v <;> simp [outputSplit,inputSplit,jacobianCoeff,action]

theorem firstCuts_add' {F G : V I→Endo I} {x : V I}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) {ρ a b : ℝ}
    (hA : firstCuts ρ F x a) (hB : firstCuts ρ G x b) :
    firstCuts ρ (fun y=>F y+G y) x (a+b) := by
  rw [firstCuts,show (fun y=>F y+G y)=F+G from rfl,fderiv_add hF hG,smul_add]
  change twoCuts (fun i j k=>jacobianCoeff (ρ • fderiv ℝ F x) i j k+
    jacobianCoeff (ρ • fderiv ℝ G x) i j k) _
  exact twoCuts_add hA hB

omit [DecidableEq I] in
private theorem scaled_split {J K : Type*} [Fintype J] [Fintype K] {T : J→K→ℝ}
    {a : ℝ} (b : ℝ) (h : splitBound T a) :
    splitBound (fun i j=>b*T i j) (|b| * a) := by
  intro u v
  have he : (∑ i,u i*action (fun i j=>b*T i j) v i) =
      b*(∑ i,u i*action T v i) := by
    unfold action
    simp_rw [mul_assoc b,← mul_sum]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [he,abs_mul]
  exact (mul_le_mul_of_nonneg_left (h u v) (abs_nonneg b)).trans_eq (by ring)

theorem firstCuts_smul {F : V I→Endo I} {x : V I} {ρ a : ℝ}
    (hF : DifferentiableAt ℝ F x) (h : firstCuts ρ F x a) (b : ℝ) :
    firstCuts ρ (fun y=>b • F y) x (|b| * a) := by
  rw [firstCuts,fderiv_fun_const_smul hF b]
  have he : ρ • (b • fderiv ℝ F x)=b • (ρ • fderiv ℝ F x) := by
    ext1 v
    simp only [smul_apply]
    exact smul_comm _ _ _
  rw [he]
  have hc : jacobianCoeff (b • (ρ • fderiv ℝ F x)) =
      fun i j k=>b*jacobianCoeff (ρ • fderiv ℝ F x) i j k := by
    funext i j k
    simp only [jacobianCoeff,smul_apply,PiLp.smul_apply,smul_eq_mul]
  rw [hc]
  exact ⟨scaled_split b h.1,scaled_split b h.2⟩

theorem firstCuts_neg {F : V I→Endo I} {x : V I} {ρ a : ℝ}
    (hF : DifferentiableAt ℝ F x) (h : firstCuts ρ F x a) :
    firstCuts ρ (fun y=>-F y) x a := by
  have he : (fun y=>-F y)=(fun y=>(-1:ℝ) • F y) := by
    funext y
    exact (neg_one_smul ℝ (F y)).symm
  rw [he]
  have hc := firstCuts_smul hF h (-1)
  rw [abs_neg,abs_one,one_mul] at hc
  exact hc

theorem firstCuts_sub {F G : V I→Endo I} {x : V I} {ρ a b : ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x)
    (hA : firstCuts ρ F x a) (hB : firstCuts ρ G x b) :
    firstCuts ρ (fun y=>F y-G y) x (a+b) := by
  simp only [sub_eq_add_neg]
  exact firstCuts_add' hF (show DifferentiableAt ℝ (fun y=>-G y) x from hG.neg)
    hA (firstCuts_neg hG hB)

omit [DecidableEq I] in
private theorem differentiableAt_adjoint {F : V I→Endo I} {x : V I}
    (hF : DifferentiableAt ℝ F x) : DifferentiableAt ℝ (fun y=>(F y).adjoint) x :=
  (realAdjoint (I:=I)).differentiableAt.comp x hF

/-- The actual derivative of J S J* at a fixed path row. Constants
are the exact three-term Leibniz sum, up to reordering of products. -/
theorem firstCuts_skewRead {J S : V I→Endo I} {x : V I} {ρ a a' b b' : ℝ}
    (hJ : DifferentiableAt ℝ J x) (hS : DifferentiableAt ℝ S x)
    (ha : 0≤a) (hb : 0≤b) (ha' : 0≤a') (hb' : 0≤b')
    (hJ₀ : ‖J x‖≤a) (hS₀ : ‖S x‖≤b)
    (hJ₁ : firstCuts ρ J x a') (hS₁ : firstCuts ρ S x b') :
    firstCuts ρ (fun y=>skewRead (J y) (S y)) x (a^2*b'+2*a*a'*b) := by
  let J' := fun y=>(J y).adjoint
  have hJd : DifferentiableAt ℝ J' x := differentiableAt_adjoint hJ
  have hJ₀' : ‖J' x‖≤a := by
    change ‖(J x).adjoint‖≤a
    simpa only [LinearIsometryEquiv.norm_map] using hJ₀
  have hJ₁' : firstCuts ρ J' x a' := firstCuts_adjoint hJ hJ₁
  let T := fun y=>(S y).comp (J' y)
  have hT : DifferentiableAt ℝ T x := hS.clm_comp hJd
  have hT₀ : ‖T x‖≤b*a := (opNorm_comp_le _ _).trans
    (mul_le_mul hS₀ hJ₀' (norm_nonneg _) hb)
  have hT₁ := firstCuts_comp ρ hS hJd hb ha hb' ha' hS₀ hJ₀' hS₁ hJ₁'
  have h := firstCuts_comp ρ hJ hT ha (mul_nonneg hb ha) ha' (by positivity)
    hJ₀ hT₀ hJ₁ hT₁
  convert h using 1 <;> first | rfl | ring

/-- End-point contribution J e₀ h* J*: first C derivative with the
same bounded inverse, and no new derivative of fixed gain tangent. -/
theorem firstCuts_endpoint {J : V I→Endo I} {x : V I} {ρ a a' b : ℝ}
    (hJ : DifferentiableAt ℝ J x) (ha : 0≤a) (ha' : 0≤a') (hb : 0≤b)
    (hJ₀ : ‖J x‖≤a) (hJ₁ : firstCuts ρ J x a')
    (M : Endo I) (hM : ‖M‖≤b) :
    firstCuts ρ (fun y=>skewRead (J y) M) x (2*a*a'*b) := by
  have h := firstCuts_skewRead hJ (differentiableAt_const M) ha hb ha' (le_refl (0:ℝ))
    hJ₀ hM hJ₁ (firstCuts_const M x ρ)
  simpa only [mul_zero,zero_add] using h

end
end ColdStartV13.V13GainCFirstSandwich
