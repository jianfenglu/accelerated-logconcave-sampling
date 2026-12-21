import ColdStartV13.VisitStackMixedCorrection
import ColdStartV13.VisitStackTestedPullback

namespace ColdStartV13.VisitStackMixedBlockJet
open ContinuousLinearMap
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackMixedCorrection
open scoped ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The local leaf correction in exact mixed readout units. -/
def leaf (r : ℝ) (f : E×(E×E)→E×E) (z : E×(E×E)) : E×E :=
  f (z.1,r⁻¹ • z.2)-r⁻¹ • z.2

theorem leaf_smooth {k : Reg} (r : ℝ) {f : E×(E×E)→E×E} (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (leaf r f) := by
  have h₂ := (contDiff_snd (E:=E) (F:=E×E) (𝕜:=ℝ) (n:=k)).const_smul r⁻¹
  exact (hf.comp (contDiff_fst.prodMk h₂)).sub h₂

/-- Exact simultaneous native mixed array derivative: only the actual
coordinate block enters each row, not the other primitive inputs.
All cross-row dependence enters the recorded chronological read map. -/
theorem first_pair {n : ℕ} (R : Radii n) (P : Program E n) {r a b : ℝ} (hr : 0<r)
    {f : E×(E×E)→E×E} (hP : smooth 1 P) (hf : ContDiff ℝ 1 f)
    (z w : Reads E (n+1)) :
    fderiv ℝ (primitive (R.append r hr) (.block P a b f)) z w =
      (fderiv ℝ (primitive R P) z.1 w.1,fderiv ℝ (leaf r f) z.2 w.2) := by
  have h₁ := ((primitive_reg R P hP).differentiable one_ne_zero z.1).hasFDerivAt
  have h₂ := ((leaf_smooth r hf).differentiable one_ne_zero z.2).hasFDerivAt
  let L₁ := (fderiv ℝ (primitive R P) z.1).comp
    (ContinuousLinearMap.fst ℝ (Reads E n) (E×(E×E)))
  let L₂ := (fderiv ℝ (leaf r f) z.2).comp
    (ContinuousLinearMap.snd ℝ (Reads E n) (E×(E×E)))
  let z' : Reads E n × (E×(E×E)) := z
  let g : Reads E n × (E×(E×E))→Array E n × (E×E) := fun y=>(primitive R P y.1,leaf r f y.2)
  have hD : HasFDerivAt g (L₁.prod L₂) z' :=
    (h₁.comp z' (hasFDerivAt_fst (𝕜:=ℝ) (p:=z'))).prodMk
      (h₂.comp z' (hasFDerivAt_snd (𝕜:=ℝ) (p:=z')))
  change fderiv ℝ g z' w = _
  exact DFunLike.congr_fun hD.fderiv w

private theorem smooth_one {n : ℕ} (P : Program E n) (h : smooth 2 P) : smooth 1 P := by
  induction P with
  | root a f => exact h.of_le (by norm_num)
  | block P a b f ih => exact ⟨ih h.1,h.2.of_le (by norm_num)⟩

/-- Hessian tested on any genuine fixed array column at a stack
readout. The second slot sees the actual motion ψ, and its two
blockwise projections; no independent-array motion is assumed. -/
theorem probed_pair {n : ℕ} (R : Radii n) (P : Program E n) {r a b : ℝ} (hr : 0<r)
    {f : E×(E×E)→E×E} (hP : smooth 2 P) (hf : ContDiff ℝ 2 f)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ψ : X→Reads E (n+1)) (x : X) (hd : DifferentiableAt ℝ ψ x) (w : Reads E (n+1)) :
    fderiv ℝ (fun y=>fderiv ℝ (primitive (R.append r hr) (.block P a b f)) (ψ y) w) x =
      ((fderiv ℝ (fun y=>fderiv ℝ (primitive R P) (ψ y).1 w.1) x).prod
        (fderiv ℝ (fun y=>fderiv ℝ (leaf r f) (ψ y).2 w.2) x)) := by
  have hP₁ : smooth 1 P := smooth_one P hP
  have hf₁ := hf.of_le (show (1:WithTop ℕ∞)≤2 by norm_num)
  have hEq : (fun y=>fderiv ℝ (primitive (R.append r hr) (.block P a b f)) (ψ y) w)=
      (fun y=>(fderiv ℝ (primitive R P) (ψ y).1 w.1,fderiv ℝ (leaf r f) (ψ y).2 w.2)) := by
    funext y
    exact first_pair R P hr hP₁ hf₁ (ψ y) w
  rw [hEq]
  have h1 : ContDiff ℝ 1 (fderiv ℝ (primitive R P)) :=
    (primitive_reg R P hP).fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 1 (fderiv ℝ (leaf r f)) :=
    (leaf_smooth r hf).fderiv_right (by norm_num)
  have hdf₁ := (((ContinuousLinearMap.apply ℝ (Array E n) w.1).differentiableAt.comp x
    ((h1.differentiable one_ne_zero (ψ x).1).comp x hd.fst))).hasFDerivAt
  have hdf₂ := (((ContinuousLinearMap.apply ℝ (E×E) w.2).differentiableAt.comp x
    ((h2.differentiable one_ne_zero (ψ x).2).comp x hd.snd))).hasFDerivAt
  exact (hdf₁.prodMk hdf₂).fderiv

#print axioms first_pair
#print axioms probed_pair
end
end ColdStartV13.VisitStackMixedBlockJet
