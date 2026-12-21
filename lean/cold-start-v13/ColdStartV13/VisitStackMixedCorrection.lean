import ColdStartV13.VisitStackArrayScale
import ColdStartV13.VisitStackMixedScale
import ColdStartV13.VisitStackRoutedSmall

namespace ColdStartV13.VisitStackMixedCorrection
open ContinuousLinearMap
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackMixedScale ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackProgramRegularity
open scoped ContDiff NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Primitive correction in physical output units but read from the
same scaled chronological row inputs as the observed stack. -/
def primitive : {n : ℕ}→Radii n→Program E n→Reads E n→Array E n
  | _, .root, .root _ f => fun z=>f z-z.2
  | _, .append R r _, .block P _ _ f => fun z=>
      (primitive R P z.1,f (z.2.1,r⁻¹ • z.2.2)-r⁻¹ • z.2.2)

theorem primitive_scale_exact {n : ℕ} (R : Radii n) (P : Program E n) (z : Reads E n) :
    forward R (primitive R P z)=readCorrection (scaled R P) z := by
  induction R with
  | root =>
    cases P
    rfl
  | append R r hr ih =>
    cases P with
    | block P a b f =>
      change (forward R (primitive R P z.1),r • (f (z.2.1,r⁻¹ • z.2.2)-r⁻¹ • z.2.2)) =
        (readCorrection (scaled R P) z.1,r • f (z.2.1,r⁻¹ • z.2.2)-z.2.2)
      rw [ih,smul_sub,smul_inv_smul₀ hr.ne']

theorem primitive_lip {n : ℕ} (R : Radii n) (P : Program E n) {B : NNReal}
    (h : mixedBlocks B R P) : LipschitzWith B (primitive R P) := by
  induction R with
  | root =>
    cases P with
    | root a f =>
      change LipschitzWith B (fun z : E×E=>f z-z.2) at h
      exact h
  | @append n R r hr ih =>
    cases P with
    | block P a b f =>
      obtain ⟨hP,hf⟩ := h
      change LipschitzWith B (fun z : Reads E n×(E×(E×E))=>
        (primitive R P z.1,f (z.2.1,r⁻¹ • z.2.2)-r⁻¹ • z.2.2))
      simpa only [Function.comp_apply,mul_one,max_self] using
        ((ih P hP).comp (LipschitzWith.prod_fst (α:=Reads E n) (β:=E×(E×E)))).prodMk
          (hf.comp (LipschitzWith.prod_snd (α:=Reads E n) (β:=E×(E×E))))

theorem primitive_reg {n : ℕ} (R : Radii n) (P : Program E n)
    {k : Reg} (h : smooth k P) : ContDiff ℝ k (primitive R P) := by
  induction R with
  | root =>
    cases P with
    | root a f => exact h.sub contDiff_snd
  | @append n R r hr ih =>
    cases P with
    | block P a b f =>
      obtain ⟨hP,hf⟩ := h
      let S := Reads E n×(E×(E×E))
      let u : S→E×(E×E) := fun z=>(z.2.1,r⁻¹ • z.2.2)
      have hleft := (ih P hP).comp (contDiff_fst (E:=Reads E n) (F:=E×(E×E)) (𝕜:=ℝ) (n:=k))
      have hright := (contDiff_snd.comp contDiff_snd : ContDiff ℝ k (fun z : S=>z.2.2)).const_smul r⁻¹
      have hu : ContDiff ℝ k u := (contDiff_fst.comp contDiff_snd).prodMk hright
      exact hleft.prodMk ((hf.comp hu).sub hright)

theorem mixed_coupling_small {n : ℕ} (R : Radii n) (P : Program E n) {B : NNReal}
    (hR : unitRadii R) (hw : weightsOk (scaled R P)) (hb : mixedBlocks B R P)
    (cap : (B:ℝ)*(2+2*(n:ℝ))≤1/4) (z : Reads E n) :
    ‖(fderiv ℝ (primitive R P) z).comp ((Lb (scaled R P)).comp (forward R))‖≤1/4 := by
  have h := norm_fderiv_le_of_lipschitz (𝕜:=ℝ) (x₀:=z) (primitive_lip R P hb)
  have hd : ‖(Lb (scaled R P)).comp (forward R)‖≤2+2*(n:ℝ) := by
    have hF := forward_norm_le (E:=E) R hR
    have hL := (VisitStackRoutedSmall.routes_norm (scaled R P) hw).1
    calc
      _ ≤ ‖Lb (scaled R P)‖*‖forward (E:=E) R‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (2+2*(n:ℝ))*1 := mul_le_mul hL hF (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul h hd (norm_nonneg _) B.coe_nonneg).trans cap)

#print axioms primitive_scale_exact
#print axioms mixed_coupling_small
end
end ColdStartV13.VisitStackMixedCorrection
