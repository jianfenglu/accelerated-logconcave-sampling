import ColdStartV13.GainTriangularC1
import ColdStartV13.GainActualForwardClock

/-! Uniform linear growth of the exact, jointly differentiable scalar
skew field including the external center in the norm. -/
namespace ColdStartV13.GainSkewUniform

open ColdStartV13.GainTriangularC1 ColdStartV13.GainSkewScalar
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GaussianConvolution
open Set MeasureTheory
open scoped NNReal

open private trajectories_gronwall reverse_trajectory reverseTime reverseTime_mem from ColdStartV13.GainGlobal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem uniform_fiber_inverse (v : E→ℝ→E→E) {s : ℝ} (hs : 0<s) (K : NNReal)
    (hL : ∀ x t, t∈Icc 0 s → LipschitzWith K (v x t))
    (A : E×E→ℝ→E)
    (hA : ∀ p, A p 0=p.2 ∧ ∀ t ∈ Icc 0 s,
      HasDerivWithinAt (A p) (v p.1 t (A p t)) (Icc 0 s) t)
    (φ : E→E≃E) (hφ : ∀ x w, φ x w=A (x,w) s) :
    ∀ x, LipschitzWith ⟨Real.exp ((K:ℝ)*s),(Real.exp_pos _).le⟩ (φ x).symm := by
  intro x
  refine LipschitzWith.of_dist_le_mul fun w z => ?_
  let vRev := fun t y => -v x (reverseTime 0 s t) y
  have hR (t : ℝ) (ht : t∈Icc (0:ℝ) s) : LipschitzWith K (vRev t) := by
    refine LipschitzWith.of_dist_le_mul fun b c => ?_
    exact (dist_neg_neg _ _).trans_le ((hL x _ (reverseTime_mem ht)).dist_le_mul b c)
  let w' := (φ x).symm w
  let z' := (φ x).symm z
  let aW := A (x,w') ∘ reverseTime 0 s
  let aZ := A (x,z') ∘ reverseTime 0 s
  have hW (t : ℝ) (ht : t∈Icc (0:ℝ) s) :
      HasDerivWithinAt aW (vRev t (aW t)) (Icc 0 s) t :=
    reverse_trajectory (v x) (A (x,w')) (hA (x,w')).2 t ht
  have hZ (t : ℝ) (ht : t∈Icc (0:ℝ) s) :
      HasDerivWithinAt aZ (vRev t (aZ t)) (Icc 0 s) t :=
    reverse_trajectory (v x) (A (x,z')) (hA (x,z')).2 t ht
  have hh := trajectories_gronwall hR hW hZ s (right_mem_Icc.mpr hs.le)
  have hs0 : reverseTime 0 s s=0 := by simp [reverseTime]
  have h0s : reverseTime 0 s 0=s := by simp [reverseTime]
  have hWa : aW 0=w := by
    dsimp only [aW,Function.comp_apply]
    rw [h0s,← hφ,(φ x).apply_symm_apply]
  have hZa : aZ 0=z := by
    dsimp only [aZ,Function.comp_apply]
    rw [h0s,← hφ,(φ x).apply_symm_apply]
  have hWb : aW s=w' := by simp [aW,hs0,(hA (x,w')).1]
  have hZb : aZ s=z' := by simp [aZ,hs0,(hA (x,z')).1]
  rw [hWa,hZa,hWb,hZb,sub_zero,mul_comm] at hh
  exact hh

omit [MeasurableSpace E] [BorelSpace E] in
theorem skew_linear_growth (φ : E→E≃E)
    (K L : NNReal) (hLip : LipschitzWith K (fun y : E×E => φ y.1 y.2))
    (hInv : ∀ x, LipschitzWith L (φ x).symm)
    (hA : ContDiff ℝ 2 (fun y : E×E => φ y.1 y.2))
    (hDiff : ∀ x, Differentiable ℝ (φ x).symm)
    (S : E×E→E) (J : NNReal) (hS : LipschitzWith J S) (δ : ℝ) :
    ∃ C B : NNReal, ∀ y : E×(E×E),
      ‖δ • (jointM φ (y.1,y.2.1) y.2.2,-S (y.1,y.2.1))‖ ≤ (C:ℝ)*‖y‖+B := by
  let aδ : NNReal := ⟨|δ|,abs_nonneg _⟩
  let C : NNReal := aδ*(L*K+J)
  let B : NNReal := aδ*‖S 0‖₊
  refine ⟨C,B,?_⟩
  intro y
  have hMx (x w : E) : ‖jointM φ (x,w)‖ ≤ (L:ℝ)*K := by
    have hφ : LipschitzWith K (fun b => φ b w) := by
      simpa only [mul_one,Function.comp_def] using (hLip.comp (LipschitzWith.prodMk_right w))
    rw [jointM_eq_scalar φ hA hDiff,norm_neg]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      (norm_fderiv_le_of_lipschitz ℝ (hInv x)) (norm_fderiv_le_of_lipschitz ℝ hφ)
      (norm_nonneg _) L.coe_nonneg)
  have hPro : ‖(y.1,y.2.1)‖ ≤ ‖y‖ := by
    rw [Prod.norm_def]
    exact max_le (norm_fst_le y) ((norm_fst_le y.2).trans (norm_snd_le y))
  have hM : ‖jointM φ (y.1,y.2.1) y.2.2‖ ≤ (L:ℝ)*K*‖y‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hMx _ _)
      ((norm_snd_le y.2).trans (norm_snd_le y)) (norm_nonneg _) (by positivity))
  have hSJ : ‖S (y.1,y.2.1)‖ ≤ (J:ℝ)*‖y‖+‖S 0‖ := by
    have hw := hS.norm_sub_le (y.1,y.2.1) 0
    rw [sub_zero] at hw
    exact (norm_le_norm_sub_add _ _).trans (add_le_add
      (hw.trans (mul_le_mul_of_nonneg_left hPro J.coe_nonneg)) le_rfl)
  rw [norm_smul,Real.norm_eq_abs,Prod.norm_def,norm_neg]
  have he : (C:ℝ)*‖y‖+B = |δ| * (((L:ℝ)*K+J)*‖y‖+‖S 0‖) := by
    change (|δ| * (((L:ℝ)*K+J)))*‖y‖ + |δ| * ‖S 0‖ = _
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply max_le
  · exact hM.trans (by nlinarith [mul_nonneg J.coe_nonneg (norm_nonneg y),norm_nonneg (S 0)])
  · exact hSJ.trans (by nlinarith [mul_nonneg (mul_nonneg L.coe_nonneg K.coe_nonneg) (norm_nonneg y)])

end
end ColdStartV13.GainSkewUniform
