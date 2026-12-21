import ColdStartV13.VisitImpulseLocalInstantaneous

namespace ColdStartV13.VisitImpulseNativePullVelocityEnvelope
open ContinuousLinearMap
open scoped NNReal
noncomputable section
variable {Y B : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
local notation "Op" => B→L[ℝ]B

/-- Ordinary pulled velocity: only the genuine first derivative
budgets of J and W and the uniform true inverse bound are needed.
Both it and its derivative have linear growth. -/
theorem bound (J : Y→Op) (W : Y→B) (hJ : Differentiable ℝ J) (hW : Differentiable ℝ W)
    {j w : ℝ≥0} (hJlip : LipschitzWith j J) (hWlip : LipschitzWith w W)
    {N : ℝ} (hN : 0≤N) (hUnit : ∀ y,IsUnit (J y)) (hNorm : ∀ y,‖Ring.inverse (J y)‖≤N) :
    let V := fun y=>Ring.inverse (J y) (W y)
    let M := ‖W 0‖+(w:ℝ)
    let C := N*M+N^2*(j:ℝ)*M+N*(w:ℝ)
    ∀ y,‖V y‖≤C*(1+‖y‖) ∧ ‖fderiv ℝ V y‖≤C*(1+‖y‖) := by
  intro V M C y
  have hM : 0≤M := by unfold M; positivity
  have hWy : ‖W y‖≤M*(1+‖y‖) := by
    have hh := hWlip.norm_sub_le y 0
    rw [sub_zero] at hh
    calc
      _ = ‖(W y-W 0)+W 0‖ := by rw [sub_add_cancel]
      _ ≤ (w:ℝ)*‖y‖+‖W 0‖ := (norm_add_le _ _).trans (add_le_add hh le_rfl)
      _ ≤ _ := by dsimp only [M]; nlinarith only [mul_nonneg (norm_nonneg (W 0)) (norm_nonneg y),w.coe_nonneg]
  let T := Ring.inverse (J y)
  have hT : ‖T‖≤N := hNorm y
  have hj₀ : 0≤N^2*(j:ℝ)*M := by positivity
  have hw₀ : 0≤N*(w:ℝ) := by positivity
  have hC₁ : N*M≤C := by unfold C; linarith only [hj₀,hw₀]
  have hC₂ : N^2*(j:ℝ)*M+N*(w:ℝ)≤C := by unfold C; linarith only [mul_nonneg hN hM]
  constructor
  · change ‖T (W y)‖≤_
    calc
      _≤‖T‖*‖W y‖:=T.le_opNorm _
      _≤N*(M*(1+‖y‖)):=mul_le_mul hT hWy (norm_nonneg _) hN
      _=(N*M)*(1+‖y‖):=by ring
      _≤_:=mul_le_mul_of_nonneg_right hC₁ (by positivity)
  obtain ⟨A,hA⟩ := hUnit y
  have hTA : (↑(A⁻¹) : Op)=T := by unfold T; rw [←hA,Ring.inverse_unit]
  have hIn := hasFDerivAt_ringInverse (𝕜:=ℝ) A
  rw [hA] at hIn
  have hDV := ((hIn.comp y (hJ y).hasFDerivAt).clm_apply (hW y).hasFDerivAt).fderiv
  have hp (u : Y) : fderiv ℝ V y u =
      (-(T*fderiv ℝ J y u*T)) (W y)+T (fderiv ℝ W y u) := by
    change fderiv ℝ (fun y=>((Ring.inverse ∘ J) y) (W y)) y u=_
    rw [hDV]
    simp only [add_apply,flip_apply,comp_apply,neg_apply,
      mulLeftRight_apply,hTA,T,Function.comp_apply]
    rw [add_comm]
  have hJd := (hJ y).hasFDerivAt.le_of_lipschitz hJlip
  have hWd := (hW y).hasFDerivAt.le_of_lipschitz hWlip
  refine ContinuousLinearMap.opNorm_le_bound _ (by
    exact mul_nonneg ((mul_nonneg hN hM).trans hC₁) (by positivity)) (fun u=>?_ )
  rw [hp]
  have hB : ‖fderiv ℝ J y u‖≤(j:ℝ)*‖u‖ :=
    ((fderiv ℝ J y).le_opNorm u).trans (mul_le_mul_of_nonneg_right hJd (norm_nonneg _))
  have hWu : ‖fderiv ℝ W y u‖≤(w:ℝ)*‖u‖ :=
    ((fderiv ℝ W y).le_opNorm u).trans (mul_le_mul_of_nonneg_right hWd (norm_nonneg _))
  have hP : ‖T*fderiv ℝ J y u*T‖≤N^2*((j:ℝ)*‖u‖) := by
    calc
      _≤‖T*fderiv ℝ J y u‖*‖T‖:=norm_mul_le _ _
      _≤(‖T‖*‖fderiv ℝ J y u‖)*‖T‖:=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _≤(N*((j:ℝ)*‖u‖))*N:=
        mul_le_mul (mul_le_mul hT hB (norm_nonneg _) hN) hT (norm_nonneg _) (by positivity)
      _=_:=by ring
  have hL : ‖(-(T*fderiv ℝ J y u*T)) (W y)‖≤
      (N^2*(j:ℝ)*M)*(1+‖y‖)*‖u‖ := by
    calc
      _≤‖-(T*fderiv ℝ J y u*T)‖*‖W y‖:=ContinuousLinearMap.le_opNorm _ _
      _≤(N^2*((j:ℝ)*‖u‖))*(M*(1+‖y‖)):=by
        rw [norm_neg]
        exact mul_le_mul hP hWy (norm_nonneg _) (by positivity)
      _=_:=by ring
  have hR : ‖T (fderiv ℝ W y u)‖≤(N*(w:ℝ))*(1+‖y‖)*‖u‖ := by
    calc
      _≤‖T‖*‖fderiv ℝ W y u‖:=T.le_opNorm _
      _≤N*((w:ℝ)*‖u‖):=mul_le_mul hT hWu (norm_nonneg _) hN
      _=N*(w:ℝ)*‖u‖:=by ring
      _≤_:=mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg y])) (norm_nonneg _)
  calc
    _≤‖(-(T*fderiv ℝ J y u*T)) (W y)‖+‖T (fderiv ℝ W y u)‖:=norm_add_le _ _
    _≤((N^2*(j:ℝ)*M)*(1+‖y‖)*‖u‖)+((N*(w:ℝ))*(1+‖y‖)*‖u‖):=add_le_add hL hR
    _=(N^2*(j:ℝ)*M+N*(w:ℝ))*(1+‖y‖)*‖u‖:=by ring
    _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂ (by positivity)) (norm_nonneg _)

end
end ColdStartV13.VisitImpulseNativePullVelocityEnvelope
#print axioms ColdStartV13.VisitImpulseNativePullVelocityEnvelope.bound
