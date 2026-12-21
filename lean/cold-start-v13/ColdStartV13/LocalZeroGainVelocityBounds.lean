import ColdStartV13.LocalZeroGainClock

/-! Uniform finite-table bounds for the real zero-gain velocity.
The rows depend on clock time but not on the solved force data. -/
open private ColdStartV13.LocalZeroGainClock.zeroRowW_smooth ColdStartV13.LocalZeroGainClock.zeroRowG_smooth from ColdStartV13.LocalZeroGainClock
namespace ColdStartV13.LocalZeroGainVelocityBounds
open Set
open ColdStartV13.LocalZeroGainBlock ColdStartV13.ClockDefectDerivative
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame ColdStartV13.VisitGrid ColdStartV13.ImplicitRowMap
open scoped ContDiff NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : ℕ} {q L r : ℝ}

/-- The two readouts of the one original cube, with the force values
entered only once. -/
def readout (p : ℕ) (q L r u : ℝ) : (Cube p→E)→L[ℝ](E×E) :=
  (∑ j : Cube p, zeroRowW p q L r u j •
    (ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Cube p => E) j)) +
  (∑ j : Cube p, zeroRowG p u j •
    (ContinuousLinearMap.inr ℝ E E).comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Cube p => E) j))

omit [CompleteSpace E] in
theorem readout_smooth : ContDiff ℝ 2 (fun u => readout (E:=E) p q L r u) := by
  let : IsBoundedSMul ℝ ((Cube p→E)→L[ℝ](E×E)) := IsBoundedSMul.of_norm_smul_le
    (fun c A => ContinuousLinearMap.opNorm_smul_le c A)
  exact (ContDiff.sum fun j _ => (ColdStartV13.LocalZeroGainClock.zeroRowW_smooth p q L r j).smul_const _).add
    (ContDiff.sum fun j _ => (ColdStartV13.LocalZeroGainClock.zeroRowG_smooth p j).smul_const _)

omit [CompleteSpace E] in
theorem readout_eq (u : ℝ) (Q : Cube p→E) :
    readout p q L r u Q = (∑ j, zeroRowW p q L r u j • Q j,∑ j, zeroRowG p u j • Q j) := by
  unfold readout
  apply Prod.ext
  · simp [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.proj_apply,Prod.fst_sum]
  · simp [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.proj_apply,Prod.snd_sum]

theorem forceTensor_fibre_lipschitz (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1) (x : E) :
    let k := F.lip*((1-F.lip*F.localBound)⁻¹*3)
    LipschitzWith k (fun z : E×E => fun j => actualForce F hr hr1 (x,z) j) := by
  intro k
  apply pi_lipschitz
  intro j
  simpa [k,Function.comp_def] using
    (actualForce_lipschitz F hr hr1 j).comp ((LipschitzWith.const x).prodMk LipschitzWith.id)

theorem velocity_readout (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1) (x : E)
    (hF : ∀ t : ℝ, 0<t → t≤1 → ContDiff ℝ 2 (F.force t)) (u : ℝ) (z : E×E) :
    velocity (fun y : ℝ×(E×E) => phi0 F hr hr1 y.1 (x,y.2)) (u,z) =
      deriv (fun t => readout (E:=E) p q L r t) u (fun j => actualForce F hr hr1 (x,z) j) := by
  let T := fun y : ℝ×(E×E) => phi0 F hr hr1 y.1 (x,y.2)
  let Q := fun j => actualForce F hr hr1 (x,z) j
  have h : ∀ t, T (t,z) = z + readout p q L r t Q := by
    intro t
    rw [readout_eq]
    exact phi0_eq F hr hr1 t (x,z)
  have hT := (ColdStartV13.LocalZeroGainClock.phi0_clock_contDiff F hr hr1 hF x).differentiable
    (by norm_num) (u,z)
  have hCurve : HasDerivAt (fun t : ℝ => (t,z)) (1,0) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u z)
  have hTv := hT.hasFDerivAt.comp_hasDerivAt u hCurve
  have hR := (readout_smooth (p:=p) (q:=q) (L:=L) (r:=r) (E:=E)).differentiable (by norm_num) u
  let e := ContinuousLinearMap.apply ℝ (E×E) Q
  have hR' := (e.hasFDerivAt.comp_hasDerivAt u hR.hasDerivAt).const_add z
  exact hTv.unique (hR'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => h t))

set_option maxHeartbeats 800000 in
theorem velocity_uniform_bounds (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1) (x : E)
    (hF : ∀ t : ℝ, 0<t → t≤1 → ContDiff ℝ 2 (F.force t)) :
    let T := fun y : ℝ×(E×E) => phi0 F hr hr1 y.1 (x,y.2)
    ∃ (B : ℝ), 0≤B ∧ ∀ u ∈ Icc (0:ℝ) 1, ∀ z : E×E,
      ‖velocity T (u,z)‖ ≤ B*(1+‖z‖) ∧
      ‖fderiv ℝ (fun z => velocity T (u,z)) z‖ ≤ B := by
  intro T
  let Q := fun z : E×E => fun j => actualForce F hr hr1 (x,z) j
  let A := fun t : ℝ => deriv (fun t => readout (E:=E) p q L r t) t
  let k := F.lip*((1-F.lip*F.localBound)⁻¹*3)
  have hQ : LipschitzWith k Q := forceTensor_fibre_lipschitz F hr hr1 x
  have hA : Continuous A := (readout_smooth (p:=p) (q:=q) (L:=L) (r:=r) (E:=E)).continuous_deriv
    (by norm_num)
  have hAn : Continuous (fun t : ℝ => ‖A t‖) := by
    change Continuous ((fun a : (Cube p→E)→L[ℝ](E×E) => ‖a‖) ∘ A)
    exact Continuous.comp (show Continuous (fun a : (Cube p→E)→L[ℝ](E×E) => ‖a‖) from @continuous_norm _ ContinuousLinearMap.toSeminormedAddCommGroup.toSeminormedAddGroup) hA
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).bddAbove_image hAn.continuousOn
  have hA' (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : ‖A u‖≤max 0 D :=
    (hD (mem_image_of_mem _ hu)).trans (le_max_right _ _)
  let D' : NNReal := ⟨max 0 D,le_max_left _ _⟩
  let B : ℝ := (D':ℝ)*(‖Q 0‖+(k:ℝ))
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B,hB,fun u hu z => ?_⟩
  have he : (fun z => velocity T (u,z)) = (A u) ∘ Q :=
    funext (fun y => velocity_readout F hr hr1 x hF u y)
  have hLip : LipschitzWith (D'*k) (fun z => velocity T (u,z)) := by
    rw [he]
    exact (ContinuousLinearMap.lipschitzWith_of_opNorm_le (K:=D') (hA' u hu)).comp hQ
  have hQ' : ‖Q z‖ ≤ ‖Q 0‖+(k:ℝ)*‖z‖ := by
    have h := hQ.norm_sub_le z 0
    rw [sub_zero] at h
    exact (norm_le_norm_sub_add _ _).trans (by linarith)
  refine ⟨?_,?_⟩
  · change ‖(fun z => velocity T (u,z)) z‖ ≤ _
    rw [he]
    calc
      _ ≤ ‖A u‖*‖Q z‖ := (A u).le_opNorm _
      _ ≤ (D':ℝ)*(‖Q 0‖+(k:ℝ)*‖z‖) := mul_le_mul (hA' u hu) hQ' (norm_nonneg _) D'.coe_nonneg
      _ ≤ B*(1+‖z‖) := by
        unfold B
        nlinarith [mul_nonneg (mul_nonneg D'.coe_nonneg (norm_nonneg (Q 0))) (norm_nonneg z),
          mul_nonneg D'.coe_nonneg k.coe_nonneg]
  · have hBv : (D':ℝ)*(k:ℝ) ≤ B :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg (Q 0))) D'.coe_nonneg
    by_cases hd : DifferentiableAt ℝ (fun z => velocity T (u,z)) z
    · exact (hd.hasFDerivAt.le_of_lipschitz hLip).trans hBv
    · rw [fderiv_zero_of_not_differentiableAt hd,ContinuousLinearMap.opNorm_zero]
      exact hB

end
end ColdStartV13.LocalZeroGainVelocityBounds
