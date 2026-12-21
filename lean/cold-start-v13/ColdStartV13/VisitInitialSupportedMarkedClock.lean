import ColdStartV13.VisitInitialMarkedClock
import ColdStartV13.VisitInitialFejerSupport
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet

namespace ColdStartV13.VisitInitialSupportedMarkedClock
open ColdStartV13.VisitInitialMarkedClock ColdStartV13.VisitInitialFejerSupport
open Set Finset MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitLocalAugmentedClockRows ColdStartV13.VisitLocalMomentumTableEnergy
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitLocalOutputTableEnergy ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.VisitLocalPositionClockEnergy
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowTensorPadding
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowTaylor
open ColdStartV13.RegSpaceFiniteRows ColdStartV13.V13PosteriorForce
open ColdStartV13.CumulantMajorant ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.Quadrature ColdStartV13.QuadratureFit ColdStartV13.QuadratureFitTransfer ColdStartV13.QuadratureError
open ColdStartV13.VisitController
open scoped ContDiff InnerProduct NNReal

noncomputable section


set_option maxHeartbeats 1300000 in
theorem scheduled_initial_supported_jets {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (weights : Bool→Clock (s*B)→ℝ)
    (hweights : ∀ b,∑ j,|weights b j|≤rowBound (s*B) (Precision.q B K))
    (hwzero : ∀ b j, j∉activeRoots (s*B) → weights b j=0)
    (Z : VisitInitialMarkedClock.Joint (Fin d)) (out : Bool) {n : ℕ} (hn : 0<n) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := radius₀ p
    let Ψ := Y F weights
    let H := fun w => ∑ j ∈ activeRoots p,smoothHessian μ (R (.inl j)) (Ψ Z (.inl j))
      (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    let s₀ := (1/2:ℝ)
    ContDiff ℝ ω Ψ ∧ a*rowBound p q*(16:ℝ)^n*s₀/s₀^n ∈ budgetSet
      (fun b=>padTensor (rowEmbedding out n)
        (mixedCoeff (jet (fun v=>Ψ v (.inr b)) Z n)))
      (fun _ w=>Real.sqrt (blockReference (fun w=>H w/a) w)) := by
  intro p a q F μ R Ψ H s₀
  have ha : 0<a := Precision.a_pos (by omega)
  let a₀ : NNReal := ⟨a,ha.le⟩
  let V₀ := V (Fin d)
  let f := scaledPotential U a
  let M := A p weights
  let β := η p
  let z := fun _ : Rows p => (0:V₀)
  have hForce : F.force=fun t=>meanForce μ f t := by
    unfold F ScheduledComparisonLaw.posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hB hK hdy hCut = hData
    rcases hData with ⟨hp,hq,hQ,hL,hα,hM,hcon⟩
    rfl
  have hs₀ : 0<s₀ := by norm_num [s₀]
  have hR₀ (i : Rows p) : s₀≤R i := radius₀_floor i
  have hR₁ (i : Rows p) : R i≤1 := by
    cases i with
    | inl i => exact (rootRadius_bounds p i).2
    | inr _ => exact le_rfl
  have hFc : ContDiff ℝ 1 f := hU.comp (contDiff_id.const_smul (Real.sqrt a))
  have hgrad := GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a₀
  have hZ := scaled_integrable ha (gibbs_integrable_of_mode
    (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hf (i : Rows p) : F.force (R i)=posteriorForce f (R i) := by
    rw [hForce]
    funext w
    exact meanForce_eq_gradient_smoothed hFc hgrad hZ (hs₀.trans_le (hR₀ i)) w
  have hAn (i : Rows p) : ContDiff ℝ ω (F.force (R i)) := by
    rw [hf i]
    have hL' : LipschitzWith a₀ (fderiv ℝ f) :=
      ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz (hU.differentiable one_ne_zero) a₀ hLip
    exact ColdStartV13.RegSpaceForceIdentity.posteriorForce_contDiff f (show 0<a₀ from ha)
      hFc hL' hZ (hs₀.trans_le (hR₀ i))
  have hYbase (j : Clock p) : ContDiff ℝ ω (fun v : VisitInitialMarkedClock.Joint (Fin d)=>Ψ v (.inl j)) := by
    have hAff : ContDiff ℝ ω (fun v : VisitInitialMarkedClock.Joint (Fin d)=>rootRight p (projectBlock false v) (projectBlock true v)) := by
      apply contDiff_pi.mpr
      intro k
      exact (projectBlock (ι:=Fin d) false).contDiff.add ((projectBlock (ι:=Fin d) true).contDiff.const_smul _)
    have hS := ImplicitRowMap.solve_contDiff (rootMatrix p)
      (fun j=>F.force (R (.inl j))) F.root_force_lip (fun j=>hAn (.inl j))
      (by simp) F.root_row F.root_contract
    exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Clock p=>V₀) j).contDiff.comp (hS.comp hAff)
  have hY : ContDiff ℝ ω Ψ := by
    apply contDiff_pi.mpr
    intro i
    cases i with
    | inl i => exact hYbase i
    | inr b =>
      change ContDiff ℝ ω (fun v : VisitInitialMarkedClock.Joint (Fin d)=>∑ j, weights b j • F.force (R (.inl j)) (Ψ v (.inl j)))
      exact ContDiff.sum fun j _ => ((hAn (.inl j)).comp (hYbase j)).const_smul _
  have he (v : VisitInitialMarkedClock.Joint (Fin d)) (i : Rows p) :
      Ψ v i-affineRead (β i) (z i) v=∑ j,M i j • posteriorForce f (R j) (Ψ v j) := by
    simp only [← hf]
    exact actual_row F weights v i
  have hBound (i : Rows p) : ∑ j,|M i j|≤rowBound p q := by
    rw [Fintype.sum_sum_type]
    simp only [M,A_new_zero,abs_zero,Finset.sum_const_zero,add_zero]
    cases i with
    | inl i =>
      have hp := (scheduled_row_inputs hB hK hdy hCut).1
      exact rootMatrix_row_bound hp F.q_pos (by nlinarith [F.q_ceil]) i
    | inr b => exact hweights b
  have hLow (j : Clock p) (w : V₀) :
      a/(κ+a)*‖w‖^2≤smoothHessian μ (R (.inl j)) (Ψ Z (.inl j)) w w :=
    ((v13_normalized_posterior_curvature hk ha (hs₀.trans_le (hR₀ (.inl j))) (hR₁ (.inl j)) hsc
      (hU.differentiable one_ne_zero) hLip x₀ hmode).2.1 _ _).1
  have hPos (j : Clock p) (w : V₀) : 0≤smoothHessian μ (R (.inl j)) (Ψ Z (.inl j)) w w :=
    (show 0≤a/(κ+a)*‖w‖^2 by positivity).trans (hLow j w)
  have hH (w : Fin d→ℝ) : 0≤H w := Finset.sum_nonneg fun j _=>hPos j _
  have hp' : 1≤p := (scheduled_row_inputs hB hK hdy hCut).1
  have hInactive (i : Rows p) (j : Clock p) (hj : j∉activeRoots p) :
      M i (.inl j)=0 := by
    cases i with
    | inl i => exact root_matrix_zero_outside hp' i j hj
    | inr b => exact hwzero b j hj
  have hHyp (i : Rows p) (w : Fin d→ℝ) :
      ∑ j, |M i j| * observationHessian f (R j) (Ψ Z j) (WithLp.toLp 2 w)≤rowBound p q*H w := by
    rw [Fintype.sum_sum_type]
    simp only [M,A_new_zero,abs_zero,zero_mul,Finset.sum_const_zero,add_zero]
    have hdom (j : Clock p) (hj : j∈activeRoots p) :
        observationHessian f (R (.inl j)) (Ψ Z (.inl j)) (WithLp.toLp 2 w)≤H w :=
      Finset.single_le_sum (fun k _ => hPos k _) hj
    change (∑ j : Clock p, |M i (.inl j)| * observationHessian f (R (.inl j))
      (Ψ Z (.inl j)) (WithLp.toLp 2 w)) ≤ rowBound p q*H w
    calc
      _ ≤ ∑ j : Clock p, |M i (.inl j)| *H w := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j∈activeRoots p
        · exact mul_le_mul_of_nonneg_left (hdom j hj) (abs_nonneg _)
        · rw [hInactive i j hj,abs_zero,zero_mul,zero_mul]
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        have hFull := hBound i
        rw [Fintype.sum_sum_type] at hFull
        simp only [M,A_new_zero,abs_zero,Finset.sum_const_zero,add_zero] at hFull
        exact mul_le_mul_of_nonneg_right hFull (hH w)
  let m := Real.sqrt ((κ+a)⁻¹)
  have hm : 0<m := Real.sqrt_pos.mpr (by positivity)
  have hCoerc (w : Bool×Fin d→ℝ) : m*Real.sqrt (energy w)≤
      Real.sqrt (blockReference (fun v=>H v/(a:ℝ)) w) := by
    have henergy (v : Fin d→ℝ) : ‖(WithLp.toLp 2 v : V₀)‖^2=energy v := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [energy,Real.norm_eq_abs,sq_abs]
    let j₀ : Clock p := firstRoot p
    have hj₀ : j₀∈activeRoots p := (mem_activeRoots j₀).2 (firstRoot_interior hp')
    have h₁ (v : Fin d→ℝ) : (κ+a)⁻¹*energy v ≤ H v/a := by
      apply (le_div_iff₀ ha).mpr
      rw [← henergy]
      have hh := (hLow j₀ (WithLp.toLp 2 v)).trans
        (Finset.single_le_sum (fun k _=>hPos k (WithLp.toLp 2 v)) hj₀)
      exact (show _=a/(κ+a)*‖(WithLp.toLp 2 v : V₀)‖^2 by rw [div_eq_mul_inv]; ring).le.trans hh
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt (show 0≤(κ+a)⁻¹ by positivity),
      Real.sq_sqrt (blockReference_nonneg _ (fun v=>div_nonneg (hH v) ha.le) _)]
    change _≤∑ j,H (fun i=>w (j,i))/a
    have he : energy w=∑ j,energy (fun i=>w (j,i)) := by simp [energy,Fintype.sum_prod_type]
    rw [Real.sq_sqrt (energy_nonneg w),he,Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _=>h₁ _
  have hSmall := LocalZeroGainCoordinates.scheduled_local_residual_constant hB hK hdy hCut
  have h := finite_actual_posterior_rows hk (show 0<a₀ from ha) hsc
    (hU.differentiable one_ne_zero) hLip x₀ hmode out M Ψ β z hY Z
    (show 0≤rowBound p q by unfold rowBound; positivity) hSmall hs₀ (by norm_num : (0:ℝ)<2)
    R hR₀ he hBound η_norm H hH hHyp hm hCoerc hn
  have h0 (b : Bool) (v : VisitInitialMarkedClock.Joint (Fin d)) : affineRead (β (.inr b)) (z (.inr b)) v=0 := by
    simp [β,z,affineRead,scalarRead,η]
  rw [show (8:ℝ)*2=16 by norm_num] at h
  refine ⟨hY,h.1,?_⟩
  intro b
  have he' : (fun v=>Ψ v (.inr b)-affineRead (β (.inr b)) (z (.inr b)) v)=(fun v=>Ψ v (.inr b)) := by
    funext v
    rw [h0,sub_zero]
  have h' := h.2 (.inr b)
  dsimp only at h'
  rw [he'] at h'
  exact h'

end
end ColdStartV13.VisitInitialSupportedMarkedClock
#print axioms ColdStartV13.VisitInitialSupportedMarkedClock.scheduled_initial_supported_jets
