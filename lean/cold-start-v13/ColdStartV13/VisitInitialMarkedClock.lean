import ColdStartV13.VisitLocalAugmentedReadoutJets
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet

namespace ColdStartV13.VisitInitialMarkedClock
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


variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {p : ℕ} {q L : ℝ}
abbrev Joint (ι : Type*) [Fintype ι] := V (Bool×ι)
abbrev Rows (p : ℕ) := Clock p ⊕ Bool
def η (p : ℕ) : Rows p→Bool→ℝ
  | .inl _, false => 1
  | .inl j, true => node ((2^p)^2) j/2
  | .inr _, _ => 0
def radius₀ (p : ℕ) : Rows p→ℝ
  | .inl j => rootRadius p j
  | .inr _ => 1
def A (p : ℕ) (w : Bool→Clock p→ℝ) : Rows p→Rows p→ℝ
  | .inl i,.inl j => rootMatrix p i j
  | .inr b,.inl j => w b j
  | _,.inr _ => 0
def Y (F : Frame p q L (V ι)) (w : Bool→Clock p→ℝ) (z : Joint ι) : Rows p→V ι :=
  let y := F.rootSolve (projectBlock false z) (projectBlock true z)
  fun i=>match i with
  | .inl j => y j
  | .inr b => ∑ j,w b j • F.force (rootRadius p j) (y j)

theorem A_new_zero (w : Bool→Clock p→ℝ) (i : Rows p) (b : Bool) : A p w i (.inr b)=0 := by cases i <;> rfl

omit [DecidableEq ι] in
theorem actual_row (F : Frame p q L (V ι)) (w : Bool→Clock p→ℝ) (z : Joint ι) (i : Rows p) :
    Y F w z i-affineRead (η p i) 0 z =∑ j,A p w i j • F.force (radius₀ p j) (Y F w z j) := by
  rw [Fintype.sum_sum_type]
  simp only [A_new_zero,zero_smul,Finset.sum_const_zero,add_zero]
  cases i with
  | inl i =>
    have he : affineRead (η p (.inl i)) 0 z=rootRight p (projectBlock false z) (projectBlock true z) i := by
      simp [affineRead,scalarRead,η,rootRight,add_comm]
    rw [he]
    exact sub_eq_of_eq_add' (F.rootSolve_eq _ _ i)
  | inr b =>
    have he : affineRead (η p (.inr b)) (0:V ι) z=0 := by simp [affineRead,scalarRead,η]
    rw [he,sub_zero]
    rfl

theorem radius₀_floor (i : Rows p) : 1/2≤radius₀ p i := by
  cases i with
  | inr _ => norm_num [radius₀]
  | inl j =>
    have h := node_mem_unitInterval ((2^p)^2) j
    change 1/2≤Real.sqrt (1-(node ((2^p)^2) j/2)^2)
    apply Real.le_sqrt_of_sq_le
    nlinarith only [h.1,h.2,mul_nonneg h.1 (sub_nonneg.mpr h.2)]

theorem η_norm (i : Rows p) : energy (η p i)≤(2:ℝ)^2 := by
  cases i with
  | inr _ => norm_num [energy,η]
  | inl j =>
    have h := node_mem_unitInterval ((2^p)^2) j
    simp only [energy,Fintype.sum_bool,η]
    nlinarith only [h.1,h.2,mul_nonneg h.1 (sub_nonneg.mpr h.2)]

set_option maxHeartbeats 1300000 in
theorem scheduled_initial_read_rows_jets {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (weights : Bool→Clock (s*B)→ℝ)
    (hweights : ∀ b,∑ j,|weights b j|≤rowBound (s*B) (Precision.q B K))
    (Z : Joint (Fin d)) (out : Bool) {n : ℕ} (hn : 0<n) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := radius₀ p
    let Ψ := Y F weights
    let H := fun w => ∑ j : Clock p,smoothHessian μ (R (.inl j)) (Ψ Z (.inl j))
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
  have hYbase (j : Clock p) : ContDiff ℝ ω (fun v : Joint (Fin d)=>Ψ v (.inl j)) := by
    have hAff : ContDiff ℝ ω (fun v : Joint (Fin d)=>rootRight p (projectBlock false v) (projectBlock true v)) := by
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
      change ContDiff ℝ ω (fun v : Joint (Fin d)=>∑ j, weights b j • F.force (R (.inl j)) (Ψ v (.inl j)))
      exact ContDiff.sum fun j _ => ((hAn (.inl j)).comp (hYbase j)).const_smul _
  have he (v : Joint (Fin d)) (i : Rows p) :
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
  have hHyp (i : Rows p) (w : Fin d→ℝ) :
      ∑ j, |M i j| * observationHessian f (R j) (Ψ Z j) (WithLp.toLp 2 w)≤rowBound p q*H w := by
    rw [Fintype.sum_sum_type]
    simp only [M,A_new_zero,abs_zero,zero_mul,Finset.sum_const_zero,add_zero]
    have hdom (j : Clock p) : observationHessian f (R (.inl j)) (Ψ Z (.inl j)) (WithLp.toLp 2 w)≤H w :=
      Finset.single_le_sum (fun k _ => hPos k _) (Finset.mem_univ j)
    refine (Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hdom j) (abs_nonneg _))).trans ?_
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
    let j₀ : Clock p := 0
    have h₁ (v : Fin d→ℝ) : (κ+a)⁻¹*energy v ≤ H v/a := by
      apply (le_div_iff₀ ha).mpr
      rw [← henergy]
      have hh := (hLow j₀ (WithLp.toLp 2 v)).trans
        (Finset.single_le_sum (fun k _=>hPos k (WithLp.toLp 2 v)) (Finset.mem_univ j₀))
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
  have h0 (b : Bool) (v : Joint (Fin d)) : affineRead (β (.inr b)) (z (.inr b)) v=0 := by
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
end ColdStartV13.VisitInitialMarkedClock
#print axioms ColdStartV13.VisitInitialMarkedClock.scheduled_initial_read_rows_jets
