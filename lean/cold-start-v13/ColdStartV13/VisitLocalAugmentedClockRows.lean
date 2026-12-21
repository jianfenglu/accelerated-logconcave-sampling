import ColdStartV13.RegSpaceFiniteRows
import ColdStartV13.VisitLocalLagTableEnergy
import ColdStartV13.VisitTerminalForceRMS
import Mathlib.Data.Fintype.Option

/-! The signed W/G corrections are two unreferenced rows of the real
finite comparison table. This lets the actual posterior weighted row
theorem supply their higher tests without rebuilding tensor composition. -/
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet

namespace ColdStartV13.VisitLocalAugmentedClockRows
open Set Finset MeasureTheory InnerProductSpace ContinuousLinearMap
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
open ColdStartV13.ImplicitRowStarCML
open scoped ContDiff InnerProduct NNReal

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {p : ℕ} {q L r : ℝ}
abbrev ClockRows (p : ℕ) := Cube p ⊕ Bool
abbrev Joint (ι : Type*) [Fintype ι] := V (Option Bool×ι)

def clockWeight (terminal side : Bool) (p : ℕ) (q L r u : ℝ) : Cube p→ℝ :=
  if side then zeroRowG p u
  else if terminal then thetaW p r (1/2) (q^2) L u 1 (1/2) else zeroRowW p q L r u

def clockMatrix (terminal : Bool) (p : ℕ) (q L r u : ℝ) :
    ClockRows p→ClockRows p→ℝ := fun i j =>
  match i,j with
  | .inl i, .inl j => localMatrix p q L r i j
  | .inr b, .inl j => clockWeight terminal b p q L r u j
  | _, .inr _ => 0

def affineBlocks (p : ℕ) (q L r : ℝ) : ClockRows p→Option Bool→ℝ
  | .inl _, none => r
  | .inl j, some false => r*tAt p (q^2) j
  | .inl j, some true => r*θAt p (q^2) L j
  | .inr _, _ => 0

def affineOffset (x : V ι) : ClockRows p→ V ι
  | .inl _ => x
  | .inr _ => 0

def physicalClockRows (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (u : ℝ) (v : Joint ι) : ClockRows p→V ι :=
  let X := x+r • projectBlock none v
  let W := projectBlock (some false) v
  let G := projectBlock (some true) v
  let Y := F.localSolve r hr hr1 X W G
  fun i=>match i with
    | .inl j => Y j
    | .inr b => ∑ j,clockWeight terminal b p q L r u j • F.force (r*scale p (q^2) L j) (Y j)

def physicalClockRadius (p : ℕ) (q L r : ℝ) : ClockRows p→ℝ
  | .inl j => r*scale p (q^2) L j
  | .inr _ => r

theorem clockMatrix_zero_new_columns (terminal : Bool) (p : ℕ) (q L r u : ℝ) (i : ClockRows p) (b : Bool) :
    clockMatrix terminal p q L r u i (.inr b)=0 := by cases i <;> rfl

omit [DecidableEq ι] in
theorem actual_augmented_clock_row_eq (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r)
    (hr1 : r≤1) (x : V ι) (u : ℝ) (v : Joint ι) (i : ClockRows p) :
    let Y := physicalClockRows terminal F hr hr1 x u
    Y v i-affineRead (affineBlocks p q L r i) (affineOffset x i) v =
      ∑ j,clockMatrix terminal p q L r u i j • F.force (physicalClockRadius p q L r j) (Y v j) := by
  intro Y
  let X := x+r • projectBlock none v
  let W := projectBlock (some false) v
  let G := projectBlock (some true) v
  rw [Fintype.sum_sum_type]
  simp only [clockMatrix_zero_new_columns,zero_smul,Finset.sum_const_zero,add_zero]
  cases i with
  | inl i =>
    have hRight : affineRead (affineBlocks p q L r (.inl i)) x v=localRight p q L r X W G i := by
      unfold affineRead scalarRead localRight X W G
      simp only [Fintype.sum_option,Fintype.sum_bool,affineBlocks,add_apply,smul_apply]
      abel
    have h := F.localSolve_eq r hr hr1 X W G i
    change F.localSolve r hr hr1 X W G i-affineRead (affineBlocks p q L r (.inl i)) x v=
      ∑ j,localMatrix p q L r i j • F.force (r*scale p (q^2) L j) (F.localSolve r hr hr1 X W G j)
    rw [hRight,h]
    exact add_sub_cancel_left _ _
  | inr b =>
    have hZ : affineRead (affineBlocks p q L r (.inr b)) (0:V ι) v=0 := by
      simp [affineRead,scalarRead,affineBlocks]
    rw [show affineOffset x (.inr b)=0 from rfl,hZ,sub_zero]
    rfl

omit [DecidableEq ι] in
theorem physicalClockRadius_lower (F : Frame p q L (V ι)) (hr : 0<r) (i : ClockRows p) :
    r*(q^2/2)≤physicalClockRadius p q L r i := by
  cases i with
  | inl j =>
    have hs := (geometry (p:=p) (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor j).radial_bounds.2.2.1
    exact mul_le_mul_of_nonneg_left hs hr.le
  | inr b =>
    change r*(q^2/2)≤r
    exact mul_le_of_le_one_right hr.le (by linarith [F.q_ceil])
    
omit [DecidableEq ι] in
theorem affineBlocks_norm (F : Frame p q L (V ι)) (hr : 0<r) (i : ClockRows p) :
    energy (affineBlocks p q L r i)≤(2*r)^2 := by
  cases i with
  | inr b => simp [energy,affineBlocks]; positivity
  | inl j =>
    have hg := geometry (p:=p) (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor j
    have ht : ‖r*tAt p (q^2) j‖≤r := by
      rw [Real.norm_of_nonneg (mul_nonneg hr.le hg.time_lo)]
      exact mul_le_of_le_one_right hr.le (hg.time_hi.trans (endpoint_le_one _))
    have ha : ‖r*θAt p (q^2) L j‖≤r := by
      have hΘ : |θAt p (q^2) L j|≤1 := hg.angle.trans (by
        rw [div_le_one (by linarith [F.L_floor])]
        have hh := pow_le_one₀ (sq_nonneg q) (F.q_ceil.trans (by norm_num)) (n:=2)
        linarith [F.L_floor])
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le hΘ
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) ht 2
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) ha 2
    rw [Real.norm_eq_abs,sq_abs] at h₁ h₂
    simp only [energy,Fintype.sum_option,Fintype.sum_bool,affineBlocks]
    nlinarith only [h₁,h₂,sq_nonneg r]



omit [DecidableEq ι] in
/-- Neither extra row is an analytic proxy: their exact values are the
two coordinate displacements of the original fitted source chart. -/
theorem actual_augmented_clock_readouts (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r)
    (hr1 : r≤1) (x : V ι) (u : ℝ) (v : Joint ι) :
    let A := WithLp.toLp 2 (projectBlock (some false) v,projectBlock (some true) v)
    let X := x+r • projectBlock none v
    let Θ := localClock terminal F hr hr1 X u A
    let Y := physicalClockRows terminal F hr hr1 x u
    Y v (.inr false)=Θ.fst-A.fst ∧ Y v (.inr true)=Θ.snd-A.snd := by
  intro A X Θ Y
  refine ⟨?_,?_⟩
  · cases terminal
    · change _=(phi0 F hr hr1 u (X,WithLp.ofLp A)).1-A.fst
      rw [phi0_eq]
      exact (add_sub_cancel_left _ _).symm
    · change _=fittedC F hr hr1 u (X,WithLp.ofLp A)-A.fst
      unfold fittedC
      exact (add_sub_cancel_left _ _).symm
  · change _=(phi0 F hr hr1 u (X,WithLp.ofLp A)).2-A.snd
    rw [phi0_eq]
    exact (add_sub_cancel_left _ _).symm

set_option maxHeartbeats 2300000 in
/-- True higher Taylor tests for the actual local W/G correction rows,
using actual Hessians at the comparison cube plus the original block
affine coefficients. The two readouts do not add Hessians to the price. -/
theorem scheduled_augmented_clock_row_jets_with_smooth {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (hu : u∈Icc (0:ℝ) 1)
    (Z : Joint (Fin d)) (out : Option Bool) {n : ℕ} (hn : 0<n) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let Y := physicalClockRows terminal F hr hr1 x u
    let H := fun w => ∑ j : Cube p, smoothHessian μ (R (.inl j)) (Y Z (.inl j))
      (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    let s₀ := r*(q^2/2)
    ContDiff ℝ ω Y ∧ a*rowBound p q*(16*r)^n*s₀/s₀^n ∈ budgetSet
      (fun i=>padTensor (rowEmbedding out n)
        (mixedCoeff (jet (fun v=>Y v i-affineRead (affineBlocks p q L r i) (affineOffset x i) v) Z n)))
      (fun _ w=>Real.sqrt (blockReference (fun w=>H w/a) w)) := by
  intro p a q L F μ R Y H s₀
  have ha : 0<a := Precision.a_pos (by omega)
  let a₀ : NNReal := ⟨a,ha.le⟩
  let V₀ := V (Fin d)
  let f := scaledPotential U a
  let A := clockMatrix terminal p q L r u
  let η := affineBlocks p q L r
  let z := affineOffset (p:=p) x
  have hForce : F.force=fun t=>meanForce μ f t := by
    unfold F ScheduledComparisonLaw.posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hB hK hdy hCut = hData
    rcases hData with ⟨hp,hq,hQ,hL,hα,hM,hcon⟩
    rfl
  have hs₀ : 0<s₀ := mul_pos hr (div_pos (sq_pos_of_pos F.q_pos) two_pos)
  have hR₀ (i : ClockRows p) : s₀≤R i := physicalClockRadius_lower F hr i
  have hR₁ (i : ClockRows p) : R i≤1 := by
    cases i with
    | inl i =>
      exact (mul_le_of_le_one_right hr.le
        (scale_bounds (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor i).2).trans hr1
    | inr b => exact hr1
  have hFc : ContDiff ℝ 1 f := hU.comp (contDiff_id.const_smul (Real.sqrt a))
  have hgrad := GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a₀
  have hZ := scaled_integrable ha (gibbs_integrable_of_mode
    (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hf (i : ClockRows p) : F.force (R i)=posteriorForce f (R i) := by
    rw [hForce]
    funext w
    exact meanForce_eq_gradient_smoothed hFc hgrad hZ (hs₀.trans_le (hR₀ i)) w
  have hAn (i : ClockRows p) : ContDiff ℝ ω (F.force (R i)) := by
    rw [hf i]
    have hL' : LipschitzWith a₀ (fderiv ℝ f) :=
      ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz (hU.differentiable one_ne_zero) a₀ hLip
    exact ColdStartV13.RegSpaceForceIdentity.posteriorForce_contDiff f (show 0<a₀ from ha)
      hFc hL' hZ (hs₀.trans_le (hR₀ i))
  have hYbase (j : Cube p) : ContDiff ℝ ω (fun v : Joint (Fin d)=>Y v (.inl j)) := by
    have hAff : ContDiff ℝ ω (fun v : Joint (Fin d)=>
        localRight p q L r (x+r • projectBlock none v) (projectBlock (some false) v) (projectBlock (some true) v)) := by
      apply contDiff_pi.mpr
      intro k
      exact ((contDiff_const.add ((projectBlock (ι:=Fin d) (none : Option Bool)).contDiff.const_smul _)).add
        ((projectBlock (ι:=Fin d) (some false)).contDiff.const_smul _)).add
        ((projectBlock (ι:=Fin d) (some true)).contDiff.const_smul _)
    have hS := ImplicitRowMap.solve_contDiff (localMatrix p q L r)
      (fun j=>F.force (R (.inl j))) (F.local_force_lip hr hr1) (fun j=>hAn (.inl j))
      (by simp) (F.local_row r hr hr1) F.local_contract
    exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Cube p=>V₀) j).contDiff.comp (hS.comp hAff)
  have hY : ContDiff ℝ ω Y := by
    apply contDiff_pi.mpr
    intro i
    cases i with
    | inl i => exact hYbase i
    | inr b =>
      change ContDiff ℝ ω (fun v : Joint (Fin d)=>∑ j, clockWeight terminal b p q L r u j •
        F.force (R (.inl j)) (Y v (.inl j)))
      exact ContDiff.sum fun j _ => ((hAn (.inl j)).comp (hYbase j)).const_smul _
  have he (v : Joint (Fin d)) (i : ClockRows p) :
      Y v i-affineRead (η i) (z i) v=∑ j,A i j • posteriorForce f (R j) (Y v j) := by
    simp only [← hf]
    exact actual_augmented_clock_row_eq terminal F hr hr1 x u v i
  obtain ⟨_,hq,_,hL,hα,hM,_⟩ := scheduled_row_inputs hB hK hdy hCut
  have hqQ : q^2≤1/2 := F.q_ceil
  have hw := (LocalZeroGainCoordinates.zeroRows_l1_le hu hr hr1 hq hqQ hL hα hM)
  have hp := pureOutputRow_l1_le hr hr1 hq hqQ hL hα hM hu
  have hBound (i : ClockRows p) : ∑ j,|A i j|≤rowBound p q := by
    rw [Fintype.sum_sum_type]
    simp only [A,clockMatrix_zero_new_columns,abs_zero,Finset.sum_const_zero,add_zero]
    cases i with
    | inl i =>
      have he : (F.localBound:ℝ)=rowBound p q := by
        unfold F ScheduledComparisonLaw.posteriorFrame scheduledFrame
        generalize scheduled_row_inputs hB hK hdy hCut = hData
        rcases hData with ⟨hp,hq,hQ,hL,hα,hM,hcon⟩
        rfl
      exact (F.local_row r hr hr1 i).trans_eq he
    | inr b =>
      cases b
      · cases terminal
        · exact hw.1
        · exact hp
      · exact hw.2
  have hLow (j : Cube p) (w : V₀) :
      a/(κ+a)*‖w‖^2≤smoothHessian μ (R (.inl j)) (Y Z (.inl j)) w w :=
    ((v13_normalized_posterior_curvature hk ha (hs₀.trans_le (hR₀ (.inl j))) (hR₁ (.inl j)) hsc
      (hU.differentiable one_ne_zero) hLip x₀ hmode).2.1 _ _).1
  have hPos (j : Cube p) (w : V₀) : 0≤smoothHessian μ (R (.inl j)) (Y Z (.inl j)) w w :=
    (show 0≤a/(κ+a)*‖w‖^2 by positivity).trans (hLow j w)
  have hH (w : Fin d→ℝ) : 0≤H w := Finset.sum_nonneg fun j _=>hPos j _
  have hHyp (i : ClockRows p) (w : Fin d→ℝ) :
      ∑ j, |A i j| * observationHessian f (R j) (Y Z j) (WithLp.toLp 2 w)≤rowBound p q*H w := by
    rw [Fintype.sum_sum_type]
    simp only [A,clockMatrix_zero_new_columns,abs_zero,zero_mul,Finset.sum_const_zero,add_zero]
    have hdom (j : Cube p) : observationHessian f (R (.inl j)) (Y Z (.inl j)) (WithLp.toLp 2 w)≤H w :=
      Finset.single_le_sum (fun k _ => hPos k _) (Finset.mem_univ j)
    refine (Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hdom j) (abs_nonneg _))).trans ?_
    rw [← Finset.sum_mul]
    have hFull := hBound i
    rw [Fintype.sum_sum_type] at hFull
    simp only [A,clockMatrix_zero_new_columns,abs_zero,Finset.sum_const_zero,add_zero] at hFull
    exact mul_le_mul_of_nonneg_right hFull (hH w)
  let m := Real.sqrt ((κ+a)⁻¹)
  have hm : 0<m := Real.sqrt_pos.mpr (by positivity)
  have hCoerc (w : Option Bool×Fin d→ℝ) : m*Real.sqrt (energy w)≤
      Real.sqrt (blockReference (fun v=>H v/(a:ℝ)) w) := by
    have henergy (v : Fin d→ℝ) : ‖(WithLp.toLp 2 v : V₀)‖^2=energy v := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [energy,Real.norm_eq_abs,sq_abs]
    let j₀ : Cube p := (0,0,0)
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
    (hU.differentiable one_ne_zero) hLip x₀ hmode out A Y η z hY Z
    (show 0≤rowBound p q by unfold rowBound; positivity) hSmall hs₀ (show 0<2*r by positivity)
    R hR₀ he hBound (affineBlocks_norm F hr) H hH hHyp hm hCoerc hn
  rw [show 8*(2*r)=16*r by ring] at h
  exact ⟨hY,h⟩

theorem scheduled_augmented_clock_row_jets {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (hu : u∈Icc (0:ℝ) 1)
    (Z : Joint (Fin d)) (out : Option Bool) {n : ℕ} (hn : 0<n) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let Y := physicalClockRows terminal F hr hr1 x u
    let H := fun w => ∑ j : Cube p, smoothHessian μ (R (.inl j)) (Y Z (.inl j))
      (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    let s₀ := r*(q^2/2)
    a*rowBound p q*(16*r)^n*s₀/s₀^n ∈ budgetSet
      (fun i=>padTensor (rowEmbedding out n)
        (mixedCoeff (jet (fun v=>Y v i-affineRead (affineBlocks p q L r i) (affineOffset x i) v) Z n)))
      (fun _ w=>Real.sqrt (blockReference (fun w=>H w/a) w)) := by
  exact (scheduled_augmented_clock_row_jets_with_smooth hB hK hdy hCut hk hr hr1
    hU hsc hLip x₀ hmode terminal x hu Z out hn).2

end
end ColdStartV13.VisitLocalAugmentedClockRows

#print axioms ColdStartV13.VisitLocalAugmentedClockRows.scheduled_augmented_clock_row_jets

#print axioms ColdStartV13.VisitLocalAugmentedClockRows.actual_augmented_clock_readouts

#print axioms ColdStartV13.VisitLocalAugmentedClockRows.scheduled_augmented_clock_row_jets_with_smooth
