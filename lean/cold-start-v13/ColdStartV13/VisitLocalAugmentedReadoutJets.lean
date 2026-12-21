import ColdStartV13.VisitLocalAugmentedClockRows

/-! Auxiliary triangular readout rows for actual clock velocities. Their coefficients are arbitrary, but are normalized before use so they do not enlarge the fixed-point contraction. -/

open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open private ColdStartV13.ForceCumulantPullback.zeroExtension from ColdStartV13.ForceCumulantPullback

namespace ColdStartV13.VisitLocalAugmentedReadoutJets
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
open scoped ContDiff InnerProduct NNReal

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {p : ℕ} {q L r : ℝ}
abbrev ClockRows (p : ℕ) := Cube p ⊕ Bool
abbrev Joint (ι : Type*) [Fintype ι] := V (Option Bool×ι)

def readMatrix (p : ℕ) (q L r : ℝ) (weights : Bool→Cube p→ℝ) :
    ClockRows p→ClockRows p→ℝ := fun i j =>
  match i,j with
  | .inl i, .inl j => localMatrix p q L r i j
  | .inr b, .inl j => weights b j
  | _, .inr _ => 0

def physicalReadRows (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (weights : Bool→Cube p→ℝ) (v : Joint ι) : ClockRows p→V ι :=
  let X := x+r • projectBlock none v
  let W := projectBlock (some false) v
  let G := projectBlock (some true) v
  let Y := F.localSolve r hr hr1 X W G
  fun i=>match i with
    | .inl j => Y j
    | .inr b => ∑ j,weights b j • F.force (r*scale p (q^2) L j) (Y j)

theorem readMatrix_zero_new_columns (p : ℕ) (q L r : ℝ) (weights : Bool→Cube p→ℝ) (i : ClockRows p) (b : Bool) :
    readMatrix p q L r weights i (.inr b)=0 := by cases i <;> rfl

omit [DecidableEq ι] in
theorem actual_augmented_read_row_eq (F : Frame p q L (V ι)) (hr : 0<r)
    (hr1 : r≤1) (x : V ι) (weights : Bool→Cube p→ℝ) (v : Joint ι) (i : ClockRows p) :
    let Y := physicalReadRows F hr hr1 x weights
    Y v i-affineRead (affineBlocks p q L r i) (affineOffset x i) v =
      ∑ j,readMatrix p q L r weights i j • F.force (physicalClockRadius p q L r j) (Y v j) := by
  intro Y
  let X := x+r • projectBlock none v
  let W := projectBlock (some false) v
  let G := projectBlock (some true) v
  rw [Fintype.sum_sum_type]
  simp only [readMatrix_zero_new_columns,zero_smul,Finset.sum_const_zero,add_zero]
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

set_option maxHeartbeats 2300000 in
/-- True higher Taylor tests for the actual local W/G correction rows,
using actual Hessians at the comparison cube plus the original block
affine coefficients. The two readouts do not add Hessians to the price. -/
theorem scheduled_arbitrary_read_rows_jets {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (x : V (Fin d)) (weights : Bool→Cube (s*B)→ℝ)
    (hweights : ∀ b,∑ j,|weights b j|≤rowBound (s*B) (Precision.q B K))
    (Z : Joint (Fin d)) (out : Option Bool) {n : ℕ} (hn : 0<n) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let Y := physicalReadRows F hr hr1 x weights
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
  let A := readMatrix p q L r weights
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
      change ContDiff ℝ ω (fun v : Joint (Fin d)=>∑ j, weights b j •
        F.force (R (.inl j)) (Y v (.inl j)))
      exact ContDiff.sum fun j _ => ((hAn (.inl j)).comp (hYbase j)).const_smul _
  have he (v : Joint (Fin d)) (i : ClockRows p) :
      Y v i-affineRead (η i) (z i) v=∑ j,A i j • posteriorForce f (R j) (Y v j) := by
    simp only [← hf]
    exact actual_augmented_read_row_eq F hr hr1 x weights v i
  have hBound (i : ClockRows p) : ∑ j,|A i j|≤rowBound p q := by
    rw [Fintype.sum_sum_type]
    simp only [A,readMatrix_zero_new_columns,abs_zero,Finset.sum_const_zero,add_zero]
    cases i with
    | inl i =>
      have he : (F.localBound:ℝ)=rowBound p q := by
        unfold F ScheduledComparisonLaw.posteriorFrame scheduledFrame
        generalize scheduled_row_inputs hB hK hdy hCut = hData
        rcases hData with ⟨hp,hq,hQ,hL,hα,hM,hcon⟩
        rfl
      exact (F.local_row r hr hr1 i).trans_eq he
    | inr b => exact hweights b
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
    simp only [A,readMatrix_zero_new_columns,abs_zero,zero_mul,Finset.sum_const_zero,add_zero]
    have hdom (j : Cube p) : observationHessian f (R (.inl j)) (Y Z (.inl j)) (WithLp.toLp 2 w)≤H w :=
      Finset.single_le_sum (fun k _ => hPos k _) (Finset.mem_univ j)
    refine (Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hdom j) (abs_nonneg _))).trans ?_
    rw [← Finset.sum_mul]
    have hFull := hBound i
    rw [Fintype.sum_sum_type] at hFull
    simp only [A,readMatrix_zero_new_columns,abs_zero,Finset.sum_const_zero,add_zero] at hFull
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

/-- Fixed, source-polynomial normalizer for the two clock velocities.
It has no dependence on the state, chosen time, radius, or dimension. -/
def velocityScale (p : ℕ) (q L : ℝ) : ℝ :=
  9+16*L*((2^p:ℕ):ℝ)^4+8*L^2*((2^p:ℕ):ℝ)/q^4

def actualRates (terminal : Bool) (p : ℕ) (q L r u : ℝ) : Bool→Cube p→ℝ
  | false => wClockRate terminal p q L r u
  | true => fun j => (1/2:ℝ)*gRate p u j

theorem rates_le (terminal : Bool) {p : ℕ} {q L r u : ℝ}
    (hq : 0<q) (hL : 0≤L) (hr : 0≤r) (hr1 : r≤1) 
    (hα : ((2^p:ℕ):ℝ)*alpha p (q^2)≤L) (hu : u∈Icc (0:ℝ) 1) (b : Bool) :
    (∑ j,|actualRates terminal p q L r u b j|)≤
      (Fintype.card (Cube p):ℝ)*velocityScale p q L := by
  cases b
  · exact (wClockRate_l1_le terminal p hq hL hr hr1 hα hu).trans (by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold velocityScale
      linarith)
  · simp only [actualRates,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2),←mul_sum]
    apply (mul_le_mul_of_nonneg_left (gRate_l1_le p hu) (by norm_num)).trans
    have hS : 8≤velocityScale p q L := by
      unfold velocityScale
      have h₁ : 0≤16*L*((2^p:ℕ):ℝ)^4 := by positivity
      have h₂ : 0≤8*L^2*((2^p:ℕ):ℝ)/q^4 := by positivity
      linarith
    calc
      _ = (Fintype.card (Cube p):ℝ)*8 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hS (by positivity)

def localVelocity (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (u : ℝ) (v : Joint ι) (b : Bool) : V ι :=
  let X := x+r • projectBlock none v
  let A := WithLp.toLp 2 (projectBlock (some false) v, projectBlock (some true) v)
  match b with
  | false => deriv (fun s=>wClock terminal F hr hr1 X s A) u
  | true => deriv (fun s=>fittedG F hr hr1 s (X,WithLp.ofLp A)) u

omit [DecidableEq ι] in
theorem velocity_eq_read (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (u : ℝ) (v : Joint ι) (b : Bool) :
    localVelocity terminal F hr hr1 x u v b =
      physicalReadRows F hr hr1 x (actualRates terminal p q L r u) v (.inr b) := by
  cases b
  · unfold localVelocity
    exact (actual_wClock_hasDerivAt terminal F hr hr1 _ _ _).deriv
  · change deriv (fun s=>fittedG F hr hr1 s
        (x+r • projectBlock none v,projectBlock (some false) v,projectBlock (some true) v)) u = _
    rw [(fittedG_hasDerivAt F hr hr1 u _).deriv,Finset.smul_sum]
    simp only [physicalReadRows,actualRates,smul_smul]
    rfl

omit [DecidableEq ι] in
theorem normalized_read_eq (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (w : Bool→Cube p→ℝ) (C : ℝ) (b : Bool) (Z : Joint ι) :
    physicalReadRows F hr hr1 x (fun b j=>C⁻¹*w b j) Z (.inr b) =
      C⁻¹ • physicalReadRows F hr hr1 x w Z (.inr b) := by
  simp only [physicalReadRows,Finset.smul_sum,smul_smul]

/-- The analytic mixed jets of the actual numerical clock velocity (both
coordinates, terminal and zero gain), with the SAME physical cube Hessian
as the coordinate corrections. Only numerical normalization of a read
row, not the implicit force problem, appears in this statement. -/
theorem scheduled_clock_velocity_jets {B K s d : ℕ}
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
    let C := velocityScale p q L
    (∀ b,ContDiff ℝ ω (fun v => localVelocity terminal F hr hr1 x u v b)) ∧
    (a*rowBound p q*(16*r)^n*s₀/s₀^n) ∈ budgetSet
      (fun b=>padTensor (rowEmbedding out n)
        (mixedCoeff (jet (fun v=>C⁻¹ • localVelocity terminal F hr hr1 x u v b) Z n)))
      (fun _ w=>Real.sqrt (blockReference (fun w=>H w/a) w)) := by
  intro p a q L F μ R Y H s₀ C
  obtain ⟨_,hq,hq1,hL,hα,_,_⟩ := scheduled_row_inputs hB hK hdy hCut
  have hq12 : q≤1 := hq1.trans (by norm_num)
  have hL0 : 0≤L := by positivity
  have hC : 0<C := by unfold C velocityScale; positivity
  let raw := actualRates terminal p q L r u
  let w := fun b j => C⁻¹ * raw b j
  have hW (b : Bool) : ∑ j, |w b j|≤rowBound p q := by
    have hh := rates_le terminal hq hL0 hr.le hr1 hα hu b
    simp only [w,abs_mul,abs_of_nonneg (inv_nonneg.mpr hC.le),←mul_sum]
    apply (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hC.le)).trans
    rw [show C⁻¹ *((Fintype.card (Cube p):ℝ)*C)=(Fintype.card (Cube p):ℝ) by field_simp]
    unfold rowBound
    have hh : 1≤112/q^4 := (le_div_iff₀ (by positivity)).mpr (by
      simpa using (pow_le_one₀ (n:=4) hq.le hq12).trans (show (1:ℝ)≤112 by norm_num))
    exact le_mul_of_one_le_right (by positivity) hh
  obtain ⟨hS,hb⟩ := scheduled_arbitrary_read_rows_jets hB hK hdy hCut hk hr hr1 hU hsc hLip
    x₀ hmode x w hW Z out hn
  have he (b : Bool) : (fun v=>physicalReadRows F hr hr1 x w v (.inr b))=
      fun v=>C⁻¹ • localVelocity terminal F hr hr1 x u v b := by
    funext v
    rw [velocity_eq_read]
    exact normalized_read_eq F hr hr1 x raw C b v
  constructor
  · intro b
    have h0 : ContDiff ℝ ω (fun v=>physicalReadRows F hr hr1 x w v (.inr b)) := contDiff_pi.mp hS (.inr b)
    rw [he b] at h0
    have h := h0.const_smul C
    simp only [smul_smul,mul_inv_cancel₀ hC.ne',one_smul] at h
    exact h
  · refine ⟨hb.1,fun b=>?_⟩
    have hh := hb.2 (.inr b)
    have he' : (fun v=>physicalReadRows F hr hr1 x w v (.inr b)-
        affineRead (affineBlocks p q L r (.inr b)) (affineOffset (p:=p) x (.inr b)) v)=
          fun v=>C⁻¹ • localVelocity terminal F hr hr1 x u v b := by
      have hzero (z : Joint (Fin d)) :
          affineRead (affineBlocks p q L r (.inr b)) (affineOffset (p:=p) x (.inr b)) z=0 := by
        simp [affineRead,scalarRead,affineBlocks,affineOffset]
      funext v
      rw [hzero,sub_zero]
      exact congrFun (he b) v
    dsimp only
    rw [← he']
    exact hh

omit [DecidableEq ι] in
theorem literal_localClock_velocity (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (u : ℝ) (z : Joint ι) :
    let X := x+r • projectBlock none z
    let A := WithLp.toLp 2 (projectBlock (some false) z,projectBlock (some true) z)
    deriv (fun t=>localClock terminal F hr hr1 X t A) u =
      WithLp.toLp 2 (localVelocity terminal F hr hr1 x u z false,localVelocity terminal F hr hr1 x u z true) := by
  intro X A
  let P := (WithLp.prodContinuousLinearEquiv 2 ℝ (V ι) (V ι)).symm
  have hw := actual_wClock_hasDerivAt terminal F hr hr1 X u A
  have hg := fittedG_hasDerivAt F hr hr1 u (X,WithLp.ofLp A)
  have h := (P.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u (hw.prodMk hg)).deriv
  exact h.trans (congrArg₂ (fun w g : V ι=>P (w,g)) hw.deriv.symm hg.deriv.symm)

open ColdStartV13.ImplicitRowTensorSums

private theorem budget_mul_literal {A K J : Type} [Fintype A] [Fintype K] [Fintype J]
    {T : J→Tensor A K} {H : A→(K→ℝ)→ℝ} {a C : ℝ}
    (h : a∈budgetSet T H) (hc : 0≤C) :
    C*a∈budgetSet (fun j v=>C*T j v) H := by
  refine ⟨mul_nonneg hc h.1,fun j=>?_⟩
  have he : (fun v=>C*T j v)=linearCombination (fun _ : PUnit.{1}=>C) (fun _=>T j) := by
    funext v
    simp [linearCombination]
  dsimp only
  rw [he]
  constructor
  · simpa only [Fintype.sum_unique,PUnit.default_eq_unit,abs_of_nonneg hc] using
      allSplits_linearCombination (fun _ : PUnit.{1}=>C) (fun _=>a) (fun _=>T j) (fun _=>(h.2 j).1)
  · intro i v
    simpa only [Fintype.sum_unique,PUnit.default_eq_unit,abs_of_nonneg hc,one_mul,mul_assoc] using
      allTests_linearCombination (fun _ : PUnit.{1}=>C) (fun _=>T j) (fun _=>H) (fun _=>a) (fun _=>(h.2 j).2) i v

private theorem physicalReadTensor_scaling {d n : ℕ} (f : Joint (Fin d)→V (Fin d))
    (h : ContDiff ℝ ω f) (Z : Joint (Fin d)) (out : Option Bool) (C : ℝ) :
    padTensor (rowEmbedding out n) (mixedCoeff (jet (fun v=>C • f v) Z n)) =
      fun v=>C*padTensor (rowEmbedding out n) (mixedCoeff (jet f Z n)) v := by
  funext v
  unfold padTensor ColdStartV13.ForceCumulantPullback.zeroExtension
  split
  · simp only [mixedCoeff,jet,iteratedFDeriv_const_smul_apply' (h.of_le (by simp : (n:ℕ∞ω)≤ω)).contDiffAt,
      smul_apply]
    change (n.factorial:ℝ)⁻¹*(C*_) = C*((n.factorial:ℝ)⁻¹*_)
    exact mul_left_comm _ _ _
  · ring
theorem scheduled_raw_clock_velocity_jets {B K s d : ℕ}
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
    let C := velocityScale p q L
    (∀ b,ContDiff ℝ ω (fun v => localVelocity terminal F hr hr1 x u v b)) ∧
    (C*(a*rowBound p q*(16*r)^n*s₀/s₀^n)) ∈ budgetSet
      (fun b=>padTensor (rowEmbedding out n)
        (mixedCoeff (jet (fun v=>localVelocity terminal F hr hr1 x u v b) Z n)))
      (fun _ w=>Real.sqrt (blockReference (fun w=>H w/a) w)) := by
  intro p a q L F μ R Y H s₀ C
  have hC : 0<C := by unfold C velocityScale; positivity
  have h := scheduled_clock_velocity_jets hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode
    terminal x hu Z out hn
  refine ⟨h.1,?_⟩
  have hb := budget_mul_literal h.2 hC.le
  have hEq : (fun b : Bool=>padTensor (rowEmbedding out n)
      (mixedCoeff (jet (fun v=>localVelocity terminal F hr hr1 x u v b) Z n))) =
      fun b v=>C*(padTensor (rowEmbedding out n)
        (mixedCoeff (jet (fun z=>C⁻¹ • localVelocity terminal F hr hr1 x u z b) Z n))) v := by
    funext b
    have hf : (fun v=>localVelocity terminal F hr hr1 x u v b)=
        fun v=>C • (C⁻¹ • localVelocity terminal F hr hr1 x u v b) := by
      funext v
      simp only [smul_smul,mul_inv_cancel₀ hC.ne',one_smul]
    conv_lhs => rw [hf]
    exact physicalReadTensor_scaling _ ((h.1 b).const_smul C⁻¹) Z out C
  rw [hEq]
  exact hb


end
end ColdStartV13.VisitLocalAugmentedReadoutJets

#print axioms ColdStartV13.VisitLocalAugmentedReadoutJets.literal_localClock_velocity
#print axioms ColdStartV13.VisitLocalAugmentedReadoutJets.scheduled_raw_clock_velocity_jets
