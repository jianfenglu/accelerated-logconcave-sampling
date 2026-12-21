import ColdStartV13.VisitFittedPrimitive
import ColdStartV13.ComparisonTableBounds
import ColdStartV13.InitialFittedObservations

/-! Literal §4 data-norm bounds for the actual cosine tensor and
absolute sums of the initial and reachable affine rows. -/
namespace ColdStartV13.VisitCoefficientNorms
open Set Finset MeasureTheory Function
open scoped BigOperators
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.VisitFittedLocal ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail
open ColdStartV13.Quadrature ColdStartV13.QuadratureError ColdStartV13.QuadratureFit ColdStartV13.QuadratureExact
open ColdStartV13.VisitClockCancellation ColdStartV13.VisitValidity ColdStartV13.Precision
open ColdStartV13.ComparisonTableBounds
open private discrete_gram modes_integral_sq_le mode_of_angle cont_mode endpoint_range
  from ColdStartV13.VisitCoefficients

noncomputable section

section Axis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def axisRead (n : ℕ) (a : Index n→E) (x : ℝ) : E :=
  ∑ i, value n x i • a i

theorem axisRead_continuous (n : ℕ) (a : Index n→E) : Continuous (axisRead n a) := by
  have hv (i : Index n) : Continuous (fun x => value n x i) := by
    unfold value readRow datumWeight
    exact continuous_finsetSum _ fun j _ => (cont_mode j).mul continuous_const
  exact continuous_finsetSum _ fun i _ => (hv i).smul continuous_const

theorem axisRead_at_node {n : ℕ} (hn : 0<n) (a : Index n→E) (i : Index n) :
    axisRead n a (node n i) = a i := by
  classical
  simp only [axisRead,value_at_node hn,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq']
  simp

private theorem actual_gridRead_axis {n : ℕ} (hn : 0<n) (a : Index n→E) (read : ℕ→ℝ) :
    gridRead n read (axisRead n a) = ∑ i, readRow n read i • a i := by
  rw [gridRead_eq,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by rw [axisRead_at_node hn]; rfl

theorem axisRead_interpolate {n : ℕ} (hn : 0<n) (a : Index n→E) :
    interpolate n (axisRead n a) = axisRead n a :=
  funext fun x => actual_gridRead_axis hn a (fun j=>mode j x)

theorem axisRead_hasDerivMid {n : ℕ} (hn : 0<n) (a : Index n→E) :
    HasDerivAt (axisRead n a) (∑ i, slopeMid n i • a i) (1/2) := by
  have h := interpolate_hasDerivAt n (axisRead n a) (1/2)
  rw [axisRead_interpolate hn] at h
  unfold interpolateSlope at h
  rw [actual_gridRead_axis hn] at h
  exact h

end Axis

set_option maxHeartbeats 750000 in
/-- Unweighted Lebesgue L² of the actual interpolant, from continuous
Gram and its exact discrete Gram at the actual Lobatto nodes. -/
theorem axisRead_scalar_L2 {n : ℕ} (hn : 0<n) (a : Index n→ℝ) :
    (∫ x in (0:ℝ)..1,(axisRead n a x)^2) ≤ (4/(n:ℝ))*∑ i, (a i)^2 := by
  let P := axisRead n a
  let c := fun j : ℕ => (2*endpointFactor n j/(n:ℝ))*
    (∑ i ∈ range (n+1), (endpointFactor n i*Real.cos ((j:ℝ)*angle n i))*P (node n i))
  have hC (x : ℝ) : P x = ∑ j ∈ range (n+1), c j*mode j x := by
    rw [show P=interpolate n P from (axisRead_interpolate hn a).symm]
    unfold interpolate gridRead
    simp only [c,smul_eq_mul]
    exact sum_congr rfl (fun _ _ => mul_comm ..)
  have hCnode (i : ℕ) : P (node n i) =
      ∑ j ∈ range (n+1), c j*Real.cos ((j:ℝ)*angle n i) := by
    rw [hC]
    exact sum_congr rfl (fun j _ => by
      change c j*mode j (shiftedNode (angle n i)) = _
      rw [mode_of_angle])
  have hwRaw : (n:ℝ)/2*(∑ j ∈ range (n+1), (c j)^2) ≤
      trapezoid n (fun i => (P (node n i))^2) := by
    simp_rw [hCnode]
    rw [discrete_gram n hn, mul_sum]
    exact sum_le_sum fun j _ => by
      rw [mul_comm ((n:ℝ)/2)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      split <;> nlinarith [show (0:ℝ)≤n by positivity]
  have hw : (n:ℝ)/2*(∑ j ∈ range (n+1), (c j)^2) ≤ ∑ i, (a i)^2 := by
    refine hwRaw.trans ?_
    unfold trapezoid
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_le_sum fun i _ => by
      change endpointFactor n i*(axisRead n a (node n i))^2 ≤ (a i)^2
      rw [axisRead_at_node hn]
      exact mul_le_of_le_one_left (sq_nonneg _) (endpoint_range n i).2
  have hc := modes_integral_sq_le n c
  simp_rw [← hC] at hc
  change (∫ x in (0:ℝ)..1, (P x)^2) ≤ _
  refine hc.trans ?_
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (show (0:ℝ)<n by exact_mod_cast hn)).mpr
  nlinarith only [hw]

/-- Same coordinate estimate for the Euclidean force values. -/
theorem axisRead_L2 {ι : Type*} [Fintype ι] {n : ℕ} (hn : 0<n)
    (a : Index n→EuclideanSpace ℝ ι) :
    (∫ x in (0:ℝ)..1, ‖axisRead n a x‖^2) ≤ (4/(n:ℝ))*∑ i, ‖a i‖^2 := by
  have hCoord (j : ι) (x : ℝ) :
      (axisRead n a x).ofLp j = axisRead n (fun i => (a i).ofLp j) x := by
    unfold axisRead
    change (PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι => ℝ) j) (∑ i, value n x i • a i) = _
    simp only [map_sum,map_smul,PiLp.proj_apply,smul_eq_mul]
  simp_rw [EuclideanSpace.real_norm_sq_eq, hCoord]
  rw [intervalIntegral.integral_finsetSum
    (f:=fun j x => (axisRead n (fun i => (a i).ofLp j) x)^2)
    (fun j _ => ((axisRead_continuous n (fun i => (a i).ofLp j)).pow 2).intervalIntegrable _ _),
    sum_comm, mul_sum]
  exact sum_le_sum fun j _ => axisRead_scalar_L2 hn (fun i => (a i).ofLp j)

theorem weighted_read_sq {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (w : I→ℝ) (a : I→E) :
    ‖∑ i,w i • a i‖^2 ≤ (normRow w)^2*∑ i, ‖a i‖^2 := by
  have h : ‖∑ i,w i • a i‖ ≤ ∑ i, |w i| * ‖a i‖ := by
    simpa only [norm_smul,Real.norm_eq_abs] using
      (norm_sum_le univ (fun i => w i • a i))
  refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
  rw [normRow_sq]
  simpa only [sq_abs] using sum_mul_sq_le_sq_mul_sq univ (fun i=>|w i|) (fun i=>‖a i‖)

set_option maxHeartbeats 350000 in
/-- The exact 1/4 initial row in the manuscript's infinity operator
norm, from testing the actual least-squares primitive against signs. -/
theorem initial_absolute_row_sum {n M : ℕ} (hM : 2≤M) (ho : order n=M^2)
    {v : ℝ} (hv : v∈Icc (0:ℝ) 1) :
    (∑ i, |ColdStartV13.InitialRow.coeff n M v i|) ≤ (1/2:ℝ)^2 := by
  let w := ColdStartV13.InitialRow.coeff n M v
  let h : Grid n→ℝ := fun i => if 0≤w i then 1 else -1
  have hSq (i : Grid n) : (h i)^2=1 := by unfold h; split <;> norm_num
  have hAbs (i : Grid n) : w i*h i=|w i| := by
    unfold h
    split_ifs with h
    · simp [abs_of_nonneg h]
    · apply (mul_neg_one _).trans
      exact (abs_of_neg (lt_of_not_ge h)).symm
  have hm : sampleEnergy n h = 1 := by
    unfold sampleEnergy
    simp_rw [hSq,mul_one]
    rw [Fin.sum_univ_eq_sum_range]
    exact weight_mass_one n _
  calc
    _ = ∑ i, w i*h i := sum_congr rfl fun i _ => (hAbs i).symm
    _ = -(v/4)*∫ t in (0:ℝ)..v, (weightedFit n M h).eval t :=
      ColdStartV13.InitialRow.scalar_action hM ho h v
    _ ≤ (1/4:ℝ)*1 := by
      have hh := weightedFit_primitive_stability h hM ho hv.1 hv.2
      rw [hm,Real.sqrt_one] at hh
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_neg,abs_of_nonneg (by linarith [hv.1] : 0≤v/4)]
      exact mul_le_mul (by linarith [hv.2] : v/4≤1/4) hh (abs_nonneg _) (by norm_num)
    _ = _ := by norm_num


section Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def readThree (a : I→ℝ) (b : J→ℝ) (c : K→ℝ) (Q : I→J→K→E) : E :=
  ∑ i, a i • (∑ j, b j • (∑ k, c k • Q i j k))

private theorem readThree_swap (a : I→ℝ) (b : J→ℝ) (c : K→ℝ) (Q : I→J→K→E) :
    readThree a b c Q=readThree b a c (fun j i k=>Q i j k) := by
  unfold readThree
  simp_rw [smul_sum,smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [show a i*(b j*c k)=b j*(a i*c k) by ring]

private theorem readThree_rotate (a : I→ℝ) (b : J→ℝ) (c : K→ℝ) (Q : I→J→K→E) :
    readThree a b c Q=readThree c a b (fun k i j=>Q i j k) := by
  unfold readThree
  simp_rw [smul_sum,smul_smul]
  have hh : (∑ i, ∑ j, ∑ k, (a i*(b j*c k)) • Q i j k) =
      ∑ i, ∑ k, ∑ j, (a i*(b j*c k)) • Q i j k :=
    sum_congr rfl fun i _=>sum_comm
  rw [hh,sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show a i*(b j*c k)=c k*(a i*b j) by ring]

private theorem two_sum_energy (b : J→ℝ) (c : K→ℝ) (Q : I→J→K→E) :
    (∑ i, ‖∑ j,b j • (∑ k,c k • Q i j k)‖^2) ≤
      (normRow b)^2*(normRow c)^2*(∑ i, ∑ j, ∑ k, ‖Q i j k‖^2) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  refine (weighted_read_sq b (fun j=>∑ k,c k • Q i j k)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [mul_sum]
  exact sum_le_sum fun j _=>weighted_read_sq c (Q i j)

private theorem cube_layout (p : ℕ) (Q : Cube p→E) (a : Clock p→ℝ) (b c : Axis p→ℝ) :
    rowEval (tensor p a b c) Q = readThree a b c (fun i j k=>Q (i,j,k)) := by
  simp only [rowEval,tensor,readThree,Fintype.sum_prod_type,smul_sum,smul_smul,mul_assoc]

set_option maxHeartbeats 550000 in
/-- Literal pointwise uniform bound for the actual source polynomial. -/
theorem actual_fitted_sup_sq (p : ℕ) (Q : Cube p→E) {u v z : ℝ}
    (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    ‖fittedValue p Q u v z‖^2 ≤ 64*(∑ j, ‖Q j‖^2) := by
  unfold fittedValue rowEval
  refine (weighted_read_sq _ _).trans ?_
  rw [normRow_tensor]
  have hn : 0<(2^p:ℕ) := by positivity
  have hn0 : 0<((2^p)^2:ℕ) := by positivity
  have hA := value_bound _ hn0 hu
  have hB := value_bound _ hn hv
  have hC := value_bound _ hn hz
  have hnorm : normRow (value ((2^p)^2) u)*normRow (value (2^p) v)*normRow (value (2^p) z) ≤ 8 := by
    have h₁ := mul_le_mul hA hB (normRow_nn _) (by norm_num : (0:ℝ)≤2)
    exact (mul_le_mul h₁ hC (normRow_nn _) (by positivity)).trans_eq (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  have h := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (normRow_nn _) (normRow_nn _))
    (normRow_nn _)) hnorm 2
  exact h.trans_eq (by norm_num)

end Tensor

section Euclid
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem readThree_L2_left {n : ℕ} (hn : 0<n) {J K : Type*} [Fintype J] [Fintype K]
    (b : J→ℝ) (c : K→ℝ) (Q : Index n→J→K→E)
    (hb : normRow b≤2) (hc : normRow c≤2) :
    (∫ x in (0:ℝ)..1, ‖readThree (value n x) b c Q‖^2) ≤
      (64/(n:ℝ))*(∑ i, ∑ j, ∑ k, ‖Q i j k‖^2) := by
  let Y := fun i => ∑ j,b j • (∑ k,c k • Q i j k)
  change (∫ x in (0:ℝ)..1, ‖axisRead n Y x‖^2) ≤ _
  refine (axisRead_L2 hn Y).trans ?_
  have h16 : (normRow b)^2*(normRow c)^2 ≤ 16 := by
    have h1 := pow_le_pow_left₀ (normRow_nn b) hb 2
    have h2 := pow_le_pow_left₀ (normRow_nn c) hc 2
    exact (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)).trans_eq (by norm_num)
  exact (mul_le_mul_of_nonneg_left ((two_sum_energy b c Q).trans
    (mul_le_mul_of_nonneg_right h16 (by positivity))) (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 750000 in
/-- Literal three coordinate Lebesgue L² estimates, uniform in the
other two coordinates, on the actual tensor interpolant. -/
theorem actual_fitted_coordinate_L2 (p : ℕ) (Q : Cube p→E)
    {u v z : ℝ} (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    let M := (2^p:ℕ)
    let S := ∑ j, ‖Q j‖^2
    (∫ t in (0:ℝ)..1, ‖fittedValue p Q t v z‖^2)≤(64/(M:ℝ))*S ∧
    (∫ t in (0:ℝ)..1, ‖fittedValue p Q u t z‖^2)≤(64/(M:ℝ))*S ∧
    (∫ t in (0:ℝ)..1, ‖fittedValue p Q u v t‖^2)≤(64/(M:ℝ))*S := by
  intro M S
  have hn : 0<M := by unfold M; positivity
  have hn0 : 0<M^2 := pow_pos hn _
  have hA := value_bound _ hn0 hu
  have hB := value_bound _ hn hv
  have hC := value_bound _ hn hz
  let W := fun (i : Clock p) (j k : Axis p) => Q (i,j,k)
  have hLayout (u v z : ℝ) :
      fittedValue p Q u v z=readThree (value (M^2) u) (value M v) (value M z) W :=
    cube_layout p Q _ _ _
  simp only [hLayout]
  have hS₁ : ∑ i, ∑ j, ∑ k, ‖W i j k‖^2 = S := by
    simp only [S,Fintype.sum_prod_type,W]
  refine ⟨?_,?_,?_⟩
  · have h := readThree_L2_left hn0 (value M v) (value M z) W hB hC
    rw [hS₁] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
    have hM : (1:ℝ)≤M := by exact_mod_cast hn
    have hp : (M:ℝ) ≤ (↑(M^2 : ℕ):ℝ) := by push_cast; nlinarith
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hp
  · have h := readThree_L2_left hn (value (M^2) u) (value M z) (fun j i k=>W i j k) hA hC
    have hs : (∑ j, ∑ i, ∑ k, ‖W i j k‖^2)=S := sum_comm.trans hS₁
    rw [hs] at h
    simpa only [readThree_swap (value (M^2) u)] using h
  · have h := readThree_L2_left hn (value (M^2) u) (value M v) (fun k i j=>W i j k) hA hB
    have hs : (∑ k, ∑ i, ∑ j, ‖W i j k‖^2)=S := by
      rw [sum_comm]
      exact (sum_congr rfl fun _ _ =>sum_comm).trans hS₁
    rw [hs] at h
    simpa only [readThree_rotate (value (M^2) u)] using h

private theorem axisRead_biv_continuous {n m : ℕ} (a : Index n→Index m→E) :
    Continuous (fun z : ℝ×ℝ => axisRead n (fun i=>axisRead m (a i) z.1) z.2) := by
  unfold axisRead
  have hValue (q : ℕ) (j : Index q) : Continuous (fun x=>value q x j) := by
    unfold value readRow datumWeight
    exact continuous_finsetSum _ fun i _ => (cont_mode i).mul continuous_const
  exact continuous_finsetSum _ fun i _ => ((hValue n i).comp continuous_snd).smul
    (continuous_finsetSum _ fun j _ => ((hValue m j).comp continuous_fst).smul continuous_const)

set_option maxHeartbeats 690000 in
private theorem axisRead_double_L2 {n m : ℕ} (hn : 0<n) (hm : 0<m)
    (a : Index n→Index m→E) :
    (∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1,
      ‖axisRead n (fun i=>axisRead m (a i) y) x‖^2) ≤
      (16/((n:ℝ)*m))*(∑ i, ∑ j, ‖a i j‖^2) := by
  let b := fun y x => ‖axisRead n (fun i=>axisRead m (a i) y) x‖^2
  have hb : Continuous (uncurry b) := (axisRead_biv_continuous a).norm.pow 2
  have hbc : Continuous (fun y => ∫ x in (0:ℝ)..1, b y x) := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),← integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous hb isCompact_Icc
  let R := fun y => (4/(n:ℝ))*(∑ i, ‖axisRead m (a i) y‖^2)
  have hR : Continuous R :=
    continuous_const.mul (continuous_finsetSum univ fun i _ => (axisRead_continuous m (a i)).norm.pow 2)
  calc
    _ ≤ ∫ y in (0:ℝ)..1,R y :=
      intervalIntegral.integral_mono_on (by norm_num) (hbc.intervalIntegrable _ _)
        (hR.intervalIntegrable _ _) (fun y _ => axisRead_L2 hn _)
    _ ≤ _ := by
      unfold R
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum
        (f:=fun i y=>‖axisRead m (a i) y‖^2)
        (fun i _ => ((axisRead_continuous m (a i)).norm.pow 2).intervalIntegrable _ _)]
      refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => axisRead_L2 hm (a i)) (by positivity)).trans_eq ?_
      rw [← mul_sum]
      ring

set_option maxHeartbeats 750000 in
/-- The literal angular derivative at 1/2 and its two-coordinate
Lebesgue L² estimate. The n=M^2 clock order pays the slope factor. -/
theorem actual_fitted_angular_L2 (p : ℕ) (Q : Cube p→E) :
    let M := (2^p:ℕ)
    let D := fun u v =>
      rowEval (tensor p (value (M^2) u) (value M v) (slopeMid M)) Q
    (∀ u v, HasDerivAt (fittedValue p Q u v) (D u v) (1/2)) ∧
    (∫ v in (0:ℝ)..1, ∫ u in (0:ℝ)..1, ‖D u v‖^2) ≤
      (256/(M:ℝ))*(∑ j, ‖Q j‖^2) := by
  intro M D
  have hn : 0<M := by unfold M; positivity
  have hn0 : 0<M^2 := pow_pos hn _
  let W := fun (i : Clock p) (j k : Axis p) => Q (i,j,k)
  let a := fun i j => ∑ k, slopeMid M k • W i j k
  have hD (u v : ℝ) : D u v=axisRead (M^2) (fun i=>axisRead M (a i) v) u := by
    rw [show D u v=rowEval (tensor p (value (M^2) u) (value M v) (slopeMid M)) Q from rfl, cube_layout]
    rfl
  constructor
  · intro u v
    rw [show fittedValue p Q u v=axisRead M
      (fun k=>∑ i,value (M^2) u i • (∑ j,value M v j • W i j k)) from by
        funext z; unfold fittedValue; rw [cube_layout,readThree_rotate]; rfl]
    have h := axisRead_hasDerivMid hn (fun k=>∑ i,value (M^2) u i • (∑ j,value M v j • W i j k))
    have hEq : (∑ k, slopeMid M k • (∑ i,value (M^2) u i • (∑ j,value M v j • W i j k))) = D u v := by
      rw [show D u v=rowEval (tensor p (value (M^2) u) (value M v) (slopeMid M)) Q from rfl,
        cube_layout,readThree_rotate]
      rfl
    rwa [hEq] at h
  · simp_rw [hD]
    refine (axisRead_double_L2 hn0 hn a).trans ?_
    have hSlope := pow_le_pow_left₀ (normRow_nn _) (slopeMid_bound M hn) 2
    have hA : (∑ i, ∑ j, ‖a i j‖^2) ≤ (4*(M:ℝ))^2*(∑ j, ‖Q j‖^2) := by
      simp only [Fintype.sum_prod_type]
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      exact (weighted_read_sq (slopeMid M) (W i j)).trans
        (mul_le_mul_of_nonneg_right hSlope (sum_nonneg fun _ _=>sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left hA (by positivity)).trans_eq (by push_cast; field_simp; ring)

end Euclid

/-- The exact absolute sum for the actual executed initial affine row. -/
theorem actual_rootMatrix_absolute_row_sum {p : ℕ} (hp : 1≤p) (i : Clock p) :
    (∑ j, |ColdStartV13.ComparisonTableTree.rootMatrix p i j|)≤(1/2:ℝ)^2 := by
  let M := (2^p:ℕ)
  let e : Grid (ColdStartV13.VisitController.gridN p) ≃ Clock p :=
    finCongr (by rw [ColdStartV13.VisitController.order_gridN p hp])
  have hm : 2≤M := by simpa only [M,pow_one] using Nat.pow_le_pow_right (by decide : 0<2) hp
  have ho : order (ColdStartV13.VisitController.gridN p)=M^2 :=
    ColdStartV13.VisitController.order_gridN p hp
  have hv : node (M^2) i∈Icc (0:ℝ) 1 := node_mem_unitInterval _ _
  refine le_trans ?_ (initial_absolute_row_sum hm ho hv)
  apply le_of_eq
  symm
  refine Fintype.sum_equiv e _ _ fun j=>?_ 
  unfold ColdStartV13.ComparisonTableTree.rootMatrix
  rw [ColdStartV13.VisitController.rootCoeff_exact hp]
  rfl

/-- Reachable-table absolute row sum with the manuscript's rδ
factor retained, and an explicit q-dependent constant. -/
theorem actual_scheduled_local_absolute_row_sum {A K s k : ℕ} {z : Row}
    (P : Parameters A K s 112) (hA : 18≤A) (row : Actual A K s k z)
    (hk : k<K/2) (j : Cube (s*A)) :
    (∑ l, |coefficient (s*A) z.r z.δ (z.ρ (q A K)) (bits A K s) j l|) ≤
      (896/(q A K)^5)*(z.r*z.δ) := by
  let p := s*A
  let Q := q A K
  let L : ℝ := bits A K s
  let R := z.ρ Q
  let w := coefficient p z.r z.δ R L j
  have hMade := row.made P hA hk
  have hR := (hMade.sizes P hk).2.2.2.2.1
  have hSize := scheduled_localSize P hA hMade hk j
  have hN : normRow w≤112*(z.r*z.δ)/(R^2*L) := hSize
  have hQ : 0<Q := P.q_range.1
  have hL : (1:ℝ)≤L := by
    have hk' : (16:ℝ)≤K := by exact_mod_cast P.large
    nlinarith [P.bits_sq]
  have hR0 : 0<R := (sq_pos_of_pos hQ).trans_le hR
  have hRQ : Q^4≤R^2 := by
    simpa only [← pow_mul, show (2:ℕ)*2=4 by decide] using
      pow_le_pow_left₀ (sq_nonneg Q) hR 2
  have hCard : (Fintype.card (Cube p):ℝ)≤8*Q⁻¹ := by
    have hn₀ : 0 < Precision.n A K := by unfold Precision.n M₀; exact pow_pos (pow_pos (by have := P.large; omega) _) _
    have hn : (1:ℝ)≤Precision.n A K := by exact_mod_cast (show 1≤Precision.n A K from hn₀)
    have hnq : (Precision.n A K:ℝ) ≤ Q⁻¹ := by
      change (Precision.n A K:ℝ) ≤ (((Precision.n A K:ℝ)^K)⁻¹)⁻¹
      rw [inv_inv]
      simpa only [pow_one] using pow_le_pow_right₀ hn (show 1≤K by have := P.large; omega)
    have h := card_cube_le p
    have hh : (2^p:ℕ)^4=Precision.n A K := by unfold Precision.n p; rw [M₀_dyadic P.dyadic]
    rw [hh] at h
    exact (by exact_mod_cast h : (Fintype.card (Cube p):ℝ)≤8*(Precision.n A K:ℝ)).trans
      (mul_le_mul_of_nonneg_left hnq (by norm_num))
  have hτ : 0≤z.r*z.δ := mul_nonneg ((pow_nonneg P.q_range.1.le _).trans (hMade.sizes P hk).1)
    (by linarith [(hMade.sizes P hk).2.2.1])
  calc
    _ ≤ ∑ _l : Cube p, normRow w := sum_le_sum fun l _=>abs_coordinate_le_row w l
    _ = (Fintype.card (Cube p):ℝ)*normRow w := by simp
    _ ≤ (8*Q⁻¹)*(112*(z.r*z.δ)/(R^2*L)) :=
      mul_le_mul hCard hN (normRow_nn _) (by positivity)
    _ ≤ (8*Q⁻¹)*(112*(z.r*z.δ)/Q^4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (hRQ.trans (le_mul_of_one_le_right (sq_nonneg R) hL))
    _ = _ := by change _=(896/Q^5)*(z.r*z.δ); field_simp [hQ.ne']; ring

end
end ColdStartV13.VisitCoefficientNorms
