import ColdStartV13.LocalResidualNodes
import ColdStartV13.VisitFittedLocal
import ColdStartV13.InitialFitSup
import ColdStartV13.InitialFittedObservations
import ColdStartV13.ComparisonTableBounds

/-! Absolute coefficients of the actual initial and local clocks and
their actual time derivatives, as in the last sentence of §4. -/
namespace ColdStartV13.VisitClockAbsoluteBudget
open Set Finset MeasureTheory Polynomial
open ColdStartV13.Quadrature ColdStartV13.QuadratureTail ColdStartV13.QuadratureFit
open ColdStartV13.QuadratureFitTransfer ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.VisitValidity ColdStartV13.VisitCoefficients ColdStartV13.VisitFittedLocal
open ColdStartV13.VisitController ColdStartV13.Precision ColdStartV13.ComparisonTableBounds
open ColdStartV13.LocalResidualNodes (gRate gRow_hasDerivAt)
open ColdStartV13.ComparisonTableTree (rootRadius)
open private prim_hasDerivAt from ColdStartV13.LocalResidualNodes
open private deltaGrid sampleEnergy_le from ColdStartV13.QuadratureFitTransfer
open private rowEval_add rowEval_sub rowEval_smul from ColdStartV13.VisitFittedLocal
open private normRow_euclidean d_bound zd_bound g_bound tensor_le sqrt_order_sq unit_zero unit_one unit_mid
  from ColdStartV13.VisitCoefficients
open scoped BigOperators

noncomputable section

theorem modeSlope_uniform (j : ℕ) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    |modeSlope j x|≤2*(j:ℝ)^2 := by
  have hs := Polynomial.Chebyshev.T_derivative_mem_span_T (R:=ℝ) j
  obtain ⟨f,hf,he⟩ := Submodule.mem_span_set.mp hs
  have heD : (∑ p ∈ f.support, f p • p)=Polynomial.derivative (Polynomial.Chebyshev.T ℝ (j:ℤ)) := by
    exact he
  have hev (x : ℝ) :
      (Polynomial.derivative (Polynomial.Chebyshev.T ℝ (j:ℤ))).eval (1-2*x) =
        ∑ p ∈ f.support, (f p:ℝ)*p.eval (1-2*x) := by
    rw [← heD,Polynomial.eval_finsetSum]
    simp only [nsmul_eq_mul,Polynomial.eval_mul,Polynomial.eval_natCast]
  have hf1 : ∑ p ∈ f.support, (f p:ℝ)=(j:ℝ)^2 := by
    have h := hev 0
    simp only [mul_zero,sub_zero,Polynomial.Chebyshev.derivative_T_eval_one,Int.cast_natCast] at h
    rw [h]
    exact sum_congr rfl fun p hp => by
      obtain ⟨k,hk,rfl⟩ := hf hp
      simp
  unfold modeSlope
  rw [abs_mul,abs_of_nonpos (by norm_num : (-2:ℝ)≤0),neg_neg,hev]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← hf1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  obtain ⟨k,hk,rfl⟩ := hf hp
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  simpa only [mode,mul_one] using
    mul_le_mul_of_nonneg_left (abs_mode_le_one k hx) (Nat.cast_nonneg (α:=ℝ) (f (Polynomial.Chebyshev.T ℝ (k:ℤ))))

def slopeRow (n : ℕ) (u : ℝ) := readRow n (fun j=>modeSlope j u)

theorem slopeRow_uniform {n : ℕ} (hn : 0<n) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    normRow (slopeRow n u)≤4*(n:ℝ)^2 := by
  apply (sq_le_sq₀ (normRow_nn _) (by positivity)).mp
  refine (readRow_sq _ hn _).trans ?_
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hs : (∑ j ∈ range (n+1), (modeSlope j u)^2) ≤ ((n:ℝ)+1)*(2*(n:ℝ)^2)^2 := by
    calc
      _ ≤ ∑ j ∈ range (n+1), (2*(n:ℝ)^2)^2 := by
        apply sum_le_sum
        intro j hj
        rw [←sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((modeSlope_uniform j hu).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
            (show (j:ℝ)≤n by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)) _) (by norm_num))) _
      _ = _ := by simp
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0≤2/(n:ℝ))).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith only [mul_nonneg (show 0≤(n:ℝ)-1 by linarith) (show 0≤(n:ℝ)^4 by positivity)]

private theorem value_hasDerivAt (n : ℕ) (i : Index n) (u : ℝ) :
    HasDerivAt (fun t=>value n t i) (slopeRow n u i) u := by
  unfold slopeRow value readRow datumWeight
  exact HasDerivAt.fun_sum fun j _=>(mode_hasDerivAt j u).mul_const _

def dRate (p : ℕ) (R u : ℝ) : Cube p→ℝ :=
  tensor p (slopeRow ((2^p)^2) u) (integ (2^p) (gradeWeight p R) 1) (value (2^p) (1/2))

def zdRate (p : ℕ) (R u : ℝ) : Cube p→ℝ :=
  tensor p (value ((2^p)^2) u) (integ (2^p) (gradeWeight p R) 1) (slopeMid (2^p))

private theorem d_row_rate (p : ℕ) (R u : ℝ) (j : Cube p) :
    HasDerivAt (fun t=>dRow p R t 1 (1/2) j) (dRate p R u j) u :=
  (((value_hasDerivAt ((2^p)^2) j.1 u).mul_const _).mul_const _)

private theorem zd_row_rate (p : ℕ) (R u : ℝ) (j : Cube p) :
    HasDerivAt (fun t=>zdRow p R t j) (zdRate p R u j) u :=
  (((prim_hasDerivAt ((2^p)^2) j.1 u).mul_const _).mul_const _)

def cCoeff (p : ℕ) (r δ R L u : ℝ) : Cube p→ℝ :=
  (-(r)) • dRow p R 0 1 (1/2)-(δ/(R^2/L)) • zdRow p R u

def gCoeff (p : ℕ) (δ u : ℝ) : Cube p→ℝ := δ • gRow p u

def c0Coeff (p : ℕ) (r δ R L u : ℝ) : Cube p→ℝ :=
  cCoeff p r δ R L u + r • dRow p R u 1 (1/2)

def cVelocity (p : ℕ) (δ R L u : ℝ) : Cube p→ℝ :=
  (-(δ/(R^2/L))) • zdRate p R u

def gVelocity (p : ℕ) (δ u : ℝ) : Cube p→ℝ := δ • gRate p u

def c0Velocity (p : ℕ) (r δ R L u : ℝ) : Cube p→ℝ :=
  cVelocity p δ R L u + r • dRate p R u

/-- Absolute coefficient rows are of the actual clock components,
including the added-back initial impulse of the zero-gain clock. -/
theorem exact_clock_path_coeffs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (r δ R L u : ℝ) (W G : E) (Q : Cube p→E) :
    fittedC p r δ R L W Q u=W+rowEval (cCoeff p r δ R L u) Q ∧
    fittedG p δ G Q u=G+rowEval (gCoeff p δ u) Q ∧
    fittedC p r δ R L W Q u+r • rowEval (dRow p R u 1 (1/2)) Q =
      W+rowEval (c0Coeff p r δ R L u) Q := by
  have hC : fittedC p r δ R L W Q u=W+rowEval (cCoeff p r δ R L u) Q := by
    rw [fittedC,cCoeff,rowEval_sub,rowEval_smul,rowEval_smul,neg_smul]
    abel
  refine ⟨hC,?_,?_⟩
  · rw [fittedG,gCoeff,rowEval_smul]
  · rw [c0Coeff,rowEval_add,rowEval_smul,hC,add_assoc]

/-- Differentiating those exact readouts gives these same literal
coefficient arrays, not an unrelated polynomial velocity. -/
theorem exact_clock_velocity_coeffs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (r δ R L u : ℝ) (W G : E) (Q : Cube p→E) :
    HasDerivAt (fittedC p r δ R L W Q) (rowEval (cVelocity p δ R L u) Q) u ∧
    HasDerivAt (fittedG p δ G Q) (rowEval (gVelocity p δ u) Q) u ∧
    HasDerivAt (fun t=>fittedC p r δ R L W Q t+r • rowEval (dRow p R t 1 (1/2)) Q)
      (rowEval (c0Velocity p r δ R L u) Q) u := by
  have hc : HasDerivAt (fun t=>rowEval (zdRow p R t) Q) (rowEval (zdRate p R u) Q) u :=
    HasDerivAt.fun_sum fun j _=>(zd_row_rate p R u j).smul_const (Q j)
  have hg : HasDerivAt (fun t=>rowEval (gRow p t) Q) (rowEval (gRate p u) Q) u :=
    HasDerivAt.fun_sum fun j _=>(gRow_hasDerivAt p j u).smul_const (Q j)
  have hd : HasDerivAt (fun t=>rowEval (dRow p R t 1 (1/2)) Q) (rowEval (dRate p R u) Q) u :=
    HasDerivAt.fun_sum fun j _=>(d_row_rate p R u j).smul_const (Q j)
  have Hc := ((hc.const_smul (δ/(R^2/L))).const_sub (W-r • rowEval (dRow p R 0 1 (1/2)) Q))
  have Hg := (hg.const_smul δ).const_add G
  have H0 := Hc.add (hd.const_smul r)
  have hc' : rowEval (cVelocity p δ R L u) Q =
      -(δ/(R^2/L)) • rowEval (zdRate p R u) Q := by
    simp only [rowEval,cVelocity,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,neg_smul]
  have hg' : rowEval (gVelocity p δ u) Q = δ • rowEval (gRate p u) Q := by
    simp only [rowEval,gVelocity,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]
  have h0' : rowEval (c0Velocity p r δ R L u) Q =
      rowEval (cVelocity p δ R L u) Q + r • rowEval (dRate p R u) Q := by
    simp only [rowEval,c0Velocity,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,
      Finset.smul_sum,Finset.sum_add_distrib]
  refine ⟨?_,?_,?_⟩
  · rw [hc',neg_smul]; exact Hc
  · rw [hg']; exact Hg
  · rw [h0',hc',neg_smul]; exact H0

private theorem L1_from_row {I : Type*} [Fintype I] (a : I→ℝ) :
    (∑ i, |a i|)≤(Fintype.card I:ℝ)*normRow a := by
  exact (sum_le_sum (fun i _ => abs_coordinate_le_row a i)).trans_eq (by simp)

set_option maxHeartbeats 800000 in
/-- Quantitative absolute-sum bound for all three local clock
readouts and all three rates, uniform throughout the source window.
The dependence on the radius ratio matches the source geometric cap. -/
theorem clock_coeff_abs_budget {p : ℕ} {r δ R L u : ℝ}
    (hr : 0≤r) (hrδ : r≤2*δ) (hδ : 0≤δ) (hR : 0<R) (hL : 1≤L)
    (hα : ((2^p:ℕ):ℝ)*alpha p R≤L) (hu : u∈Icc (0:ℝ) 1) :
    let H := (Fintype.card (Cube p):ℝ)*48*δ*
      ((1+L)^2*(1+((2^p:ℕ):ℝ))^4*(1+(R^2)⁻¹))
    (∑ j, |cCoeff p r δ R L u j|)≤H ∧
    (∑ j, |gCoeff p δ u j|)≤H ∧
    (∑ j, |c0Coeff p r δ R L u j|)≤H ∧
    (∑ j, |cVelocity p δ R L u j|)≤H ∧
    (∑ j, |gVelocity p δ u j|)≤H ∧
    (∑ j, |c0Velocity p r δ R L u j|)≤H := by
  intro H
  let M : ℝ := (2^p:ℕ)
  let B := (1+L)^2*(1+M)^4*(1+(R^2)⁻¹)
  have hM : 1≤M := by dsimp [M]; exact_mod_cast (show 1≤(2^p:ℕ) from Nat.one_le_pow _ _ (by decide))
  have hn : 0<(2^p:ℕ) := by positivity
  have hn0 : 0<((2^p)^2:ℕ) := by positivity
  have hL0 : 0<L := by linarith
  have hL2 : L^2≤(1+L)^2 := by nlinarith
  have hML : M≤(1+M)^4 := by
    refine (show M≤1+M by linarith).trans ?_
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1≤1+M) (show 1≤4 by decide)
  have hM4 : M^4≤(1+M)^4 := pow_le_pow_left₀ (by linarith) (by linarith) _
  have hRnn : 0≤(R^2)⁻¹ := by positivity
  have hR1 : 1≤1+(R^2)⁻¹ := by linarith
  have hM1 : 1≤(1+M)^4 := one_le_pow₀ (by linarith)
  have hB12 : (1+L)^2≤B := by
    unfold B
    have h : 1≤(1+M)^4*(1+(R^2)⁻¹) := by
      exact one_le_mul_of_one_le_of_one_le hM1 hR1
    rw [mul_assoc]
    exact le_mul_of_one_le_right (sq_nonneg _) h
  have hB1 : 1≤B := (show (1:ℝ)≤(1+L)^2 by nlinarith).trans hB12
  have hBL : L≤B := (show L≤(1+L)^2 by nlinarith).trans hB12
  have hBR : L^2*(R^2)⁻¹≤B := by
    unfold B
    rw [mul_assoc]
    have hI : (R^2)⁻¹≤(1+M)^4*(1+(R^2)⁻¹) := by
      exact (le_mul_of_one_le_left hRnn hM1).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    exact mul_le_mul hL2 hI hRnn (sq_nonneg _)
  have hBMR : L^2*M*(R^2)⁻¹≤B := by
    unfold B
    exact mul_le_mul (mul_le_mul hL2 hML (by positivity) (sq_nonneg _)) (by linarith) hRnn (by positivity)
  have hBM4 : M^4*L≤B := by
    unfold B
    have h := mul_le_mul (show L≤(1+L)^2 by nlinarith) hM4 (by positivity) (sq_nonneg _)
    rw [mul_comm]
    exact h.trans (le_mul_of_one_le_right (by positivity) hR1)
  have hS : 1≤√M := by exact Real.le_sqrt_of_sq_le (by simpa using hM)
  have hd (w : ℝ) (hw : w∈Icc (0:ℝ) 1) : normRow (dRow p R w 1 (1/2))≤8*L :=
    (d_bound hL0.le hα hw unit_one unit_mid).trans (div_le_self (by positivity) hS)
  have hzd : normRow (zdRow p R u)≤16*L :=
    (zd_bound hL0.le hα hu).trans (div_le_self (by positivity) hS)
  have hg : normRow (gRow p u)≤16 := (g_bound hu).trans (div_le_self (by norm_num) hM)
  have hdr : normRow (dRate p R u)≤16*M^4*L := by
    have hi : normRow (integ (2^p) (gradeWeight p R) 1)≤2*L :=
      (integ_bound _ hn unit_one (grade_cont p R) (fun _ h => grade_bound hα h) hL0.le
        ).trans (div_le_self (by positivity) hS)
    have h := tensor_le p (slopeRow_uniform hn0 hu) hi (value_bound _ hn unit_mid)
    change normRow (dRate p R u) ≤ _ at h
    exact h.trans_eq (by unfold M; push_cast; ring)
  have hzdr : normRow (zdRate p R u)≤16*L*M := by
    have h := tensor_le p (value_bound _ hn0 hu)
      (integ_bound _ hn unit_one (grade_cont p R) (fun _ h => grade_bound hα h) hL0.le)
      (slopeMid_bound _ hn)
    change normRow (zdRate p R u)≤2*(2*L/√M)*(4*M) at h
    exact h.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_self (by positivity : 0≤2*L) hS) (by norm_num))
      (by positivity)).trans_eq (by ring))
  have hgr : normRow (gRate p u)≤16 := by
    unfold gRate
    exact (normRow_sub _ _).trans ((add_le_add
      (tensor_le p (value_bound _ hn0 hu) (value_bound _ hn unit_zero) (value_bound _ hn unit_mid))
      (tensor_le p (value_bound _ hn0 hu) (value_bound _ hn unit_one) (value_bound _ hn unit_mid))).trans_eq (by norm_num))
  let π := δ/(R^2/L)
  have hπ : 0≤π := by unfold π; positivity
  have h1 (w : ℝ) (hw : w∈Icc (0:ℝ) 1) :
      normRow (r • dRow p R w 1 (1/2))≤16*δ*B := by
    rw [normRow_smul,abs_of_nonneg hr]
    refine (mul_le_mul hrδ ((hd w hw).trans (mul_le_mul_of_nonneg_left hBL (by norm_num)))
      (normRow_nn _) (by positivity)).trans_eq ?_
    ring
  have h2 : normRow (π • zdRow p R u)≤16*δ*B := by
    rw [normRow_smul,abs_of_nonneg hπ]
    refine (mul_le_mul_of_nonneg_left hzd hπ).trans ?_
    rw [show π*(16*L)=16*δ*(L^2*(R^2)⁻¹) by unfold π; field_simp]
    exact mul_le_mul_of_nonneg_left hBR (by positivity)
  have h3 : normRow (gCoeff p δ u)≤16*δ*B := by
    rw [gCoeff,normRow_smul,abs_of_nonneg hδ]
    exact (mul_le_mul_of_nonneg_left hg hδ).trans (by nlinarith [mul_le_mul_of_nonneg_left hB1 hδ])
  have h4 : normRow (cVelocity p δ R L u)≤16*δ*B := by
    rw [cVelocity,normRow_smul,abs_neg,abs_of_nonneg hπ]
    refine (mul_le_mul_of_nonneg_left hzdr hπ).trans ?_
    rw [show π*(16*L*M)=16*δ*(L^2*M*(R^2)⁻¹) by unfold π; field_simp]
    exact mul_le_mul_of_nonneg_left hBMR (by positivity)
  have h5 : normRow (gVelocity p δ u)≤16*δ*B := by
    rw [gVelocity,normRow_smul,abs_of_nonneg hδ]
    exact (mul_le_mul_of_nonneg_left hgr hδ).trans (by nlinarith [mul_le_mul_of_nonneg_left hB1 hδ])
  have h6 : normRow (r • dRate p R u)≤32*δ*B := by
    rw [normRow_smul,abs_of_nonneg hr]
    have hh : 16*M^4*L≤16*B := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hBM4 (by norm_num)
    exact (mul_le_mul hrδ (hdr.trans hh) (normRow_nn _) (by positivity)).trans_eq (by ring)
  have hc : normRow (cCoeff p r δ R L u)≤32*δ*B := by
    unfold cCoeff
    rw [neg_smul]
    refine (normRow_sub _ _).trans ?_
    rw [normRow_euclidean (-(r • dRow p R 0 1 (1/2))),WithLp.toLp_neg,norm_neg,← normRow_euclidean]
    exact (add_le_add (h1 0 unit_zero) h2).trans_eq (by ring)
  have h0 : normRow (c0Coeff p r δ R L u)≤48*δ*B :=
    (normRow_add _ _).trans ((add_le_add hc (h1 u hu)).trans_eq (by ring))
  have h0' : normRow (c0Velocity p r δ R L u)≤48*δ*B :=
    (normRow_add _ _).trans ((add_le_add h4 h6).trans_eq (by ring))
  have hb' : 0≤δ*B := by positivity
  have hBFin (w : Cube p→ℝ) (hw : normRow w≤48*δ*B) : (∑ j, |w j|)≤H :=
    (L1_from_row w).trans ((mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by unfold H B M; ring))
  exact ⟨hBFin _ (hc.trans (by nlinarith only [hb'])),hBFin _ (h3.trans (by nlinarith only [hb'])),
    hBFin _ h0,hBFin _ (h4.trans (by nlinarith only [hb'])),
    hBFin _ (h5.trans (by nlinarith only [hb'])),hBFin _ h0'⟩


private def initialPrimitiveCoeff (n M : ℕ) (t : ℝ) (i : Grid n) : ℝ :=
  -(∫ v in (0:ℝ)..t, (weightedFit n M (deltaGrid i)).eval (v/(1/2)))

private def initialVelocityCoeff (n M : ℕ) (t : ℝ) (i : Grid n) : ℝ :=
  - (weightedFit n M (deltaGrid i)).eval (t/(1/2))

private theorem initial_read (n M : ℕ) (s : ℝ) (h : Grid n→ℝ) :
    (∑ i, initialPrimitiveCoeff n M s i*h i) =
      -(∫ v in (0:ℝ)..s, fitFunction n M h (v/(1/2))) := by
  unfold initialPrimitiveCoeff fitFunction
  simp only [smul_eq_mul]
  rw [intervalIntegral.integral_finsetSum (f:=fun i v=> (weightedFit n M (deltaGrid i)).eval (v/(1/2))*h i)
    (fun i _ => ((((Polynomial.continuous _).comp (continuous_id.div_const _))).mul continuous_const).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_mul_const,neg_mul,Finset.sum_neg_distrib]

/-- Actual initial B path and its physical-time rate, with no change to
the weighted least-squares coefficients or the original interval. -/
theorem initial_path_velocity_absolute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n M : ℕ} (hM : 2≤M) (ho : order n=M^2)
    (Z : E) (h : Grid n→E) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    (Z-ColdStartV13.InitialFittedObservations.forcePrimitive M h t =
        Z+∑ i, initialPrimitiveCoeff n M t i • h i) ∧
    HasDerivAt (fun s=>Z-ColdStartV13.InitialFittedObservations.forcePrimitive M h s)
      (∑ i, initialVelocityCoeff n M t i • h i) t ∧
    (∑ i, |initialPrimitiveCoeff n M t i|)≤1/2 ∧
    (∑ i, |initialVelocityCoeff n M t i|)≤4*(M:ℝ) := by
  let P := fun s => fitFunction n M h (s/(1/2))
  have hP : Continuous P := (continuous_iff_continuousAt.mpr
      (fun x => (fitFunction_hasDerivAt n M h x).continuousAt)).comp (continuous_id.div_const _)
  have hfit (w : Grid n→ℝ) (s : ℝ) : fitFunction n M w s=(weightedFit n M w).eval s :=
    map_fitFunction hM ho (ContinuousLinearMap.id ℝ ℝ) w s
  let ξ := t/(1/2)
  have hξ : ξ∈Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 (by norm_num),by dsimp [ξ]; linarith [ht.2]⟩
  have hsgn (c : Grid n→ℝ) :
      ∃ w : Grid n→ℝ, (∀ j, ‖w j‖≤1) ∧ (∀ j, c j*w j=|c j|) := by
    refine ⟨fun j=>if 0≤c j then 1 else -1,?_,?_⟩
    · intro j; by_cases hj : 0≤c j <;> simp [hj]
    · intro j
      by_cases hj : 0≤c j
      · simp [hj,abs_of_nonneg hj]
      · simp [hj,abs_of_neg (lt_of_not_ge hj)]
  refine ⟨?_,?_,?_,?_⟩
  · unfold ColdStartV13.InitialFittedObservations.forcePrimitive fitFunction initialPrimitiveCoeff
    rw [intervalIntegral.integral_finsetSum
      (f:=fun i v=>(weightedFit n M (deltaGrid i)).eval (v/(1/2)) • h i)
      (fun i _ => (((Polynomial.continuous _).comp (continuous_id.div_const _)).smul continuous_const
        ).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_smul_const,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg]
  · have hd := intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=t)
      (hP.intervalIntegrable 0 t) hP.aestronglyMeasurable.stronglyMeasurableAtFilter hP.continuousAt
    have he : (∑ i, initialVelocityCoeff n M t i • h i) = -P t := by
      simp only [initialVelocityCoeff,P,fitFunction,neg_smul,Finset.sum_neg_distrib]
    rw [he]
    exact hd.const_sub Z
  · obtain ⟨w,hw,ha⟩ := hsgn (initialPrimitiveCoeff n M t)
    have hE := sampleEnergy_le w (by norm_num : (0:ℝ)≤1) (fun i => by simpa only [Real.norm_eq_abs] using hw i)
    have hp := weightedFit_primitive_stability w hM ho hξ.1 hξ.2
    have hq := hp.trans ((Real.sqrt_le_sqrt hE).trans_eq (by norm_num : Real.sqrt (1^2:ℝ)=1))
    have heq : (∑ i, initialPrimitiveCoeff n M t i*w i) =
        -(1/2:ℝ)*(∫ v in (0:ℝ)..ξ, (weightedFit n M w).eval v) := by
      rw [initial_read,intervalIntegral.integral_comp_div (fitFunction n M w) (by norm_num),zero_div]
      simp_rw [hfit]
      simp only [smul_eq_mul,ξ]
      ring
    calc
      _ = ∑ i, initialPrimitiveCoeff n M t i*w i := sum_congr rfl fun i _=>(ha i).symm
      _ ≤ |-(1/2:ℝ)*(∫ v in (0:ℝ)..ξ, (weightedFit n M w).eval v)| :=
        heq.le.trans (le_abs_self _)
      _ ≤ _ := by
        rw [abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
        exact (mul_le_mul_of_nonneg_left hq (by norm_num)).trans_eq (by norm_num)
  · obtain ⟨w,hw,ha⟩ := hsgn (initialVelocityCoeff n M t)
    have hh := ColdStartV13.InitialFitSup.fitFunction_sup hM ho w (by norm_num : (0:ℝ)≤1) hw hξ
    have hr : (∑ i, initialVelocityCoeff n M t i*w i)= -(fitFunction n M w ξ) := by
      simp only [initialVelocityCoeff,fitFunction,ξ,neg_mul,smul_eq_mul,Finset.sum_neg_distrib]
    calc
      _ = ∑ i, initialVelocityCoeff n M t i*w i := sum_congr rfl fun i _=>(ha i).symm
      _ = -(fitFunction n M w ξ) := hr
      _ ≤ ‖fitFunction n M w ξ‖ := by rw [Real.norm_eq_abs]; exact neg_le_abs _
      _ ≤ _ := by simpa only [mul_one] using hh

/-- Apply the six genuine clock-row bounds with the reachable source geometry.
This explicit polynomial in q⁻¹ witnesses the manuscript's O_q(δ). -/
theorem scheduled_clock_coeff_abs_budget {A K s k : ℕ} {z : Row}
    (P : Parameters A K s 112) (hA : 18≤A) (row : Actual A K s k z) (hk : k<K/2)
    {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    let Q := q A K
    let p := s*A
    let R := z.ρ Q
    let L : ℝ := bits A K s
    let H := 49152*z.δ/Q^11
    (∑ j, |cCoeff p z.r z.δ R L u j|)≤H ∧
    (∑ j, |gCoeff p z.δ u j|)≤H ∧
    (∑ j, |c0Coeff p z.r z.δ R L u j|)≤H ∧
    (∑ j, |cVelocity p z.δ R L u j|)≤H ∧
    (∑ j, |gVelocity p z.δ u j|)≤H ∧
    (∑ j, |c0Velocity p z.r z.δ R L u j|)≤H := by
  intro Q p R L H
  let M : ℝ := (2^p:ℕ)
  let J := Q⁻¹
  have hq : 0<Q := P.q_range.1
  have hJ : 1≤J := by unfold J; exact (one_le_inv₀ hq).mpr (by linarith [P.q_range.2])
  have hd := row.made P hA hk
  obtain ⟨hr,hr1,hδ,_,hR,hR1⟩ := hd.sizes P hk
  obtain ⟨hα,_⟩ := scheduled_precision P hA hR hR1
  have hL : 1≤L := by have hh : (16:ℝ)≤K := by exact_mod_cast P.large
                      nlinarith [P.bits_sq]
  have hn₀ : 0<Precision.n A K := by
    unfold Precision.n M₀
    exact pow_pos (pow_pos (by have := P.large; omega) _) _
  have hn : (1:ℝ)≤Precision.n A K := by exact_mod_cast (show 1≤Precision.n A K from hn₀)
  have hnq : (Precision.n A K:ℝ)≤J := by
    unfold J Q q
    rw [inv_inv]
    simpa only [pow_one] using pow_le_pow_right₀ hn (show 1≤K by have := P.large; omega)
  have hM : M≤J := by
    unfold M p
    rw [← M₀_dyadic P.dyadic]
    exact (by
      unfold Precision.n
      exact_mod_cast (Nat.le_self_pow (by decide : 4≠0) (M₀ A K)) :
        (M₀ A K:ℝ)≤Precision.n A K).trans hnq
  have hLJ : L≤J := by
    refine le_trans ?_ hnq
    apply le_trans (show L≤(K:ℝ)^3 by dsimp [L]; exact_mod_cast bits_le P.large P.dyadic P.cutoff)
    change (K:ℝ)^3≤((K^A)^4:ℕ)
    push_cast
    rw [←pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1≤K by have := P.large; omega)) (by omega)
  have hCard : (Fintype.card (Cube p):ℝ)≤8*J := by
    have hc := card_cube_le p
    rw [show (2^p:ℕ)^4=Precision.n A K by unfold p Precision.n; rw [M₀_dyadic P.dyadic]] at hc
    exact (by exact_mod_cast hc : (Fintype.card (Cube p):ℝ)≤8*(Precision.n A K:ℝ)).trans
      (mul_le_mul_of_nonneg_left hnq (by norm_num))
  have hR' : 0<R := (sq_pos_of_pos hq).trans_le hR
  have hRJ : (R^2)⁻¹≤J^4 := by
    rw [show J^4=(Q^4)⁻¹ by unfold J; rw [inv_pow]]
    have hRQ : Q^4≤R^2 := calc
      Q^4 = (Q^2)^2 := by ring
      _ ≤ R^2 := pow_le_pow_left₀ (sq_nonneg Q) hR _
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0<Q^4) hRQ
  have hBound := clock_coeff_abs_budget (p:=p) (r:=z.r) (δ:=z.δ) (R:=R) (L:=L)
    ((pow_nonneg hq.le _).trans hr) (by linarith) (by linarith) hR' hL hα hu
  dsimp only at hBound
  have hU : (Fintype.card (Cube p):ℝ)*48*z.δ*((1+L)^2*(1+M)^4*(1+(R^2)⁻¹)) ≤ H := by
    have h₁ : (1+L)^2≤(2*J)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h₂ : (1+M)^4≤(2*J)^4 := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h₃ : 1+(R^2)⁻¹≤2*J^4 := by linarith [one_le_pow₀ (n:=4) hJ]
    have h₀ := mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity)) h₃
      (by positivity) (by positivity)
    have hA' : (Fintype.card (Cube p):ℝ)*48*z.δ≤8*J*48*z.δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCard (by norm_num)) (by linarith)
    refine (mul_le_mul hA' h₀ (by positivity) (by positivity)).trans_eq ?_
    unfold H J
    field_simp [hq.ne']
    ring
  exact ⟨hBound.1.trans hU,hBound.2.1.trans hU,hBound.2.2.1.trans hU,
    hBound.2.2.2.1.trans hU,hBound.2.2.2.2.1.trans hU,hBound.2.2.2.2.2.trans hU⟩
/-- On the actual initial signed root table, the source fitted B and its time
derivative have absolute-sum budgets uniform in the physical time. The denominator
q is only a bound on degree, not a change to the weighted interpolation. -/
theorem scheduled_initial_velocity_absolute {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {A K s : ℕ}
    (P : Parameters A K s 112)
    (F : ColdStartV13.ComparisonTableTree.Frame (s*A) (q A K) (bits A K s) E)
    (X Z : E) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) :
    let p := s*A
    let n := gridN p
    let e : Grid n ≃ Clock p := finCongr (by rw [order_gridN _ P.p_pos])
    let h := fun j : Grid n => F.force (rootRadius p (e j)) (F.rootSolve X Z (e j))
    (Z-ColdStartV13.InitialFittedObservations.forcePrimitive (2^p) h t =
        Z+∑ i, initialPrimitiveCoeff n (2^p) t i • h i) ∧
    HasDerivAt (fun x=>Z-ColdStartV13.InitialFittedObservations.forcePrimitive (2^p) h x)
      (∑ i, initialVelocityCoeff n (2^p) t i • h i) t ∧
    (∑ i, |initialPrimitiveCoeff n (2^p) t i|)≤1/2 ∧
    (∑ i, |initialVelocityCoeff n (2^p) t i|)≤4/(q A K) := by
  intro p n e h
  have hM : 2 ≤ (2^p:ℕ) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) P.p_pos
  have hMQ : ((2^p:ℕ):ℝ) ≤ (q A K)⁻¹ := by
    unfold q p
    rw [inv_inv, ← M₀_dyadic P.dyadic]
    have hMn : M₀ A K ≤ Precision.n A K := by
      exact Nat.le_self_pow (by decide : 4 ≠ 0) _
    have hn : (1:ℝ) ≤ Precision.n A K := by
      have hn' : 0 < Precision.n A K := by
        unfold Precision.n M₀
        exact pow_pos (pow_pos (by have := P.large; omega) _) _
      exact_mod_cast (show 1 ≤ Precision.n A K by omega)
    exact (show (M₀ A K:ℝ) ≤ Precision.n A K by exact_mod_cast hMn).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hn (show 1≤K by have := P.large; omega))
  obtain ⟨hB,hD,h1,h2⟩ := initial_path_velocity_absolute hM (order_gridN p P.p_pos) Z h ht
  have hMQ4 := mul_le_mul_of_nonneg_left hMQ (by norm_num : (0:ℝ)≤4)
  exact ⟨hB,hD,h1,h2.trans (by simpa only [div_eq_mul_inv] using hMQ4)⟩

end
end ColdStartV13.VisitClockAbsoluteBudget
