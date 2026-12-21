import ColdStartV13.QuadratureFit
import ColdStartV13.QuadratureTensor
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Initial least-squares fit: value and slope transfer

The manuscript's fit is the Fejér-weighted polynomial of degree less
than M₀, with quadrature order M₀². This file supplies a polynomial
inverse bound with harmless polynomial rather than sharp Markov
constants, then transfers the established Chebyshev truncation error.
-/

namespace ColdStartV13.QuadratureFitTransfer

open ColdStartV13.Quadrature ColdStartV13.QuadratureFit
open ColdStartV13.QuadratureTail ColdStartV13.QuadratureReconstruct ColdStartV13.QuadratureTensor
open Finset Set MeasureTheory Polynomial Polynomial.Chebyshev
noncomputable section

private theorem poly_to_modes (P : ℝ[X]) (M : ℕ) (hP : P ∈ degreeLT ℝ M) :
    ∃ c : ℕ → ℝ, ∀ x, P.eval x = ∑ j ∈ Finset.range M, mode j x • c j := by
  let A : ℝ[X] := C (1/2 : ℝ) - C (1/2 : ℝ) * X
  let Q := P.comp A
  have hA : A.natDegree ≤ 1 := by
    unfold A
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · simp
    · exact (natDegree_mul_le ..).trans (by simp)
  have hQ : Q ∈ degreeLT ℝ M := by
    by_cases hz : P=0
    · simp [Q,hz]
    have hD : P.natDegree < M := (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp hP)
    have h₁ : Q.natDegree ≤ P.natDegree*A.natDegree := natDegree_comp_le
    have h₂ := Nat.mul_le_mul_left P.natDegree hA
    have hN : Q.natDegree < M := h₁.trans_lt ((by simpa using h₂ : P.natDegree*A.natDegree ≤ P.natDegree).trans_lt hD)
    rw [mem_degreeLT]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hN)
  rw [← Sequence.span_degreeLT (chebyshevTsequence ℝ) (by simp),
    show Set.Iio M = (Finset.range M : Set ℕ) by simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hQ
  obtain ⟨c,hc⟩ := hQ
  refine ⟨c,fun x => ?_⟩
  have hq := congrArg (eval (1-2*x)) hc.symm
  have ha : A.eval (1-2*x)=x := by simp [A]; ring
  have hq' : P.eval x = ∑ j ∈ Finset.range M, c j * mode j x := by
    simpa only [Q, eval_comp, ha, eval_finsetSum, eval_smul, smul_eq_mul,
      chebyshevTsequence, mode] using hq
  exact hq'.trans (sum_congr rfl (fun j _ => mul_comm _ _))

private theorem node_mem_unit (p i : ℕ) : node p i ∈ unit :=
  ColdStartV13.QuadratureError.node_mem_unitInterval p i

/-- A deliberately coarse checked Markov bound M³, enough for the
superpolynomial-rate loss. It follows from the exact DCT readout. -/
theorem deriv_eval_le_of_sup {M : ℕ} (hM : 0 < M) {P : ℝ[X]} (hP : P ∈ degreeLT ℝ M)
    {S : ℝ} (hS : 0 ≤ S) (hp : ∀ x ∈ unit, |P.eval x| ≤ S)
    {x : ℝ} (hx : x ∈ unit) :
    |(derivative P).eval x| ≤ 4*(M : ℝ)^3*S := by
  obtain ⟨c,hc⟩ := poly_to_modes P M hP
  have he : (fun y => P.eval y) = interpolate M (fun y => P.eval y) := by
    funext y
    rw [interpolate, show (fun y => P.eval y) = fun y => ∑ j ∈ Finset.range M, mode j y • c j
      from funext hc, gridRead_partialModes hM (Nat.le_succ _) (fun j => mode j y) c]
    exact hc y
  have hd := Polynomial.hasDerivAt P x
  rw [he] at hd
  rw [hd.unique (interpolate_hasDerivAt M (fun y => P.eval y) x)]
  simpa only [Real.norm_eq_abs] using
    interpolateSlope_norm hM (fun y => P.eval y) hS hx
      (fun i _ => by simpa only [Real.norm_eq_abs] using hp _ (node_mem_unit M i))

/-- Polynomial inverse inequality on [0,1]. A neighborhood of a
maximizer contributes to the square integral; no unproved norm
equivalence appears in the statement. -/
theorem polynomial_sup_le_L2 {M : ℕ} (hM : 0 < M) {P : ℝ[X]} (hP : P ∈ degreeLT ℝ M)
    {x : ℝ} (hx : x ∈ unit) :
    |P.eval x| ≤ 8*(M : ℝ)^2*Real.sqrt (∫ t in (0 : ℝ)..1, (P.eval t)^2) := by
  let m := (M : ℝ)
  have hm : 1 ≤ m := by
    dsimp [m]
    exact_mod_cast (Nat.succ_le_of_lt hM)
  let D := 4*m^3
  let r := 1/(4*D)
  have hD : 4 ≤ D := by
    dsimp [D]
    linarith [one_le_pow₀ hm (n := 3)]
  have hDpos : 0 < D := by linarith
  have hr : 0 < r := by unfold r; positivity
  have hrsmall : r ≤ 1/2 := by
    dsimp [r]
    apply (div_le_iff₀ (by positivity : 0 < 4*D)).2
    linarith
  have hrD : D*r = 1/4 := by dsimp [r]; field_simp [hDpos.ne']
  obtain ⟨x₀,hx₀,hsup⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, ⟨le_rfl,zero_le_one⟩⟩ (P.continuous.abs.continuousOn)
  let S := |P.eval x₀|
  have hS : 0 ≤ S := abs_nonneg _
  have hsup' (y : ℝ) (hy : y ∈ unit) : |P.eval y| ≤ S := hsup hy
  have hdiff {y : ℝ} (hy : y ∈ unit) (hnear : |y-x₀| ≤ r) :
      S/2 ≤ |P.eval y| := by
    have hMean := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun (t : ℝ) _ => P.differentiable t)
      (fun t ht => by
        rw [(P.hasDerivAt t).deriv, Real.norm_eq_abs]
        exact deriv_eval_le_of_sup hM hP hS hsup' ht)
      hx₀ hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hMean
    change |P.eval y-P.eval x₀| ≤ D*S*|y-x₀| at hMean
    have hnear' := mul_le_mul_of_nonneg_left hnear (mul_nonneg hDpos.le hS)
    have hd : D*S*r = S/4 := by rw [mul_right_comm, hrD]; ring
    have htri := abs_sub_abs_le_abs_sub (P.eval x₀) (P.eval y)
    rw [abs_sub_comm (P.eval x₀) (P.eval y)] at htri
    change S - |P.eval y| ≤ |P.eval y - P.eval x₀| at htri
    linarith
  let a := if x₀ ≤ 1/2 then x₀ else x₀-r
  let b := if x₀ ≤ 1/2 then x₀+r else x₀
  have hab : b-a=r := by dsimp [a,b]; split <;> ring
  have hab' : a ≤ b := by linarith
  have ha : 0 ≤ a := by
    dsimp [a]
    split
    · exact hx₀.1
    · linarith
  have hb : b ≤ 1 := by
    dsimp [b]
    split
    · linarith
    · exact hx₀.2
  have hq (y : ℝ) (hy : y ∈ Icc a b) : (S/2)^2 ≤ (P.eval y)^2 := by
    have hy' : y ∈ unit := ⟨ha.trans hy.1, hy.2.trans hb⟩
    have hnear : |y-x₀| ≤ r := by
      rw [abs_le]
      obtain ⟨hya,hyb⟩ := hy
      by_cases hh : x₀ ≤ 1/2
      · simp only [a,b,ite_eq_left hh] at hya hyb
        constructor <;> linarith
      · simp only [a,b,ite_eq_right hh] at hya hyb
        constructor <;> linarith
    rw [← sq_abs (P.eval y)]
    exact (sq_le_sq₀ (by positivity) (abs_nonneg _)).2 (hdiff hy' hnear)
  let I := ∫ t in (0 : ℝ)..1, (P.eval t)^2
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => sq_nonneg _)
  have hm1 : (b-a)*(S/2)^2 ≤ ∫ t in a..b, (P.eval t)^2 := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hab'
      (continuous_const.intervalIntegrable a b) ((P.continuous.pow 2).intervalIntegrable a b) hq
    simpa only [intervalIntegral.integral_const, smul_eq_mul, Pi.pow_apply] using h
  have hm2 : (∫ t in a..b, (P.eval t)^2) ≤ I :=
    intervalIntegral.integral_mono_interval ha hab' hb
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) ((P.continuous.pow 2).intervalIntegrable _ _)
  have hh := hm1.trans hm2
  rw [hab] at hh
  have hs : S^2 ≤ 64*m^3*I := by
    dsimp [r,D] at hh
    have hQ : 0 < 4*(4*m^3) := by
      have hm0 : 0 < m := by linarith
      positivity
    rw [one_div_mul_eq_div] at hh
    have hh' := (div_le_iff₀ hQ).mp hh
    nlinarith only [hh']
  have hM : m^3 ≤ m^4 := pow_le_pow_right₀ hm (by norm_num)
  have hs' : S^2 ≤ (8*m^2*Real.sqrt I)^2 := by
    calc
      _ ≤ 64*m^3*I := hs
      _ ≤ 64*m^4*I := by gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt hI]; ring
  have hm0 : 0 ≤ m := by linarith
  exact (hsup' x hx).trans ((sq_le_sq₀ hS (by positivity)).1 hs')

private theorem sampleEnergy_le {n : ℕ} (h : Grid n → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (hh : ∀ i, |h i| ≤ H) : sampleEnergy n h ≤ H^2 := by
  unfold sampleEnergy
  calc
    _ ≤ ∑ i : Grid n, fejer n i * H^2 := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (fejer_bounds n i).1
      rw [← sq_abs (h i)]
      exact (sq_le_sq₀ (abs_nonneg _) hH).2 (hh i)
    _ = _ := by
      rw [← sum_mul, Fin.sum_univ_eq_sum_range (fejer n)]
      change (∑ i ∈ Finset.range (order n+1), weight n ((order n : ℝ)-1) i) * H^2 = H^2
      rw [weight_mass_one, one_mul]

/-- Uniform estimates for the actual scalar weighted polynomial fit
and its derivative, using only a uniform bound on the observed nodes. -/
theorem scalar_fit_value_slope_norm {n M : ℕ} (h : Grid n → ℝ)
    (hM : 2 ≤ M) (horder : order n = M^2)
    {H x : ℝ} (hH : 0 ≤ H) (hh : ∀ i, |h i| ≤ H) (hx : x ∈ unit) :
    |(weightedFit n M h).eval x| ≤ 8*(M : ℝ)^2*H ∧
    |(derivative (weightedFit n M h)).eval x| ≤ 32*(M : ℝ)^5*H := by
  let P := weightedFit n M h
  have hP := weightedFit_mem n M h
  have hL2 := (weightedFit_L2_stability h hM horder).trans (sampleEnergy_le h hH hh)
  have hsq := Real.sqrt_le_sqrt hL2
  rw [Real.sqrt_sq hH] at hsq
  have hv (y : ℝ) (hy : y ∈ unit) : |P.eval y| ≤ 8*(M : ℝ)^2*H :=
    (polynomial_sup_le_L2 (by omega) hP hy).trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  refine ⟨hv x hx, ?_⟩
  have he := deriv_eval_le_of_sup (by omega) hP
    (by positivity : 0 ≤ 8*(M : ℝ)^2*H) hv hx
  exact he.trans_eq (by ring)

private theorem weightedEval_inj_on_degree {n M : ℕ} (hM : 2 ≤ M) (horder : order n = M^2)
    {P Q : ℝ[X]} (hP : P ∈ degreeLT ℝ M) (hQ : Q ∈ degreeLT ℝ M)
    (h : weightedEval n P = weightedEval n Q) :
    P = Q := by
  let R := P-Q
  have hR : R ∈ degreeLT ℝ M := (degreeLT ℝ M).sub_mem hP hQ
  have hzero : weightedEval n R = 0 := by rw [show R=P-Q from rfl, map_sub, h, sub_self]
  have hz : (∫ t in (0 : ℝ)..1, (R.eval t)^2) = 0 := by
    rw [← sampleEnergy_poly_eq_integral R hM horder hR, ← pack_norm_sq]
    change ‖weightedEval n R‖^2 = 0
    rw [hzero, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  have hroot (x : ℝ) (hx : x ∈ unit) : R.eval x = 0 := by
    by_contra hn
    have hpos := intervalIntegral.integral_pos zero_lt_one (R.continuous.pow 2).continuousOn
      (fun t _ => sq_nonneg (R.eval t)) ⟨x,hx,sq_pos_of_ne_zero hn⟩
    exact (ne_of_gt hpos) hz
  have hRz := Polynomial.eq_zero_of_infinite_isRoot R
    ((Icc_infinite (a := (0 : ℝ)) (b := 1) zero_lt_one).mono hroot)
  exact sub_eq_zero.mp hRz

local instance (n M : ℕ) : CompleteSpace (fitSubspace n M) :=
  FiniteDimensional.complete ℝ (fitSubspace n M)

private theorem pack_add (n : ℕ) (h g : Grid n → ℝ) :
    pack n (h+g) = pack n h + pack n g := by
  ext i
  simp [pack,mul_add]

private theorem pack_smul (n : ℕ) (c : ℝ) (h : Grid n → ℝ) :
    pack n (c • h) = c • pack n h := by
  ext i
  simp [pack,mul_left_comm]

def fitLinear {n M : ℕ} (hM : 2 ≤ M) (horder : order n = M^2) :
    (Grid n → ℝ) →ₗ[ℝ] ℝ[X] where
  toFun := weightedFit n M
  map_add' h g := by
    apply weightedEval_inj_on_degree hM horder (weightedFit_mem n M _)
      ((degreeLT ℝ M).add_mem (weightedFit_mem n M _) (weightedFit_mem n M _))
    rw [map_add, eval_weightedFit, eval_weightedFit, eval_weightedFit, pack_add, map_add]
  map_smul' c h := by
    apply weightedEval_inj_on_degree hM horder (weightedFit_mem n M _)
      ((degreeLT ℝ M).smul_mem c (weightedFit_mem n M _))
    rw [map_smul, eval_weightedFit, eval_weightedFit, pack_smul, map_smul]

/-- Polynomial reproduction is for the selected weighted-fit
polynomial, not just equality of weighted evaluations. -/
theorem fit_reproduces {n M : ℕ} (hM : 2 ≤ M) (horder : order n = M^2)
    {P : ℝ[X]} (hP : P ∈ degreeLT ℝ M) :
    weightedFit n M (samples P) = P := by
  apply weightedEval_inj_on_degree hM horder (weightedFit_mem n M _) hP
  rw [eval_weightedFit]
  apply (fitSubspace n M).starProjection_eq_self_iff.mpr
  exact Submodule.mem_map.mpr ⟨P,hP,rfl⟩

private theorem scalar_fit_transfer {n M : ℕ} (hM : 2 ≤ M) (horder : order n = M^2)
    (f d : ℝ → ℝ) {P : ℝ[X]} (hP : P ∈ degreeLT ℝ M) {R x : ℝ} (hR : 0 ≤ R)
    (hVal : ∀ y ∈ unit, |f y - P.eval y| ≤ R)
    (hSl : |d x - (derivative P).eval x| ≤ 2*R) (hx : x ∈ unit) :
    |f x - (weightedFit n M (fun i => f (node (order n) i))).eval x| ≤ (1+8*(M : ℝ)^2)*R ∧
    |d x - (derivative (weightedFit n M (fun i => f (node (order n) i)))).eval x| ≤
      (2+32*(M : ℝ)^5)*R := by
  let h : Grid n → ℝ := fun i => f (node (order n) i)
  let g : Grid n → ℝ := samples P
  let W := weightedFit n M h
  let D := weightedFit n M (h-g)
  have he : D = W-P := by
    have he' := (fitLinear hM horder).map_sub h g
    change D = W - weightedFit n M g at he'
    rw [fit_reproduces hM horder hP] at he'
    exact he'
  obtain ⟨hV,hS⟩ := scalar_fit_value_slope_norm (h-g) hM horder hR
    (fun i => hVal _ (node_mem_unit (order n) i)) hx
  change |D.eval x| ≤ _ at hV
  change |(derivative D).eval x| ≤ _ at hS
  rw [he, eval_sub] at hV
  rw [he, derivative_sub, eval_sub] at hS
  constructor
  · change |f x - W.eval x| ≤ _
    rw [show f x-W.eval x = (f x-P.eval x)-(W.eval x-P.eval x) by ring]
    exact (abs_sub _ _).trans ((add_le_add (hVal x hx) hV).trans_eq (by ring))
  · change |d x - (derivative W).eval x| ≤ _
    rw [show d x-(derivative W).eval x =
        (d x-(derivative P).eval x)-((derivative W).eval x-(derivative P).eval x) by ring]
    exact (abs_sub _ _).trans ((add_le_add hSl hS).trans_eq (by ring))

private def deltaGrid {n : ℕ} (i : Grid n) : Grid n → ℝ := Pi.single i 1

private theorem deltaGrid_expansion {n : ℕ} (r : Grid n → ℝ) :
    (∑ i : Grid n, r i • deltaGrid i) = r := by
  ext j
  simp [deltaGrid, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

private theorem scalarFit_expansion {n M : ℕ} (hM : 2 ≤ M) (horder : order n = M^2) (r : Grid n → ℝ) :
    weightedFit n M r = ∑ i : Grid n, r i • weightedFit n M (deltaGrid i) := by
  let L := fitLinear hM horder
  calc
    _ = L r := rfl
    _ = L (∑ i : Grid n, r i • deltaGrid i) := congrArg L (deltaGrid_expansion r).symm
    _ = _ := by
      simp only [map_sum, map_smul]
      rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical vector-valued extension of the actual scalar Fejér
least-squares fit. The same scalar kernel acts in every direction. -/
def fitFunction (n M : ℕ) (h : Grid n → E) (x : ℝ) : E :=
  ∑ i : Grid n, (weightedFit n M (deltaGrid i)).eval x • h i

def fitSlope (n M : ℕ) (h : Grid n → E) (x : ℝ) : E :=
  ∑ i : Grid n, (derivative (weightedFit n M (deltaGrid i))).eval x • h i

theorem fitFunction_hasDerivAt (n M : ℕ) (h : Grid n → E) (x : ℝ) :
    HasDerivAt (fitFunction n M h) (fitSlope n M h x) x :=
  HasDerivAt.fun_sum fun i _ => ((weightedFit n M (deltaGrid i)).hasDerivAt x).smul_const (h i)

/-- Every scalar continuous linear readout of the fit agrees with
fitting those scalar data. This also identifies arbitrary Euclidean
coordinates with the coordinatewise fit. -/
theorem map_fitFunction {n M : ℕ} (hM : 2 ≤ M) (horder : order n = M^2)
    (l : E →L[ℝ] ℝ) (h : Grid n → E) (x : ℝ) :
    l (fitFunction n M h x) = (weightedFit n M (fun i => l (h i))).eval x := by
  rw [scalarFit_expansion hM horder]
  simp only [fitFunction, map_sum, map_smul, eval_finsetSum, eval_smul, smul_eq_mul, mul_comm]

theorem map_fitSlope {n M : ℕ} (hM : 2 ≤ M) (horder : order n = M^2)
    (l : E →L[ℝ] ℝ) (h : Grid n → E) (x : ℝ) :
    l (fitSlope n M h x) = (derivative (weightedFit n M (fun i => l (h i)))).eval x := by
  have hd := l.hasFDerivAt.comp_hasDerivAt x (fitFunction_hasDerivAt n M h x)
  change HasDerivAt (fun y => l (fitFunction n M h y)) (l (fitSlope n M h x)) x at hd
  have he : (fun y => l (fitFunction n M h y)) =
      fun y => (weightedFit n M (fun i => l (h i))).eval y := by
    funext y
    exact map_fitFunction hM horder l h y
  rw [he] at hd
  exact hd.unique (Polynomial.hasDerivAt _ x)

private def modePolynomial (j : ℕ) : ℝ[X] :=
  (T ℝ (j : ℤ)).comp (C 1 - C 2*X)

private theorem modePolynomial_eval (j : ℕ) (x : ℝ) :
    (modePolynomial j).eval x = mode j x := by simp [modePolynomial, eval_comp, mode]

private theorem modePolynomial_degree (j : ℕ) :
    (modePolynomial j).natDegree ≤ j := by
  have hf : (C (1 : ℝ) - C 2 * X).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · simp
    · exact (natDegree_mul_le ..).trans (by simp)
  unfold modePolynomial
  calc
    _ ≤ (T ℝ (j : ℤ)).natDegree * (C (1 : ℝ) - C 2 * X).natDegree := natDegree_comp_le
    _ ≤ j := by
      rw [natDegree_T, Int.natAbs_natCast]
      exact (Nat.mul_le_mul_left _ hf).trans_eq (Nat.mul_one _)

private def scalarModes (M : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range M, a j • modePolynomial j

private theorem scalarModes_degree (M : ℕ) (a : ℕ → ℝ) :
    scalarModes M a ∈ degreeLT ℝ M := by
  unfold scalarModes
  refine Submodule.sum_mem _ (fun j hj => (degreeLT ℝ M).smul_mem _ ?_)
  rw [mem_degreeLT]
  exact (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (modePolynomial_degree j))).trans_lt
    (WithBot.coe_lt_coe.mpr (mem_range.mp hj))

private theorem scalarModes_eval (M : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    (scalarModes M a).eval x = ∑ j ∈ Finset.range M, mode j x • a j := by
  simp only [scalarModes, eval_finsetSum, eval_smul, modePolynomial_eval, smul_eq_mul, mul_comm]

private theorem scalarModes_derivative (M : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    (derivative (scalarModes M a)).eval x = ∑ j ∈ Finset.range M, modeSlope j x • a j := by
  have he := funext (scalarModes_eval M a)
  have hd := (scalarModes M a).hasDerivAt x
  rw [he] at hd
  exact hd.unique (partialModes_hasDerivAt M a x)

private theorem norm_le_of_dual {a : E} {B : ℝ}
    (h : ∀ l : E →L[ℝ] ℝ, ‖l‖ ≤ 1 → |l a| ≤ B) :
    ‖a‖ ≤ B := by
  obtain ⟨l, hl, ha⟩ := exists_dual_vector'' ℝ a
  have he : l a = ‖a‖ := by simpa using ha
  simpa only [he, abs_of_nonneg (norm_nonneg a)] using h l hl

private theorem dual_apply_abs_le {l : E →L[ℝ] ℝ} (hl : ‖l‖ ≤ 1) (a : E) :
    |l a| ≤ ‖a‖ := by
  rw [← Real.norm_eq_abs]
  exact (l.le_opNorm a).trans (mul_le_of_le_one_left (norm_nonneg _) hl)

/-- Appendix A initial-clock transfer: genuine Fejér-weighted fit
from sampled values, with uniform value AND slope errors derived from
the actual Chebyshev truncation. Only the one-dimensional derivative
certificate is assumed; it is not asserted for the Gaussian force. -/
theorem fit_rates_from_derivatives [CompleteSpace E] {n M k : ℕ}
    (hM : 2 ≤ M) (horder : order n = M^2) (hFreq : 2*(k+4) ≤ M)
    {f : ℝ → E} {B : ℝ} (hB : 0 ≤ B) (cert : SliceCertificate k f B)
    {x : ℝ} (hx : x ∈ unit) :
    ‖f x - fitFunction n M (fun i => f (node (order n) i)) x‖ ≤
      (1+8*(M : ℝ)^2)*baseError M k B ∧
    ‖cert.profiles 1 x - fitSlope n M (fun i => f (node (order n) i)) x‖ ≤
      (2+32*(M : ℝ)^5)*baseError M k B := by
  let a : ℕ → E := modeCoefficient f
  let R := baseError M k B
  have hR : 0 ≤ R := by dsimp [R,baseError]; positivity
  have hv (y : ℝ) (hy : y ∈ unit) :
      ‖f y - (∑ j ∈ Finset.range M, mode j y • a j)‖ ≤ R ∧
      ‖cert.profiles 1 y - (∑ j ∈ Finset.range M, modeSlope j y • a j)‖ ≤ 2*R := by
    have ht := truncation_bounds_from_derivatives hM hFreq _ cert.continuous cert.derive hB cert.top_bound hy
    rw [cert.value_eq] at ht
    exact ⟨ht.1,ht.2.trans_eq (by dsimp [R,baseError]; rw [mul_div_assoc])⟩
  have hs (l : E →L[ℝ] ℝ) (hl : ‖l‖ ≤ 1) :=
    scalar_fit_transfer hM horder (fun y => l (f y)) (fun y => l (cert.profiles 1 y))
      (scalarModes_degree M (fun j => l (a j))) hR
      (fun y hy => by
        rw [scalarModes_eval]
        simpa only [map_sub, map_sum, map_smul] using
          (dual_apply_abs_le hl (f y - ∑ j ∈ Finset.range M, mode j y • a j)).trans (hv y hy).1)
      (by
        rw [scalarModes_derivative]
        simpa only [map_sub, map_sum, map_smul] using
          (dual_apply_abs_le hl (cert.profiles 1 x - ∑ j ∈ Finset.range M, modeSlope j x • a j)).trans (hv x hx).2)
      hx
  constructor
  · apply norm_le_of_dual
    intro l hl
    rw [map_sub, map_fitFunction hM horder]
    exact (hs l hl).1
  · apply norm_le_of_dual
    intro l hl
    rw [map_sub, map_fitSlope hM horder]
    exact (hs l hl).2

/-- The normalized initial-clock primitive accumulates at most time
times the proven fit residual. This binds the fit to the actual
integrated force readout. -/
theorem fit_primitive_error [CompleteSpace E] {n M k : ℕ}
    (hM : 2 ≤ M) (horder : order n = M^2) (hFreq : 2*(k+4) ≤ M)
    {f : ℝ → E} {B : ℝ} (hB : 0 ≤ B) (cert : SliceCertificate k f B)
    {t : ℝ} (ht : t ∈ unit) :
    ‖(∫ y in (0 : ℝ)..t, f y) -
      (∫ y in (0 : ℝ)..t, fitFunction n M (fun i => f (node (order n) i)) y)‖ ≤
      t*((1+8*(M : ℝ)^2)*baseError M k B) := by
  let P := fitFunction n M (fun i => f (node (order n) i))
  have hP : Continuous P := by
    unfold P fitFunction
    exact continuous_finsetSum _ fun i _ => (Polynomial.continuous _).smul continuous_const
  have hf : ContinuousOn f unit := by
    rw [← cert.value_eq]
    exact cert.continuous 0 (by omega)
  have hi : Icc (0 : ℝ) t ⊆ unit := Icc_subset_Icc_right ht.2
  rw [← intervalIntegral.integral_sub
    ((hf.mono hi).intervalIntegrable_of_Icc ht.1) (hP.intervalIntegrable _ _)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun y => f y - P y) (a := (0 : ℝ)) (b := t)
    (C := (1+8*(M : ℝ)^2)*baseError M k B) (fun y hy => by
      rw [uIoc_of_le ht.1] at hy
      exact (fit_rates_from_derivatives hM horder hFreq hB cert (hi (Ioc_subset_Icc_self hy))).1)
  simpa only [sub_zero, abs_of_nonneg ht.1, mul_comm] using h

/-- A rescaled initial fit is indeed a minimizer for masses c·ω and
nodes c·x on [0,c], not a different sampling convention. -/
theorem scaled_scalar_fit_minimal {n M : ℕ} {c : ℝ} (hc : 0 < c)
    (h : Grid n → ℝ) {Q : ℝ[X]} (hQ : Q ∈ degreeLT ℝ M) :
    (∑ i : Grid n, (c * fejer n i) *
      (h i - (weightedFit n M h).eval (((c * node (order n) i)/c)))^2) ≤
      ∑ i : Grid n, (c * fejer n i) * (h i - Q.eval (c * node (order n) i))^2 := by
  let R := Q.comp (C c * X)
  have hR : R ∈ degreeLT ℝ M := by
    by_cases hQz : Q=0
    · simp [R,hQz]
    have hq : Q.natDegree < M := (natDegree_lt_iff_degree_lt hQz).mpr (mem_degreeLT.mp hQ)
    have hX : (C c * X).natDegree ≤ 1 := (natDegree_mul_le ..).trans (by simp)
    have hD : R.natDegree ≤ Q.natDegree := natDegree_comp_le.trans
      (by simpa only [mul_one] using (Nat.mul_le_mul_left Q.natDegree hX))
    exact mem_degreeLT.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (hD.trans_lt hq)))
  have hf := mul_le_mul_of_nonneg_left (weightedFit_minimal h R hR) hc.le
  simp only [sampleLoss, sampleEnergy, samples, R, eval_comp, eval_mul, eval_C, eval_X,
    mul_sum] at hf
  simpa only [mul_div_cancel_left₀ _ hc.ne', mul_assoc] using hf

end

end ColdStartV13.QuadratureFitTransfer

