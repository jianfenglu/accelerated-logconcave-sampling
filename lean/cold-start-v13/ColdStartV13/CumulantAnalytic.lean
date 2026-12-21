import ColdStartV13.CumulantMajorant
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Actual exponential moments and two-direction posterior MGF derivatives

Gaussian damping controls all polynomial times exponential directional
moments of the normalized joint score graph. Two independent real
parameters can be differentiated to arbitrary prescribed orders, and
the real logarithm is identified with the formal logarithm via the
Taylor algebra. Positive bidegrees describe ordinary log-MGF mixed
derivatives, and a repeated position direction has the exact scaling
of Appendix A's score-inserted center derivatives. Identification with
the separate multivariate Appell tensor's coefficients comes later.
-/

namespace ColdStartV13.CumulantAnalytic

open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianConvolution
open ColdStartV13.AppellCoefficients ColdStartV13.JointPoincare
open ColdStartV13.PosteriorJets ColdStartV13.PosteriorMixedJets

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- All nonnegative radial exponential envelopes, with any additional
polynomial degree, are integrable under the actual joint posterior. -/
theorem jointLaw_integrable_norm_exp [DecidableEq ι] (μ : Measure (V ι)) [IsProbabilityMeasure μ]
    (F : V ι → ℝ) {a : NNReal} (ha : 0 < a) (hL : LipschitzWith a (fderiv ℝ F))
    {r : ℝ} (hr : 0 < r) (y : V ι) (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun z => ‖z‖^n * Real.exp (R*‖z‖)) (jointLaw μ r y F a) := by
  let J := jointMap F a r
  let C : ℝ := ‖J 0‖+r⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hJ : LipschitzWith ⟨r⁻¹, inv_nonneg.mpr hr.le⟩ J := jointMap_lipschitz F ha hr hL
  have hnorm (z : V ι) : ‖J z‖ ≤ C*(1+‖z‖) := by
    calc
      _ ≤ ‖J z - J 0‖+‖J 0‖ := norm_le_norm_sub_add _ _
      _ ≤ r⁻¹*‖z‖+‖J 0‖ := by
        have h := hJ.norm_sub_le z 0
        change ‖J z - J 0‖ ≤ r⁻¹*‖z-0‖ at h
        rw [sub_zero] at h
        exact add_le_add h le_rfl
      _ ≤ _ := by dsimp [C]; nlinarith only [norm_nonneg (J 0),inv_nonneg.mpr hr.le,
                norm_nonneg z, mul_nonneg (norm_nonneg (J 0)) (norm_nonneg z)]
  let T : Observable (V ι) :=
    { val := fun z => ‖J z‖
      measurable := hJ.continuous.norm.measurable
      exponent := 1
      bound := C
      nonneg := hC
      growth := fun z => by rw [abs_of_nonneg (norm_nonneg _),pow_one]; exact hnorm z }
  have hc : Continuous (fun z : V (Sum ι ι) => ‖z‖^n * Real.exp (R*‖z‖)) := by fun_prop
  apply (integrable_map_measure hc.aestronglyMeasurable hJ.continuous.measurable.aemeasurable).mpr
  have h := integrable_poly_linear_envelope μ hr y Observable.one T rfl n hR
  exact h.congr (ae_of_all _ (fun z => by
    change |(1:ℝ)| * |‖J z‖| ^ n*Real.exp (R*|‖J z‖|) = ‖J z‖^n*Real.exp (R*‖J z‖)
    simp only [abs_one,one_mul,abs_of_nonneg (norm_nonneg _)]))

/-- The true moment generating function on two different directions. -/
def mgfTwo (p : Measure (V ι)) (u v : V ι) (s t : ℝ) : ℝ :=
  ∫ z, Real.exp (s*inner ℝ u z+t*inner ℝ v z) ∂p

def twoJet (p : Measure (V ι)) (u v : V ι) (m n : ℕ) (s t : ℝ) : ℝ :=
  ∫ z, (inner ℝ u z)^m * (inner ℝ v z)^n * Real.exp (s*inner ℝ u z+t*inner ℝ v z) ∂p

private theorem norm_exp_envelope_integrable (p : Measure (V ι))
    (hE : ∀ (n : ℕ) (R : ℝ), 0 ≤ R → Integrable (fun z => ‖z‖^n * Real.exp (R*‖z‖)) p)
    (u v : V ι) (m n : ℕ) (t R : ℝ) (hR : 0 ≤ R) :
    Integrable (envelope (fun z => (inner ℝ v z)^n * Real.exp (t*inner ℝ v z))
      (fun z => inner ℝ u z) m R) p := by
  have hc : 0 ≤ R*‖u‖+|t| * ‖v‖ := by positivity
  apply ((hE (m+n) (R*‖u‖+|t| * ‖v‖) hc).const_mul (‖u‖^m*‖v‖^n)).mono'
  · unfold envelope
    exact (by fun_prop : Continuous (fun z : V ι => |inner ℝ v z ^ n * Real.exp (t*inner ℝ v z)| *
        |inner ℝ u z| ^ m * Real.exp (R * |inner ℝ u z|))).aestronglyMeasurable
  · apply ae_of_all
    intro z
    unfold envelope
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_mul,abs_pow,
      abs_of_nonneg (Real.exp_nonneg _)]
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u z) m
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v z) n
    have h₃ : t*inner ℝ v z+R * |inner ℝ u z| ≤ (R*‖u‖+|t| * ‖v‖)*‖z‖ := by
      calc
        _ ≤ |t| * |inner ℝ v z| + R * |inner ℝ u z| := by rw [← abs_mul]; exact add_le_add (le_abs_self (t*inner ℝ v z)) le_rfl
        _ ≤ |t| * (‖v‖*‖z‖)+R*(‖u‖*‖z‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v z) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u z) hR)
        _ = _ := by ring
    calc
      _ = (|inner ℝ u z| ^ m * |inner ℝ v z| ^ n) * Real.exp (t*inner ℝ v z+R * |inner ℝ u z|) := by
        rw [Real.exp_add]; ring
      _ ≤ ((‖u‖*‖z‖)^m * (‖v‖*‖z‖)^n) * Real.exp ((R*‖u‖+|t| * ‖v‖)*‖z‖) :=
        mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity))
          (Real.exp_le_exp.mpr h₃) (Real.exp_nonneg _) (by positivity)
      _ = _ := by simp only [mul_pow,pow_add]; ring

private theorem twoJet_eq_jet (p : Measure (V ι)) (u v : V ι) (m n : ℕ) (s t : ℝ) :
    twoJet p u v m n s t = jet p (fun z => (inner ℝ v z)^n * Real.exp (t*inner ℝ v z))
      (fun z => inner ℝ u z) m s := by
  unfold twoJet jet
  congr 1
  funext z
  rw [Real.exp_add]
  ring

/-- Differentiation in the first parameter inserts the corresponding
linear functional in the actual integral. -/
theorem twoJet_hasDerivAt_left (p : Measure (V ι))
    (hE : ∀ (n : ℕ) (R : ℝ), 0 ≤ R → Integrable (fun z => ‖z‖^n * Real.exp (R*‖z‖)) p)
    (u v : V ι) (m n : ℕ) (s t : ℝ) :
    HasDerivAt (fun x => twoJet p u v m n x t) (twoJet p u v (m+1) n s t) s := by
  simp_rw [twoJet_eq_jet]
  apply hasDerivAt_jet p
  · exact (by fun_prop : Continuous (fun z : V ι => inner ℝ v z ^ n * Real.exp (t*inner ℝ v z))).measurable
  · exact (by fun_prop : Continuous (fun z : V ι => inner ℝ u z)).measurable
  · exact fun k R hR => norm_exp_envelope_integrable p hE u v k n t R hR

private theorem twoJet_swap (p : Measure (V ι)) (u v : V ι) (m n : ℕ) (s t : ℝ) :
    twoJet p u v m n s t = twoJet p v u n m t s := by
  unfold twoJet
  congr 1
  funext z
  rw [add_comm, mul_comm ((inner ℝ u z)^m)]

/-- Differentiation in the second parameter independently inserts its
linear functional without identifying it with the first one. -/
theorem twoJet_hasDerivAt_right (p : Measure (V ι))
    (hE : ∀ (n : ℕ) (R : ℝ), 0 ≤ R → Integrable (fun z => ‖z‖^n * Real.exp (R*‖z‖)) p)
    (u v : V ι) (m n : ℕ) (s t : ℝ) :
    HasDerivAt (fun x => twoJet p u v m n s x) (twoJet p u v m (n+1) s t) t := by
  simp_rw [(twoJet_swap p u v)]
  exact twoJet_hasDerivAt_left p hE v u n m t s

private theorem iteratedDeriv_twoJet_left (p : Measure (V ι))
    (hE : ∀ (n : ℕ) (R : ℝ), 0 ≤ R → Integrable (fun z => ‖z‖^n * Real.exp (R*‖z‖)) p)
    (u v : V ι) (m n k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun x => twoJet p u v m n x t) = fun s => twoJet p u v (m+k) n s t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext (fun s => (twoJet_hasDerivAt_left p hE u v (m+k) n s t).deriv)

private theorem iteratedDeriv_twoJet_right (p : Measure (V ι))
    (hE : ∀ (n : ℕ) (R : ℝ), 0 ≤ R → Integrable (fun z => ‖z‖^n * Real.exp (R*‖z‖)) p)
    (u v : V ι) (m n k : ℕ) (s : ℝ) :
    iteratedDeriv k (fun x => twoJet p u v m n s x) = fun t => twoJet p u v m (n+k) s t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext (fun t => (twoJet_hasDerivAt_right p hE u v m (n+k) s t).deriv)

/-- Every mixed two-direction derivative of the actual Gaussian-tilted
joint MGF, at arbitrary real parameters, equals its tilted moment. -/
theorem jointLaw_mgfTwo_mixed_deriv [DecidableEq ι] (μ : Measure (V ι)) [IsProbabilityMeasure μ]
    (F : V ι → ℝ) {a : NNReal} (ha : 0 < a) (hL : LipschitzWith a (fderiv ℝ F))
    {r : ℝ} (hr : 0 < r) (y : V ι) (u v : V (Sum ι ι)) (m n : ℕ) (s t : ℝ) :
    let p := jointLaw μ r y F a
    iteratedDeriv n (fun b => iteratedDeriv m (fun c => mgfTwo p u v c b) s) t =
      twoJet p u v m n s t := by
  intro p
  have hE (k : ℕ) (R : ℝ) (hR : 0 ≤ R) := jointLaw_integrable_norm_exp μ F ha hL hr y k hR
  have h₁ : mgfTwo p u v = twoJet p u v 0 0 := by
    funext s t
    simp only [mgfTwo,twoJet,pow_zero,mul_one,one_mul]
  simp_rw [h₁,iteratedDeriv_twoJet_left p hE u v 0 0 m,zero_add,
    iteratedDeriv_twoJet_right p hE u v m 0 n,zero_add]

section TaylorCalculus

open scoped PowerSeries ContDiff
open Finset

/-- The scalar Taylor coefficient formal series of a smooth function. -/
def taylor (f : ℝ → ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk (fun n => iteratedDeriv n f 0 / (n.factorial : ℝ))

private theorem coeff_taylor (f : ℝ → ℝ) (n : ℕ) :
    PowerSeries.coeff n (taylor f) = iteratedDeriv n f 0 / (n.factorial : ℝ) :=
  PowerSeries.coeff_mk _ _

@[simp] theorem constantCoeff_taylor (f : ℝ → ℝ) :
    PowerSeries.constantCoeff (taylor f) = f 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_taylor]
  simp

theorem taylor_add {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    taylor (f+g) = taylor f+taylor g := by
  ext n
  rw [map_add,coeff_taylor,coeff_taylor,coeff_taylor,
    iteratedDeriv_add (hf.of_le (by simp)).contDiffAt (hg.of_le (by simp)).contDiffAt,add_div]

theorem taylor_const (c : ℝ) :
    taylor (fun _ => c) = PowerSeries.C c := by
  ext n
  cases n with
  | zero => simp [coeff_taylor]
  | succ n => simp [coeff_taylor,iteratedDeriv_const]

theorem taylor_mul {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    taylor (f*g) = taylor f*taylor g := by
  ext n
  rw [coeff_taylor,iteratedDeriv_mul (hf.of_le (by simp)).contDiffAt (hg.of_le (by simp)).contDiffAt,
    PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_div]
  apply sum_congr rfl
  intro k hk
  have hb : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have h : (n.choose k : ℝ)*(k.factorial : ℝ)*((n-k).factorial : ℝ) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb
  rw [coeff_taylor,coeff_taylor]
  have hn : (0:ℝ) < (n.factorial : ℝ) := by positivity
  have hk' : (0:ℝ) < (k.factorial : ℝ) := by positivity
  have hnk : (0:ℝ) < ((n-k).factorial : ℝ) := by positivity
  field_simp
  rw [← h]
  ring

theorem taylor_deriv (f : ℝ → ℝ) :
    taylor (deriv f) = PowerSeries.derivative (taylor f) := by
  ext n
  rw [PowerSeries.coeff_derivative,coeff_taylor,coeff_taylor,← iteratedDeriv_succ',
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hn : (0:ℝ) < n+1 := by positivity
  field_simp

private theorem derivative_logOf_mul {P : ℝ⟦X⟧} (hP : PowerSeries.constantCoeff P = 1) :
    PowerSeries.derivative (PowerSeries.logOf P)*P = PowerSeries.derivative P := by
  have hS : PowerSeries.HasSubst (P-1) := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hP])
  have h := congrArg (fun f : ℝ⟦X⟧ => f.subst (P-1))
    (PowerSeries.derivative_log_mul_one_add_X (A := ℝ))
  have h1 : (1 : ℝ⟦X⟧).subst (P-1) = 1 := by
    rw [← PowerSeries.coe_substAlgHom hS (R := ℝ),map_one]
  rw [PowerSeries.subst_mul hS,PowerSeries.subst_add hS,h1,
    PowerSeries.subst_X hS,show 1+(P-1)=P by abel] at h
  rw [PowerSeries.logOf_eq,PowerSeries.derivative_subst (hg := hS),map_sub,PowerSeries.derivative_one,sub_zero]
  calc
    _ = PowerSeries.derivative P * ((PowerSeries.derivative (PowerSeries.log ℝ)).subst (P-1)*P) := by ring
    _ = _ := by rw [h,mul_one]

/-- The actual real logarithm has exactly the algebraic formal logarithm
of the Taylor series, proved by differential equations rather than
an exchange of infinite sums. -/
theorem taylor_real_log {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hpos : ∀ x, 0 < f x) (h0 : f 0 = 1) :
    taylor (fun x => Real.log (f x)) = PowerSeries.logOf (taylor f) := by
  let g := fun x => Real.log (f x)
  have hg : ContDiff ℝ ∞ g := hf.log (fun x => (hpos x).ne')
  have hder : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hp : (deriv g)*f = deriv f := by
    funext x
    change deriv g x*f x = deriv f x
    rw [((hf.differentiable (by simp) x).hasDerivAt.log (hpos x).ne').deriv]
    exact div_mul_cancel₀ _ (hpos x).ne'
  have hP : PowerSeries.constantCoeff (taylor f) = 1 := by simp [h0]
  have hn : taylor f ≠ 0 := by intro h; rw [h,map_zero] at hP; exact zero_ne_one hP
  apply PowerSeries.derivative.ext _ (by simp [PowerSeries.constantCoeff_logOf hP,h0])
  apply mul_right_cancel₀ hn
  rw [derivative_logOf_mul hP,← taylor_deriv,← taylor_deriv,← taylor_mul hder hf,hp]

end TaylorCalculus

section BivariateTaylor

open scoped PowerSeries ContDiff
open ColdStartV13.CumulantMajorant

private def smoothFunctions : Subalgebra ℝ (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  add_mem' := by
    intro f g hf hg
    exact (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ g from hg)
  mul_mem' := by
    intro f g hf hg
    exact (show ContDiff ℝ ∞ f from hf).mul (show ContDiff ℝ ∞ g from hg)
  algebraMap_mem' := fun z => (show ContDiff ℝ ∞ (fun _ : ℝ => z) from contDiff_const)
  zero_mem' := (show ContDiff ℝ ∞ (fun _ : ℝ => 0) from contDiff_const)
  one_mem' := (show ContDiff ℝ ∞ (fun _ : ℝ => 1) from contDiff_const)

private def smoothEval (y : ℝ) : smoothFunctions →+* ℝ where
  toFun f := f.1 y
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def taylorHom : smoothFunctions →+* ℝ⟦X⟧ where
  toFun f := taylor f.1
  map_one' := taylor_const 1
  map_zero' := (taylor_const 0).trans (map_zero _)
  map_add' f g := taylor_add f.2 g.2
  map_mul' f g := taylor_mul f.2 g.2

private def smoothOuterTaylor (f : ℝ → ℝ → ℝ)
    (hf : ∀ m, ContDiff ℝ ∞ (fun t => iteratedDeriv m (fun x => f x t) 0 / (m.factorial : ℝ))) :
    PowerSeries smoothFunctions :=
  PowerSeries.mk fun m => ⟨_, hf m⟩

private theorem smoothOuterTaylor_eval (f : ℝ → ℝ → ℝ)
    (hf : ∀ m, ContDiff ℝ ∞ (fun t => iteratedDeriv m (fun x => f x t) 0 / (m.factorial : ℝ))) (t : ℝ) :
    (smoothOuterTaylor f hf).map (smoothEval t) = taylor (fun s => f s t) := by
  ext m
  rw [PowerSeries.coeff_map,coeff_taylor,smoothOuterTaylor,PowerSeries.coeff_mk]
  rfl

private theorem map_logOf {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (φ : A →+* B) (f : A⟦X⟧) (h : PowerSeries.constantCoeff f = 1) :
    (PowerSeries.logOf f).map φ = PowerSeries.logOf (f.map φ) := by
  have hS : PowerSeries.HasSubst (f-1) := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [h])
  rw [PowerSeries.logOf_eq,PowerSeries.logOf_eq]
  have hm : (PowerSeries.map φ) ((PowerSeries.log A).subst (f-1)) =
      ((PowerSeries.log A).map φ).subst ((f-1).map φ) :=
    PowerSeries.map_subst (a := (f-1 : A⟦X⟧)) hS (h := φ) _
  rw [hm,PowerSeries.map_log,map_sub,map_one]

/-- The left Taylor coefficients as functions of the second parameter
form a ring of smooth coefficients. Taking their Taylor series in the
second variable gives the normalized mixed ordinary derivatives. -/
def bivariateTaylor (f : ℝ → ℝ → ℝ)
    (hf : ∀ m, ContDiff ℝ ∞ (fun t => iteratedDeriv m (fun x => f x t) 0 / (m.factorial : ℝ))) :
    BiSeries ℝ := (smoothOuterTaylor f hf).map taylorHom

/-- Taking a real logarithm at a normalized left slice agrees exactly
with the *outer* formal power series logarithm, at every bidegree.
This checks mixed ordinary derivatives without interchanging derivatives
or using an assumed identification with the formal logarithm. -/
theorem bivariateTaylor_log_mixed (f : ℝ → ℝ → ℝ)
    (hf : ∀ m, ContDiff ℝ ∞ (fun t => iteratedDeriv m (fun x => f x t) 0 / (m.factorial : ℝ)))
    (hL : ∀ t, ContDiff ℝ ∞ (fun s => f s t))
    (hpos : ∀ s t, 0 < f s t) (hone : ∀ t, f 0 t = 1) (m n : ℕ) :
    bicoeff (PowerSeries.logOf (bivariateTaylor f hf)) m n =
      iteratedDeriv n (fun t => iteratedDeriv m (fun s => Real.log (f s t)) 0) 0 /
        ((m.factorial : ℝ)*(n.factorial : ℝ)) := by
  let S := smoothOuterTaylor f hf
  have hS : PowerSeries.constantCoeff S = 1 := by
    apply Subtype.ext
    funext t
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change ((PowerSeries.coeff 0 (smoothOuterTaylor f hf)).1 t) = 1
    rw [smoothOuterTaylor,PowerSeries.coeff_mk]
    simpa using hone t
  have he (t : ℝ) : (PowerSeries.coeff m (PowerSeries.logOf S)).1 t =
      iteratedDeriv m (fun s => Real.log (f s t)) 0/(m.factorial : ℝ) := by
    have h := congrArg (PowerSeries.coeff m) (map_logOf (smoothEval t) S hS)
    rw [PowerSeries.coeff_map,show S.map (smoothEval t) = taylor (fun s => f s t)
      from smoothOuterTaylor_eval f hf t,← taylor_real_log (hL t) (fun s => hpos s t) (hone t),coeff_taylor] at h
    exact h
  unfold bicoeff bivariateTaylor
  change PowerSeries.coeff n (PowerSeries.coeff m (PowerSeries.logOf (S.map taylorHom))) = _
  rw [← map_logOf taylorHom S hS,PowerSeries.coeff_map]
  change PowerSeries.coeff n (taylor (PowerSeries.coeff m (PowerSeries.logOf S)).1) = _
  rw [coeff_taylor,funext he]
  simp_rw [div_eq_mul_inv]
  rw [iteratedDeriv_mul_const_field,mul_inv]
  ring

end BivariateTaylor

section ActualNormalized

open scoped PowerSeries ContDiff
open ColdStartV13.CumulantMajorant

abbrev HasRadialEnvelopes (p : Measure (V ι)) :=
  ∀ (n : ℕ) (R : ℝ), 0 ≤ R → Integrable (fun z => ‖z‖^n * Real.exp (R*‖z‖)) p

private theorem mgfTwo_eq_twoJet (p : Measure (V ι)) (u v : V ι) :
    mgfTwo p u v = twoJet p u v 0 0 := by
  funext s t
  simp only [mgfTwo,twoJet,pow_zero,mul_one,one_mul]

private theorem twoJet_smooth_left (p : Measure (V ι)) (hE : HasRadialEnvelopes p)
    (u v : V ι) (m n : ℕ) (t : ℝ) :
    ContDiff ℝ ∞ (fun s => twoJet p u v m n s t) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro k _
  rw [iteratedDeriv_twoJet_left p hE]
  exact fun s => (twoJet_hasDerivAt_left p hE u v (m+k) n s t).differentiableAt

private theorem twoJet_smooth_right (p : Measure (V ι)) (hE : HasRadialEnvelopes p)
    (u v : V ι) (m n : ℕ) (s : ℝ) :
    ContDiff ℝ ∞ (fun t => twoJet p u v m n s t) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro k _
  rw [iteratedDeriv_twoJet_right p hE]
  exact fun t => (twoJet_hasDerivAt_right p hE u v m (n+k) s t).differentiableAt

private theorem mgfTwo_pos (p : Measure (V ι)) [IsProbabilityMeasure p] (hE : HasRadialEnvelopes p)
    (u v : V ι) (s t : ℝ) : 0 < mgfTwo p u v s t := by
  unfold mgfTwo
  apply integral_exp_pos
  have hC : Continuous (fun z : V ι => Real.exp (s*inner ℝ u z+t*inner ℝ v z)) := by fun_prop
  have hH : 0 ≤ |s| * ‖u‖+|t| * ‖v‖ := by positivity
  apply (hE 0 _ hH).mono' hC.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  rw [pow_zero,one_mul,Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_exp]
  calc
    _ ≤ |s| * |inner ℝ u z|+|t| * |inner ℝ v z| := by
      rw [← abs_mul,← abs_mul]
      exact add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ _ := by
      rw [add_mul,mul_assoc,mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u z) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v z) (abs_nonneg _))

private theorem mgfTwo_zero_zero (p : Measure (V ι)) [IsProbabilityMeasure p] (u v : V ι) :
    mgfTwo p u v 0 0 = 1 := by
  simp [mgfTwo]

/-- The actual two-direction normalized MGF, equal to one on either
coordinate axis. -/
def normalizedMgfTwo (p : Measure (V ι)) (u v : V ι) (s t : ℝ) : ℝ :=
  mgfTwo p u v s t / (mgfTwo p u v s 0 * mgfTwo p u v 0 t)

/-- The purely algebraic raw MGF, with actual joint moments as its
coefficients and the exact two factorials. -/
def rawMomentBiSeries (p : Measure (V ι)) (u v : V ι) : BiSeries ℝ :=
  PowerSeries.mk fun m => PowerSeries.mk fun n =>
    twoJet p u v m n 0 0/((m.factorial : ℝ)*(n.factorial : ℝ))

/-- Exact normalization in the formal series ring, using the true
one-dimensional marginals in each separate variable. -/
def normalizedMomentBiSeries (p : Measure (V ι)) (u v : V ι) : BiSeries ℝ :=
  rawMomentBiSeries p u v * ((taylor (fun s => mgfTwo p u v s 0))⁻¹).map PowerSeries.C *
    PowerSeries.C ((taylor (fun t => mgfTwo p u v 0 t))⁻¹)

private def smoothConst : ℝ →+* smoothFunctions where
  toFun c := ⟨fun _ => c,show ContDiff ℝ ∞ (fun _ : ℝ => c) from contDiff_const⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem taylor_inv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hne : ∀ x, f x ≠ 0) :
    taylor (fun x => (f x)⁻¹) = (taylor f)⁻¹ := by
  have hne' : PowerSeries.constantCoeff (taylor f) ≠ 0 := by simp [hne 0]
  have h := (PowerSeries.eq_mul_inv_iff_mul_eq
    (φ₁ := taylor (fun x => (f x)⁻¹)) (φ₂ := 1) hne').mpr
  rw [one_mul] at h
  apply h
  have hI : ContDiff ℝ ∞ (fun x => (f x)⁻¹) := hf.inv hne
  rw [← taylor_mul hI hf,show (fun x => (f x)⁻¹)*f = (fun _ => 1) by
    funext x; exact inv_mul_cancel₀ (hne x)]
  exact taylor_const 1

private theorem normalize_real_taylor (p : Measure (V ι)) [IsProbabilityMeasure p]
    (hE : HasRadialEnvelopes p) (u v : V ι) (t : ℝ) :
    taylor (fun s => normalizedMgfTwo p u v s t) =
      taylor (fun s => mgfTwo p u v s t)*
      (taylor (fun s => mgfTwo p u v s 0))⁻¹ * PowerSeries.C ((mgfTwo p u v 0 t)⁻¹) := by
  have h (x : ℝ) : ContDiff ℝ ∞ (fun s => mgfTwo p u v s x) := by
    simp_rw [mgfTwo_eq_twoJet]
    exact twoJet_smooth_left p hE u v 0 0 x
  have he (s : ℝ) : normalizedMgfTwo p u v s t =
    mgfTwo p u v s t*(mgfTwo p u v s 0)⁻¹*(mgfTwo p u v 0 t)⁻¹ := by
    rw [normalizedMgfTwo,div_eq_mul_inv,mul_inv]
    ring
  simp_rw [he]
  change taylor (((fun s => mgfTwo p u v s t)*(fun s => (mgfTwo p u v s 0)⁻¹)) *
    (fun _ => (mgfTwo p u v 0 t)⁻¹)) = _
  have hne : ∀ s, mgfTwo p u v s 0 ≠ 0 := fun s => (mgfTwo_pos p hE u v s 0).ne'
  have hI : ContDiff ℝ ∞ (fun s => (mgfTwo p u v s 0)⁻¹) := (h 0).inv hne
  have hP : ContDiff ℝ ∞ ((fun s => mgfTwo p u v s t)*(fun s => (mgfTwo p u v s 0)⁻¹)) := (h t).mul hI
  rw [taylor_mul hP contDiff_const,taylor_mul (h t) hI,taylor_inv (h 0) hne,taylor_const]

/-- All coefficients of the normalized ordinary real two-direction
Taylor series equal the exact normalized formal moment series. -/
theorem normalizedMgfTwo_bivariate (p : Measure (V ι)) [IsProbabilityMeasure p]
    (hE : HasRadialEnvelopes p) (u v : V ι) :
    ∃ hS : ∀ m, ContDiff ℝ ∞
        (fun t => iteratedDeriv m (fun x => normalizedMgfTwo p u v x t) 0/(m.factorial : ℝ)),
      bivariateTaylor (normalizedMgfTwo p u v) hS = normalizedMomentBiSeries p u v := by
  have hR m : ContDiff ℝ ∞ (fun t => iteratedDeriv m (fun x => mgfTwo p u v x t) 0/(m.factorial : ℝ)) := by
    simp_rw [mgfTwo_eq_twoJet,iteratedDeriv_twoJet_left p hE,zero_add]
    exact (twoJet_smooth_right p hE u v m 0 0).div_const _
  let A := smoothOuterTaylor (mgfTwo p u v) hR
  let B := taylor (fun s => mgfTwo p u v s 0)
  let fu := fun t => mgfTwo p u v 0 t
  have hfu : ContDiff ℝ ∞ fu := by
    simp_rw [fu,mgfTwo_eq_twoJet]
    exact twoJet_smooth_right p hE u v 0 0 0
  have hne : ∀ t, fu t ≠ 0 := fun t => (mgfTwo_pos p hE u v 0 t).ne'
  let fi : smoothFunctions := ⟨fun t => (fu t)⁻¹,hfu.inv hne⟩
  let Z := A * (B⁻¹).map smoothConst * PowerSeries.C fi
  have hEval t : Z.map (smoothEval t) = taylor (fun s => normalizedMgfTwo p u v s t) := by
    rw [normalize_real_taylor p hE]
    change (PowerSeries.map (smoothEval t)) (A*(B⁻¹).map smoothConst*PowerSeries.C fi) = _
    rw [map_mul,map_mul,PowerSeries.map_C,smoothOuterTaylor_eval]
    congr 1
  have hCoef (m : ℕ) : (PowerSeries.coeff m Z).1 =
      fun t => iteratedDeriv m (fun x => normalizedMgfTwo p u v x t) 0/(m.factorial : ℝ) := by
    funext t
    have h := congrArg (PowerSeries.coeff m) (hEval t)
    rw [PowerSeries.coeff_map,coeff_taylor] at h
    exact h
  have hSmooth m : ContDiff ℝ ∞
      (fun t => iteratedDeriv m (fun x => normalizedMgfTwo p u v x t) 0/(m.factorial : ℝ)) := by
    rw [← hCoef m]
    exact (PowerSeries.coeff m Z).2
  refine ⟨hSmooth, ?_⟩
  have hOuter : smoothOuterTaylor (normalizedMgfTwo p u v) hSmooth = Z := by
    apply PowerSeries.ext
    intro m
    apply Subtype.ext
    rw [smoothOuterTaylor,PowerSeries.coeff_mk]
    exact (hCoef m).symm
  unfold bivariateTaylor
  rw [hOuter]
  change (PowerSeries.map taylorHom) (A*(B⁻¹).map smoothConst*PowerSeries.C fi) = _
  rw [normalizedMomentBiSeries,map_mul,map_mul,PowerSeries.map_C]
  have hA : A.map taylorHom = rawMomentBiSeries p u v := by
    ext m n
    rw [PowerSeries.coeff_map,show A = smoothOuterTaylor (mgfTwo p u v) hR from rfl,
      smoothOuterTaylor,PowerSeries.coeff_mk,rawMomentBiSeries,PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
    change PowerSeries.coeff n (taylor (fun t => iteratedDeriv m (fun x => mgfTwo p u v x t) 0/
      (m.factorial : ℝ))) = _
    rw [coeff_taylor]
    simp_rw [mgfTwo_eq_twoJet,iteratedDeriv_twoJet_left p hE,zero_add,div_eq_mul_inv]
    rw [iteratedDeriv_mul_const_field,iteratedDeriv_twoJet_right p hE,zero_add,mul_inv]
    ring
  have hB : (PowerSeries.map taylorHom) ((B⁻¹).map smoothConst) = (B⁻¹).map PowerSeries.C := by
    ext m n
    simp only [PowerSeries.coeff_map]
    change PowerSeries.coeff n (taylor (fun _ => PowerSeries.coeff m (B⁻¹))) = _
    rw [taylor_const]
  have hi : taylorHom fi = (taylor fu)⁻¹ := taylor_inv hfu hne
  rw [hA,hB,hi]

/-- Exact analytic identification for the genuine Gaussian posterior
joint law: the outer formal logarithm of the normalized moment series
has exactly the mixed Taylor coefficients of the ordinary log MGF
ratio. The remaining link to the matrix majorant is the multivariate
Appell-to-directional specialization, not differentiability. -/
theorem jointLaw_normLog_mixed_coeff [DecidableEq ι]
    (μ : Measure (V ι)) [IsProbabilityMeasure μ] (F : V ι → ℝ)
    {a : NNReal} (ha : 0 < a) (hF : ContDiff ℝ 1 F) (hL : LipschitzWith a (fderiv ℝ F))
    {r : ℝ} (hr : 0 < r) (y : V ι) (u v : V (Sum ι ι)) (m n : ℕ) :
    let p := jointLaw μ r y F a
    bicoeff (PowerSeries.logOf (normalizedMomentBiSeries p u v)) m n =
      iteratedDeriv n (fun t => iteratedDeriv m (fun s => Real.log (normalizedMgfTwo p u v s t)) 0) 0 /
        ((m.factorial : ℝ)*(n.factorial : ℝ)) := by
  intro p
  let : IsProbabilityMeasure p := jointLaw_isProbability μ r y F a hF hL
  have hE : HasRadialEnvelopes p := fun m _ hR => jointLaw_integrable_norm_exp μ F ha hL hr y m hR
  obtain ⟨hS, hEq⟩ := normalizedMgfTwo_bivariate p hE u v
  have hp (s t : ℝ) := mgfTwo_pos p hE u v s t
  rw [← hEq]
  apply bivariateTaylor_log_mixed _ hS
  · intro t
    unfold normalizedMgfTwo
    have hs (b : ℝ) : ContDiff ℝ ∞ (fun s => mgfTwo p u v s b) := by
      simp_rw [mgfTwo_eq_twoJet]
      exact twoJet_smooth_left p hE u v 0 0 b
    exact (hs t).div ((hs 0).mul contDiff_const)
      (fun s => mul_ne_zero (hp s 0).ne' (hp 0 t).ne')
  · intro s t
    exact div_pos (hp s t) (mul_pos (hp s 0) (hp 0 t))
  · intro t
    rw [normalizedMgfTwo,mgfTwo_zero_zero,one_mul,div_self (hp 0 t).ne']

/-- Positive bidegrees are unchanged by the two marginal logarithms.
The formal normalized series therefore computes the actual mixed
cumulant of the unnormalized joint moment-generating function. -/
theorem jointLaw_logMgf_mixed_coeff [DecidableEq ι]
    (μ : Measure (V ι)) [IsProbabilityMeasure μ] (F : V ι → ℝ)
    {a : NNReal} (ha : 0 < a) (hF : ContDiff ℝ 1 F) (hL : LipschitzWith a (fderiv ℝ F))
    {r : ℝ} (hr : 0 < r) (y : V ι) (u v : V (Sum ι ι)) {m n : ℕ} (hm : 0<m) (hn : 0<n) :
    let p := jointLaw μ r y F a
    bicoeff (PowerSeries.logOf (normalizedMomentBiSeries p u v)) m n =
      iteratedDeriv n (fun t => iteratedDeriv m (fun s => Real.log (mgfTwo p u v s t)) 0) 0 /
        ((m.factorial : ℝ)*(n.factorial : ℝ)) := by
  intro p
  let : IsProbabilityMeasure p := jointLaw_isProbability μ r y F a hF hL
  have hE : HasRadialEnvelopes p := fun m _ hR => jointLaw_integrable_norm_exp μ F ha hL hr y m hR
  have hp (s t : ℝ) := mgfTwo_pos p hE u v s t
  have hsmooth (t : ℝ) : ContDiff ℝ ∞ (fun s => Real.log (mgfTwo p u v s t)) := by
    apply ContDiff.log _ (fun s => (hp s t).ne')
    simp_rw [mgfTwo_eq_twoJet]
    exact twoJet_smooth_left p hE u v 0 0 t
  have hlog (s t : ℝ) : Real.log (normalizedMgfTwo p u v s t) =
      Real.log (mgfTwo p u v s t)-Real.log (mgfTwo p u v s 0)-Real.log (mgfTwo p u v 0 t) := by
    rw [normalizedMgfTwo,Real.log_div (hp s t).ne' (mul_ne_zero (hp s 0).ne' (hp 0 t).ne'),
      Real.log_mul (hp s 0).ne' (hp 0 t).ne']
    ring
  have hLeft (t : ℝ) :
      iteratedDeriv m (fun s => Real.log (normalizedMgfTwo p u v s t)) 0 =
      iteratedDeriv m (fun s => Real.log (mgfTwo p u v s t)) 0-
        iteratedDeriv m (fun s => Real.log (mgfTwo p u v s 0)) 0 := by
    simp_rw [hlog]
    have hh : (fun s => Real.log (mgfTwo p u v s t)-Real.log (mgfTwo p u v s 0)-Real.log (mgfTwo p u v 0 t)) =
        fun s => -Real.log (mgfTwo p u v 0 t)+(Real.log (mgfTwo p u v s t)-Real.log (mgfTwo p u v s 0)) := by
      funext s; ring
    rw [hh,iteratedDeriv_const_add hm,iteratedDeriv_fun_sub
      ((hsmooth t).of_le (by simp)).contDiffAt ((hsmooth 0).of_le (by simp)).contDiffAt]
  rw [jointLaw_normLog_mixed_coeff μ F ha hF hL hr y u v m n]
  change iteratedDeriv n (fun t => iteratedDeriv m (fun s => Real.log (normalizedMgfTwo p u v s t)) 0) 0 / _ = _
  simp_rw [hLeft]
  have hh : (fun t => iteratedDeriv m (fun s => Real.log (mgfTwo p u v s t)) 0-
        iteratedDeriv m (fun s => Real.log (mgfTwo p u v s 0)) 0) =
      fun t => -iteratedDeriv m (fun s => Real.log (mgfTwo p u v s 0)) 0+
        iteratedDeriv m (fun s => Real.log (mgfTwo p u v s t)) 0 := by
    funext t; ring
  rw [hh,iteratedDeriv_const_add hn]

end ActualNormalized

section RepeatedForceDirection

open scoped PowerSeries ContDiff
open ColdStartV13.CumulantMajorant

/-- The position and force slots of the normalized graph are independent
Euclidean embeddings, with a literal zero in the other block. -/
def jointPositionDirection (v : V ι) : V (Sum ι ι) :=
  WithLp.toLp 2 (Sum.elim (fun i => v i) (fun _ => 0))

def jointForceDirection (v : V ι) : V (Sum ι ι) :=
  WithLp.toLp 2 (Sum.elim (fun _ => 0) (fun i => v i))

private theorem inner_jointPositionDirection [DecidableEq ι] (F : V ι → ℝ) (a r : ℝ) (v z : V ι) :
    inner ℝ (jointPositionDirection v) (jointMap F a r z) =
      inner ℝ z v/(Real.sqrt 2*r) := by
  rw [real_inner_comm v z,PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_sum_type]
  simp only [jointPositionDirection,PiLp.toLp_apply,Sum.elim_inl,Sum.elim_inr,
    Real.inner_apply,jointMap_position,zero_mul,Finset.sum_const_zero,add_zero,mul_div_assoc,
    Finset.sum_div]

private theorem inner_jointForceDirection [DecidableEq ι] (F : V ι → ℝ) (a r : ℝ) (v z : V ι) :
    inner ℝ (jointForceDirection v) (jointMap F a r z) =
      fderiv ℝ F z v/(a*(Real.sqrt 2*r)) := by
  rw [← inner_gradient_left,real_inner_comm v (gradient F z),PiLp.inner_apply,PiLp.inner_apply,
    Fintype.sum_sum_type]
  simp only [jointForceDirection,PiLp.toLp_apply,Sum.elim_inl,Sum.elim_inr,
    Real.inner_apply,jointMap_score,zero_mul,Finset.sum_const_zero,zero_add,mul_div_assoc,
    Finset.sum_div]

/-- The first-order force slot and a repeated position direction give
an actual analytic Appendix A force derivative, with exact physical
Gaussian-width scaling. This rank-one identity does not claim the full
split operator estimate on its own. -/
theorem jointLaw_force_repeated_from_logCoeff [DecidableEq ι]
    (μ : Measure (V ι)) [IsProbabilityMeasure μ] (F : V ι → ℝ)
    {a : NNReal} (ha : 0 < a) (hF : ContDiff ℝ 1 F) (hL : LipschitzWith a (fderiv ℝ F))
    {r : ℝ} (hr : 0 < r) (y w v : V ι) {n : ℕ} (hn : 0<n) :
    let p := jointLaw μ r y F a
    let G := normalizedMomentBiSeries p (jointForceDirection w) (jointPositionDirection v)
    iteratedDeriv n (fun t : ℝ => ∫ z, fderiv ℝ F z w ∂posterior μ r (y+t • v)) 0 =
      ((a:ℝ)*(Real.sqrt 2*r))*(Real.sqrt 2/r)^n*(n.factorial : ℝ)*
        bicoeff (PowerSeries.logOf G) 1 n := by
  intro p G
  let J := jointMap F a r
  let U := jointForceDirection w
  let Vv := jointPositionDirection v
  let A := (a:ℝ)*(Real.sqrt 2*r)
  let B := Real.sqrt 2/r
  let BB := scoreObservable F hF hL w
  have hR : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hA : 0 < A := mul_pos ha (mul_pos hR hr)
  have hI : LipschitzWith ⟨r⁻¹,inv_nonneg.mpr hr.le⟩ J := jointMap_lipschitz F ha hr hL
  let : IsProbabilityMeasure p := jointLaw_isProbability μ r y F a hF hL
  have hE : HasRadialEnvelopes p := fun m _ hR' => jointLaw_integrable_norm_exp μ F ha hL hr y m hR'
  let L := fun s t => Real.log (mgfTwo p U Vv s t)
  have hq (s t : ℝ) : jointLogPartition μ r y BB (t • v) s = L (A*s) (B*t) := by
    unfold jointLogPartition L mgfTwo
    congr 1
    change _ = ∫ z, Real.exp (A*s*inner ℝ U z+B*t*inner ℝ Vv z) ∂((posterior μ r y).map J)
    rw [integral_map hI.continuous.measurable.aemeasurable
      ((by fun_prop : Continuous (fun z => Real.exp (A*s*inner ℝ U z+B*t*inner ℝ Vv z))).aestronglyMeasurable)]
    congr 1
    funext z
    congr 1
    rw [show inner ℝ U (J z) = _ from inner_jointForceDirection F a r w z,
      show inner ℝ Vv (J z) = _ from inner_jointPositionDirection F a r v z]
    change s * fderiv ℝ F z w + inner ℝ z (t • v)/r^2 = _
    rw [inner_smul_right]
    dsimp [A,B]
    field_simp [hr.ne',hR.ne']
  let D := fun t => deriv (fun s => L s t) 0
  have hD (t : ℝ) : HasDerivAt (fun s => L s t)
      (twoJet p U Vv 1 0 0 t / mgfTwo p U Vv 0 t) 0 := by
    unfold L
    simp_rw [mgfTwo_eq_twoJet]
    exact (twoJet_hasDerivAt_left p hE U Vv 0 0 0 t).log
      (by simpa only [← mgfTwo_eq_twoJet] using (mgfTwo_pos p hE U Vv 0 t).ne')
  have hSmooth : ContDiff ℝ ∞ D := by
    have he : D = fun t => twoJet p U Vv 1 0 0 t / mgfTwo p U Vv 0 t :=
      funext (fun t => (hD t).deriv)
    rw [he]
    simp_rw [mgfTwo_eq_twoJet]
    exact (twoJet_smooth_right p hE U Vv 1 0 0).div (twoJet_smooth_right p hE U Vv 0 0 0)
      (fun t => by simpa only [← mgfTwo_eq_twoJet] using (mgfTwo_pos p hE U Vv 0 t).ne')
  have hu (t : ℝ) : (∫ z, fderiv ℝ F z w ∂posterior μ r (y+t • v)) = A*D (B*t) := by
    have ht := (jointLogPartition_hasDerivAt_score_zero μ hr y (t • v) BB rfl).deriv
    have hc : HasDerivAt (fun s : ℝ => A*s) A 0 := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id (0:ℝ)).const_mul A)
    have hd : HasDerivAt (fun s => L s (B*t))
        (twoJet p U Vv 1 0 0 (B*t) / mgfTwo p U Vv 0 (B*t)) ((fun s : ℝ => A*s) 0) := by
      simpa only [mul_zero] using hD (B*t)
    have hs := hd.comp 0 hc
    have hh := hs.deriv
    change deriv (fun s => L (A*s) (B*t)) 0 = _ at hh
    rw [funext (fun s => hq s t)] at ht
    rw [hh] at ht
    rw [show D (B*t) = _ from (hD (B*t)).deriv]
    exact ht.symm.trans (mul_comm _ _)
  rw [funext hu,iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul (hSmooth.of_le (by simp))]
  change A*(B^n*iteratedDeriv n D (B*0)) =
    A*B^n*(n.factorial : ℝ)*bicoeff (PowerSeries.logOf G) 1 n
  rw [mul_zero]
  have hG := jointLaw_logMgf_mixed_coeff μ F ha hF hL hr y U Vv (by decide : (0:ℕ)<1) hn
  change bicoeff (PowerSeries.logOf G) 1 n = _ at hG
  have he : (fun t => iteratedDeriv 1 (fun s => Real.log (mgfTwo p U Vv s t)) 0) = D := by
    funext t
    rw [iteratedDeriv_one]
  rw [he,Nat.factorial_one,Nat.cast_one,one_mul] at hG
  rw [hG]
  have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

end RepeatedForceDirection

end

end ColdStartV13.CumulantAnalytic
