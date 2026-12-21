import ColdStartV13.HeatSpatialJets
import ColdStartV13.GainFlowJoint

/-! Joint Gaussian moment regularity in positive variance and center. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter Metric
open ColdStartV13.HeatEquation ColdStartV13.HeatSpatialJets ColdStartV13.PosteriorMixedJets
open scoped Topology NNReal

namespace ColdStartV13.HeatMomentJoint

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
private local instance : NormedAddCommGroup ((ℝ×E)→L[ℝ]ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((ℝ×E)→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E→L[ℝ]ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E→L[ℝ]ℝ) := ContinuousLinearMap.toNormedSpace

open private polynomial_gaussian_bound spatialMoment_integrable from ColdStartV13.HeatSpatialJets
open private weight_time_hasDerivAt from ColdStartV13.HeatEquation

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
omit [BorelSpace E] in
private theorem polynomial_window_bound (B : Observable E) {b : ℝ} (hb : 0 < b)
    (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℝ), 0 < u → u ≤ b → ∀ x y : E, ‖y‖ ≤ R →
      weight u y x* |B x| *(1+‖x-y‖)^n ≤ C := by
  obtain ⟨C,hC,hB⟩ := polynomial_gaussian_bound B hb R hR n
  refine ⟨C,hC,fun u hu hub x y hy => ?_⟩
  apply le_trans _ (hB x y hy)
  have hW : weight u y x ≤ weight b y x := by
    unfold weight
    apply Real.exp_le_exp.mpr
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hW (abs_nonneg _)) (by positivity)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem spatialMoment_joint_continuousAt (p : Measure E) [IsProbabilityMeasure p]
    (B : Observable E) {q : ℝ×E} (hq : 0 < q.1) :
    ContinuousAt (fun z : ℝ×E => spatialMoment p z.1 B z.2) q := by
  let b := q.1+1
  let R := ‖q.2‖+1
  obtain ⟨C,_,hC⟩ := polynomial_window_bound B (show 0 < b by dsimp [b]; linarith)
    R (by dsimp [R]; positivity) 0
  let F := fun (z : ℝ×E) (x : E) => weight z.1 z.2 x*B x
  have hW (z : ℝ×E) : Continuous (weight z.1 z.2) := by unfold weight; fun_prop
  have hF (z : ℝ×E) : AEStronglyMeasurable (F z) p :=
    ((hW z).measurable.mul B.measurable).aestronglyMeasurable
  have hloc : ∀ᶠ z : ℝ×E in 𝓝 q, 0 < z.1 ∧ z.1 < b ∧ ‖z.2‖ < R :=
    (continuousAt_const.eventually_lt continuous_fst.continuousAt hq).and
      ((continuous_fst.continuousAt.eventually_lt continuousAt_const (by dsimp [b]; linarith)).and
      (continuous_snd.norm.continuousAt.eventually_lt continuousAt_const (by dsimp [R]; linarith)))
  have hbnd : ∀ᶠ z in 𝓝 q, ∀ᵐ x ∂p, ‖F z x‖ ≤ C := by
    filter_upwards [hloc] with z hz
    refine ae_of_all _ fun x => ?_
    change ‖weight z.1 z.2 x*B x‖ ≤ C
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ weight _ _ _ from Real.exp_nonneg _),Real.norm_eq_abs]
    simpa only [pow_zero,mul_one] using hC z.1 hz.1 hz.2.1.le x z.2 hz.2.2.le
  have hP (x : E) : ContinuousAt (fun z : ℝ×E => F z x) q := by
    have hn : Continuous (fun z : ℝ×E => -‖x-z.2‖^2) := by fun_prop
    have hd : Continuous (fun z : ℝ×E => 2*z.1) := by fun_prop
    exact (Real.continuous_exp.continuousAt.comp
      (hn.continuousAt.div hd.continuousAt (by positivity))).mul continuousAt_const
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall hF) hbnd (integrable_const _) (Eventually.of_forall hP)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The actual variance derivative of an arbitrary Gaussian-damped
polynomial-growth observable. No prior moments are required. -/
theorem spatialMoment_variance_hasDerivAt (p : Measure E) [IsProbabilityMeasure p]
    (B : Observable E) {u : ℝ} (hu : 0 < u) (y : E) :
    HasDerivAt (fun t => spatialMoment p t B y)
      ((∫ x, weight u y x*B x*‖x-y‖^2 ∂p)/(2*u^2)) u := by
  let a := u/2
  let b := 2*u
  let S := Ioo a b
  let F := fun (t : ℝ) (x : E) => weight t y x*B x
  let D := fun (t : ℝ) (x : E) => weight t y x*B x*‖x-y‖^2/(2*t^2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hS : S ∈ 𝓝 u := Ioo_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith)
  obtain ⟨C,hC,hB⟩ := polynomial_window_bound B hb ‖y‖ (norm_nonneg _) 2
  have hW (t : ℝ) : Continuous (weight t y) := by unfold weight; fun_prop
  have hF (t : ℝ) : AEStronglyMeasurable (F t) p :=
    ((hW t).measurable.mul B.measurable).aestronglyMeasurable
  have hD (t : ℝ) : AEStronglyMeasurable (D t) p := by
    have hh : Measurable (D t) := ((hW t).measurable.mul B.measurable).mul
        ((continuous_id.sub continuous_const).norm.pow 2).measurable |>.div_const _
    exact hh.aestronglyMeasurable
  have hdom (x : E) (t : ℝ) (ht : t ∈ S) : ‖D t x‖ ≤ C/(2*a^2) := by
    have hta : a < t := ht.1
    have htb : t < b := ht.2
    have hpos : 0 < t := ha.trans hta
    change ‖weight t y x*B x*‖x-y‖^2/(2*t^2)‖ ≤ _
    rw [norm_div,norm_mul,norm_mul,Real.norm_of_nonneg (show 0 ≤ weight _ _ _ from Real.exp_nonneg _),
      Real.norm_of_nonneg (sq_nonneg ‖x-y‖),Real.norm_of_nonneg (by positivity : 0 ≤ 2*t^2),
      Real.norm_eq_abs]
    apply (div_le_div_of_nonneg_right _ (by positivity)).trans
      (div_le_div_of_nonneg_left hC (by positivity) (by gcongr))
    apply le_trans _ (hB t hpos htb.le x y le_rfl)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖x-y‖ ≤ 1+‖x-y‖) 2)
      (mul_nonneg (show 0 ≤ weight t y x from Real.exp_nonneg _) (abs_nonneg _))
  have hder (x : E) (t : ℝ) (ht : t ∈ S) : HasDerivAt (fun v => F v x) (D t x) t := by
    have hh := (weight_time_hasDerivAt (ha.trans ht.1) y x).mul_const (B x)
    convert hh using 1
    dsimp [D]
    ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hS (Eventually.of_forall hF)
    (spatialMoment_integrable p hu B y) (hD u) (ae_of_all _ hdom)
    (integrable_const (C/(2*a^2))) (ae_of_all _ hder)).2
  rw [show (∫ x, D u x ∂p) = (∫ x, weight u y x*B x*‖x-y‖^2 ∂p)/(2*u^2) from integral_div _ _] at h
  exact h

omit [FiniteDimensional ℝ E] in
/-- The squared-position polynomial observable. -/
def normSqObservable : Observable E where
  val x := ‖x‖^2
  measurable := continuous_norm.pow 2 |>.measurable
  exponent := 2
  bound := 1
  nonneg := zero_le_one
  growth x := by rw [abs_of_nonneg (sq_nonneg _),one_mul]; gcongr; linarith

private abbrev M (p : Measure E) (B : Observable E) (q : ℝ×E) : ℝ :=
  spatialMoment p q.1 B q.2

private abbrev b₀ := stdOrthonormalBasis ℝ E

omit [BorelSpace E] in
def spatialPart (p : Measure E) (B : Observable E) (q : ℝ×E) : E →L[ℝ] ℝ :=
  ∑ i, ((M p (B.mul (dirObservable 1 (b₀ i))) q - inner ℝ q.2 (b₀ i)*M p B q)/q.1) •
    innerSL ℝ (b₀ i)

omit [BorelSpace E] in
def temporalPart (p : Measure E) (B : Observable E) (q : ℝ×E) : ℝ :=
  (M p (B.mul normSqObservable) q -
    2*(∑ i, inner ℝ q.2 (b₀ i)*M p (B.mul (dirObservable 1 (b₀ i))) q) +
    ‖q.2‖^2*M p B q)/(2*q.1^2)

private theorem spatialPart_eq_fderiv (p : Measure E) [IsProbabilityMeasure p]
    (B : Observable E) (q : ℝ×E) (hq : 0 < q.1) :
    spatialPart p B q = fderiv ℝ (spatialMoment p q.1 B) q.2 := by
  ext z
  conv_rhs => rw [← (b₀ : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E).sum_repr' z]
  simp only [spatialPart,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,
    innerSL_apply_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [spatialMoment_fderiv_apply p hq,mul_comm]

private theorem spatialPart_continuousAt (p : Measure E) [IsProbabilityMeasure p]
    (B : Observable E) (q : ℝ×E) (hq : 0 < q.1) :
    ContinuousAt (spatialPart p B) q := by
  unfold spatialPart
  have hM (A : Observable E) : ContinuousAt (M p A) q :=
    spatialMoment_joint_continuousAt p A hq
  apply tendsto_finsetSum
  intro i _
  have hInner : ContinuousAt (fun z : ℝ×E => inner ℝ z.2 (b₀ i)) q :=
    (continuous_snd.inner continuous_const).continuousAt
  exact (((hM _).sub (hInner.mul (hM B))).div continuous_fst.continuousAt hq.ne').smul
    continuousAt_const

private theorem moment_weighted_displacement_sq_eq (p : Measure E) [IsProbabilityMeasure p]
    (B : Observable E) (q : ℝ×E) (hq : 0 < q.1) :
    (∫ x, weight q.1 q.2 x*B x*‖x-q.2‖^2 ∂p) =
      M p (B.mul normSqObservable) q -
        2*(∑ i, inner ℝ q.2 (b₀ i)*M p (B.mul (dirObservable 1 (b₀ i))) q) +
        ‖q.2‖^2*M p B q := by
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := b₀
  let A := fun x : E => weight q.1 q.2 x*(B.mul normSqObservable) x
  let T := fun (i : Fin (Module.finrank ℝ E)) (x : E) =>
    inner ℝ q.2 (b i)*(weight q.1 q.2 x*(B.mul (dirObservable 1 (b i))) x)
  let C := fun x : E => ‖q.2‖^2*(weight q.1 q.2 x*B x)
  have hA : Integrable A p := spatialMoment_integrable _ hq _ _
  have hT (i : Fin (Module.finrank ℝ E)) : Integrable (T i) p :=
    (spatialMoment_integrable _ hq _ _).const_mul _
  have hC : Integrable C p := (spatialMoment_integrable _ hq _ _).const_mul _
  have h (x : E) : weight q.1 q.2 x*B x*‖x-q.2‖^2 =
      A x - 2*(∑ i, T i x)+C x := by
    have hxy : inner ℝ x q.2 = ∑ i, inner ℝ q.2 (b i)*inner ℝ x (b i) := by
      conv_lhs => rw [← b.sum_repr' q.2,inner_sum]
      simp only [real_inner_smul_right]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [real_inner_comm (b i) q.2]
    rw [norm_sub_sq_real,hxy]
    simp only [A,T,C,Observable.mul,dirObservable,normSqObservable,
      one_pow,div_one]
    simp_rw [show ∀ i, inner ℝ q.2 (b i)*(weight q.1 q.2 x*(B x*inner ℝ x (b i))) =
      (weight q.1 q.2 x * B x)*(inner ℝ q.2 (b i)*inner ℝ x (b i)) from fun i => by ring,
      ← Finset.mul_sum]
    ring
  simp_rw [h]
  have hR : Integrable (fun x => (2:ℝ)*(∑ i, T i x)) p :=
    (integrable_finsetSum Finset.univ (fun i _ => hT i)).const_mul 2
  have hL : Integrable (fun x => A x - 2*(∑ i, T i x)) p := hA.sub hR
  rw [integral_add hL hC,integral_sub hA hR,
    integral_const_mul,integral_finsetSum Finset.univ (fun i _ => hT i)]
  simp_rw [C,T,integral_const_mul]
  rfl

/-- Full Fréchet derivative of the Gaussian moment in variance and
center on the positive-variance domain. -/
theorem spatialMoment_joint_hasFDerivAt (p : Measure E) [IsProbabilityMeasure p]
    (B : Observable E) (q : ℝ×E) (hq : 0 < q.1) :
    HasFDerivAt (M p B) ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (temporalPart p B q) +
      (spatialPart p B q).comp (ContinuousLinearMap.snd ℝ ℝ E)) q := by
  have ht := spatialMoment_variance_hasDerivAt p B hq q.2
  rw [moment_weighted_displacement_sq_eq p B q hq] at ht
  exact ColdStartV13.GainFlowJoint.joint_hasFDerivAt_of_time_space (S:=Ioi 0) isOpen_Ioi
    (fun u y => spatialMoment p u B y) (spatialPart p B)
    (fun s hs z => by
      rw [spatialPart_eq_fderiv p B (s,z) hs]
      exact (spatialMoment_hasFDerivAt p hs B z).differentiableAt.hasFDerivAt) hq q.2
    (temporalPart p B q) ht (spatialPart_continuousAt p B q hq)

/-- The open domain for the actual positive-variance Gaussian kernel. -/
def positiveVariance (E : Type*) : Set (ℝ×E) := {q | 0 < q.1}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem isOpen_positiveVariance : IsOpen (positiveVariance E) :=
  isOpen_lt continuous_const continuous_fst

/-- Every joint variance-center derivative of a polynomial-growth
Gaussian moment exists on the positive-variance domain. The exact
first derivative closes in the same moment algebra. -/
theorem spatialMoment_joint_contDiffOn_nat (p : Measure E) [IsProbabilityMeasure p]
    (n : ℕ) (B : Observable E) :
    ContDiffOn ℝ (n:WithTop ℕ∞) (fun q : ℝ×E => spatialMoment p q.1 B q.2)
      (positiveVariance E) := by
  induction n generalizing B with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun q hq => (spatialMoment_joint_continuousAt p B hq).continuousWithinAt
  | succ n ih =>
    let S := positiveVariance E
    have hS : IsOpen S := isOpen_positiveVariance
    have hu (q : ℝ×E) (hq : q ∈ S) : 0 < q.1 := hq
    have hi (v : E) : ContDiffOn ℝ (n:WithTop ℕ∞) (fun q : ℝ×E => inner ℝ q.2 v) S := by
      rw [show (fun q : ℝ×E => inner ℝ q.2 v) = fun q => innerSL ℝ v q.2 from
        funext fun q => real_inner_comm _ _]
      exact ((innerSL ℝ v).contDiff.comp contDiff_snd).contDiffOn
    have hn : ContDiffOn ℝ (n:WithTop ℕ∞) (fun q : ℝ×E => ‖q.2‖^2) S :=
      ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffOn
    have hf : ContDiffOn ℝ (n:WithTop ℕ∞) (fun q : ℝ×E => q.1) S := contDiff_fst.contDiffOn
    have hd₂ : ContDiffOn ℝ (n:WithTop ℕ∞) (fun q : ℝ×E => 2*q.1^2) S :=
      contDiffOn_const.mul (hf.pow _)
    have hSp : ContDiffOn ℝ (n:WithTop ℕ∞) (spatialPart p B) S := by
      unfold spatialPart
      apply ContDiffOn.sum
      intro i _
      exact (((ih _).sub ((hi _).mul (ih _))).div hf (fun q hq => (hu q hq).ne')).smul
        contDiffOn_const
    have hTm : ContDiffOn ℝ (n:WithTop ℕ∞) (temporalPart p B) S := by
      unfold temporalPart
      have hsum : ContDiffOn ℝ (n:WithTop ℕ∞) (fun q => ∑ i,
          inner ℝ q.2 (b₀ i)*M p (B.mul (dirObservable 1 (b₀ i))) q) S :=
        ContDiffOn.sum (fun i _ => (hi _).mul (ih _))
      exact (((ih _).sub (contDiffOn_const.mul hsum)).add (hn.mul (ih _))).div hd₂
        (fun q hq => by have := hu q hq; positivity)
    let D := fun q : ℝ×E => (ContinuousLinearMap.fst ℝ ℝ E).smulRight (temporalPart p B q) +
      (spatialPart p B q).comp (ContinuousLinearMap.snd ℝ ℝ E)
    have hDer (q) (hq : q ∈ S) : HasFDerivAt (M p B) (D q) q :=
      spatialMoment_joint_hasFDerivAt p B q hq
    rw [Nat.cast_succ,(contDiffOn_succ_iff_fderivWithin hS.uniqueDiffOn)]
    refine ⟨fun q hq => (hDer q hq).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have hD : ContDiffOn ℝ (n:WithTop ℕ∞) D S := by
      have hEq : (fun q : ℝ×E => (ContinuousLinearMap.fst ℝ ℝ E).smulRight (temporalPart p B q)) =
          (fun q => temporalPart p B q • ContinuousLinearMap.fst ℝ ℝ E) := by
        funext q
        apply ContinuousLinearMap.ext
        intro w
        change w.1 * temporalPart p B q = temporalPart p B q * w.1
        exact mul_comm _ _
      unfold D
      refine ContDiffOn.add ?_ ?_
      · rw [hEq]
        exact hTm.smul contDiffOn_const
      · exact hSp.clm_comp contDiffOn_const
    exact hD.congr (fun q hq => (hDer q hq).hasFDerivWithinAt.fderivWithin (hS.uniqueDiffOn q hq))

open ColdStartV13.GaussianConvolution

open private normalizer_pos prefactor_pos from ColdStartV13.HeatEquation

/-- Joint positive-radius/center smoothness of the exact normalized
smoothed negative-log potential. -/
theorem smoothed_potential_joint_contDiffOn (μ : Measure E) [IsProbabilityMeasure μ]
    (n : ℕ) :
    ContDiffOn ℝ (n:WithTop ℕ∞) (fun q : ℝ×E => smoothedPotential μ q.1 q.2)
      (positiveVariance E) := by
  let S := positiveVariance E
  have hu (q : ℝ×E) (hq : q ∈ S) : 0 < q.1 := hq
  let T := fun q : ℝ×E => (q.1^2,q.2)
  have hT : ContDiff ℝ (n:WithTop ℕ∞) T := (contDiff_fst.pow 2).prodMk contDiff_snd
  have hmap : MapsTo T S S := fun q hq => by
    change 0 < q.1^2
    have := hu q hq
    positivity
  have hM := (spatialMoment_joint_contDiffOn_nat μ n Observable.one).comp hT.contDiffOn hmap
  have hN : ContDiffOn ℝ (n:WithTop ℕ∞) (fun q : ℝ×E => normalizer μ (q.1^2) q.2) S := by
    have hh (q : ℝ×E) : spatialMoment μ (q.1^2) Observable.one q.2 =
        normalizer μ (q.1^2) q.2 := by
      unfold spatialMoment normalizer
      simp only [Observable.one,mul_one]
    exact hM.congr (fun q _ => (hh q).symm)
  have hSqrt : ContDiffOn ℝ (n:WithTop ℕ∞) (fun q : ℝ×E => Real.sqrt (2*Real.pi*q.1^2)) S := by
    apply ContDiffOn.sqrt (contDiffOn_const.mul ((contDiff_fst.pow 2).contDiffOn))
    intro q hq
    have := hu q hq
    positivity
  have hpre : ContDiffOn ℝ (n:WithTop ℕ∞) (fun q : ℝ×E => prefactor E (q.1^2)) S := by
    exact (hSqrt.inv (fun q hq => by have := hu q hq; positivity)).pow _
  have hnz (q : ℝ×E) (hq : q ∈ S) : prefactor E (q.1^2)*normalizer μ (q.1^2) q.2 ≠ 0 :=
    (mul_pos (prefactor_pos (sq_pos_of_pos (hu q hq)))
      (normalizer_pos μ (sq_pos_of_pos (hu q hq)) q.2)).ne'
  refine (((hpre.mul hN).log hnz).neg).congr (fun q hq => ?_)
  unfold smoothedPotential prefactor normalizer weight
  simp only [norm_sub_rev q.2]

private def restrictCenter {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ((ℝ×E)→L[ℝ] V) →L[ℝ] (E→L[ℝ] V) :=
  (ContinuousLinearMap.compL ℝ E (ℝ×E) V).flip (ContinuousLinearMap.inr ℝ ℝ E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem restrictCenter_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : ℝ×E → V) (q : ℝ×E) (hD : DifferentiableAt ℝ F q) :
    restrictCenter (fderiv ℝ F q) = fderiv ℝ (fun z => F (q.1,z)) q.2 :=
  (hD.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)).fderiv.symm

/-- Partial center gradients are jointly smooth in positive radius and
center, including all derivatives needed for classical gain variation. -/
theorem smoothed_center_deriv_joint_contDiffOn (μ : Measure E) [IsProbabilityMeasure μ]
    (n : ℕ) :
    ContDiffOn ℝ (n:WithTop ℕ∞) (fun q : ℝ×E => fderiv ℝ (smoothedPotential μ q.1) q.2)
      (positiveVariance E) := by
  let S := positiveVariance E
  have hS : IsOpen S := isOpen_positiveVariance
  let F := fun q : ℝ×E => smoothedPotential μ q.1 q.2
  have hF : ContDiffOn ℝ ((n:WithTop ℕ∞)+1) F S := by
    simpa only [Nat.cast_succ] using smoothed_potential_joint_contDiffOn μ (n+1)
  have hD := hF.fderivWithin hS.uniqueDiffOn (m:=(n:WithTop ℕ∞)) (le_refl _)
  refine ((restrictCenter (E:=E) (V:=ℝ)).contDiff.comp_contDiffOn hD).congr (fun q hq => ?_)
  have hEq := fderivWithin_eq_fderiv (hS.uniqueDiffOn q hq)
    ((hF q hq).differentiableWithinAt (by simp) |>.differentiableAt (hS.mem_nhds hq))
  rw [Function.comp_apply,hEq]
  exact (restrictCenter_eq F q
    ((hF q hq).differentiableWithinAt (by simp) |>.differentiableAt (hS.mem_nhds hq))).symm

end
end ColdStartV13.HeatMomentJoint
