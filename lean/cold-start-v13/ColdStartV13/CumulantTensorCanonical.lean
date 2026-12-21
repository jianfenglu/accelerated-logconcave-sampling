import ColdStartV13.AppellDirectional
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The genuine two-group cumulant tensor is uniquely determined by its diagonals

Coordinate multiplicities are the cardinalities of finite fibers of
the ordered words. Thus a symmetric split tensor is uniquely determined
by the ordinary log-MGF derivatives in pairs of diagonal directions;
there is no freedom to choose a better-bound array for those diagonals.
-/

namespace ColdStartV13.CumulantTensorCanonical

open ColdStartV13.GaussianSobolev ColdStartV13.AppellCoefficients
open ColdStartV13.CumulantMajorant ColdStartV13.CumulantAnalytic
open ColdStartV13.JointPoincare ColdStartV13.AppellDirectional
open MeasureTheory ProbabilityTheory Finset InnerProductSpace
open scoped PowerSeries ContDiff

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev SplitTensor (ι : Type*) (m n : ℕ) := (Fin m → ι) → (Fin n → ι) → ℝ

def GroupSymmetric {m n : ℕ} (A : SplitTensor ι m n) : Prop :=
  ∀ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) i j,
    A (i ∘ σ) (j ∘ τ) = A i j

omit [Fintype ι] in
private theorem wordIndex_count {m : ℕ} (i : Fin m → ι) (q : ι) :
    wordIndex m i q = (Finset.univ.filter (fun k => i k = q)).card := by
  rw [wordIndex_eq_sum,Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  exact Finset.sum_boole _ _

omit [Fintype ι] in
private theorem exists_perm_of_wordIndex_eq {m : ℕ} (i j : Fin m → ι)
    (h : wordIndex m i = wordIndex m j) : ∃ σ : Equiv.Perm (Fin m), i ∘ σ = j := by
  classical
  have hf (q : ι) : Fintype.card { k : Fin m // j k = q } = Fintype.card { k : Fin m // i k = q } := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have h' := congrArg (fun a : E ι => a q) h
    rw [wordIndex_count,wordIndex_count] at h'
    exact h'.symm
  exact ⟨Equiv.ofFiberEquiv (fun q => Fintype.equivOfCardEq (hf q)),
    funext (Equiv.ofFiberEquiv_map (fun q => Fintype.equivOfCardEq (hf q)))⟩

omit [Fintype ι] in
private theorem groupSymmetric_word_eq {m n : ℕ} {A : SplitTensor ι m n}
    (hA : GroupSymmetric A) {i i' : Fin m → ι} {j j' : Fin n → ι}
    (hi : wordIndex m i = wordIndex m i') (hj : wordIndex n j = wordIndex n j') :
    A i j = A i' j' := by
  obtain ⟨σ, rfl⟩ := exists_perm_of_wordIndex_eq i i' hi
  obtain ⟨τ, rfl⟩ := exists_perm_of_wordIndex_eq j j' hj
  exact (hA σ τ i j).symm

omit [Fintype ι] [DecidableEq ι] in
private theorem sumElim_eq_iff {a b c d : E ι} :
    a.sumElim b = c.sumElim d ↔ a=c ∧ b=d := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun s => Finsupp.comapDomain Sum.inl s Sum.inl_injective.injOn) h,
      by simpa using congrArg (fun s => Finsupp.comapDomain Sum.inr s Sum.inr_injective.injOn) h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem tensorPoly_coeff_fibers {m n : ℕ} (A : SplitTensor ι m n) (α β : E ι) :
    (tensorPoly m n A).coeff (α.sumElim β) =
      ∑ i with wordIndex m i=α, ∑ j with wordIndex n j=β, A i j := by
  unfold tensorPoly
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,← Finsupp.sumElim_eq_add,sumElim_eq_iff]
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : wordIndex m i = α
  · simp [h,sum_filter]
  · simp [h]

private theorem tensorPoly_coeff_symmetric {m n : ℕ} {A : SplitTensor ι m n}
    (hA : GroupSymmetric A) (i₀ : Fin m → ι) (j₀ : Fin n → ι) :
    (tensorPoly m n A).coeff ((wordIndex m i₀).sumElim (wordIndex n j₀)) =
      ((univ.filter (fun i => wordIndex m i=wordIndex m i₀)).card : ℝ)*
      ((univ.filter (fun j => wordIndex n j=wordIndex n j₀)).card : ℝ)*A i₀ j₀ := by
  rw [tensorPoly_coeff_fibers]
  have he : (∑ i with wordIndex m i=wordIndex m i₀,
      ∑ j with wordIndex n j=wordIndex n j₀, A i j) =
      ∑ _i with wordIndex m _i=wordIndex m i₀,
        ∑ _j with wordIndex n _j=wordIndex n j₀, A i₀ j₀ := by
    refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => ?_))
    exact groupSymmetric_word_eq hA (mem_filter.mp hi).2 (mem_filter.mp hj).2
  rw [he,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul]
  ring

/-- A symmetric tensor is uniquely recovered from its bidegree
polynomial; each ordered array entry equals the corresponding monomial
coefficient divided by the positive product of its two fiber sizes. -/
theorem symmetric_tensorPoly_injective {m n : ℕ} {A B : SplitTensor ι m n}
    (hA : GroupSymmetric A) (hB : GroupSymmetric B) (h : tensorPoly m n A = tensorPoly m n B) :
    A = B := by
  funext i j
  have he := congrArg (fun f : P (Sum ι ι) => f.coeff ((wordIndex m i).sumElim (wordIndex n j))) h
  rw [tensorPoly_coeff_symmetric hA,tensorPoly_coeff_symmetric hB] at he
  apply mul_left_cancel₀ _ he
  have hi : 0 < (univ.filter (fun i' : Fin m → ι => wordIndex m i'=wordIndex m i)).card :=
    card_pos.mpr ⟨i, by simp⟩
  have hj : 0 < (univ.filter (fun j' : Fin n → ι => wordIndex n j'=wordIndex n j)).card :=
    card_pos.mpr ⟨j, by simp⟩
  positivity

/-- The separately diagonal scalar tests distinguish all symmetric
split tensors, even though individual tests are rank-one. -/
theorem symmetric_diagonal_unique {m n : ℕ} {A B : SplitTensor ι m n}
    (hA : GroupSymmetric A) (hB : GroupSymmetric B)
    (h : ∀ u v : V ι, evalDirections u v (tensorPoly m n A) =
      evalDirections u v (tensorPoly m n B)) : A = B := by
  apply symmetric_tensorPoly_injective hA hB
  apply MvPolynomial.funext
  intro x
  let u : V ι := WithLp.toLp 2 (x ∘ Sum.inl)
  let v : V ι := WithLp.toLp 2 (x ∘ Sum.inr)
  have hEq : Sum.elim (fun i => u i) (fun i => v i) = x := by
    funext i; cases i <;> rfl
  simpa only [evalDirections,hEq] using h u v

/-- There is a unique independently symmetric two-group tensor
encoding the ordinary mixed directional derivatives of the true
posterior log MGF, and its (not just diagonal) split operator norm
obeys the exact factorial estimate. -/
theorem jointLaw_canonical_split_cumulant
    (F : V ι → ℝ) {a : NNReal} (ha : 0 < a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ Set.univ F) (hL : LipschitzWith a (fderiv ℝ F))
    (hZ : Integrable (fun z => Real.exp (-F z)) volume)
    {r : ℝ} (hr : 0 < r) (y : V ι) (m n : ℕ) :
    let p := jointLaw (GibbsCurvature.gibbs F) r y F a
    ∃ A : SplitTensor (Sum ι ι) (m+1) (n+1),
      GroupSymmetric A ∧ splitBound A ((m+n+1).factorial : ℝ) ∧
      (∀ u v, evalDirections u v (tensorPoly (m+1) (n+1) A) =
        iteratedDeriv (n+1) (fun t => iteratedDeriv (m+1) (fun s => Real.log (mgfTwo p u v s t)) 0) 0) ∧
      ∀ (B : SplitTensor (Sum ι ι) (m+1) (n+1)), GroupSymmetric B →
        (∀ u v, evalDirections u v (tensorPoly (m+1) (n+1) B) =
          iteratedDeriv (n+1) (fun t => iteratedDeriv (m+1) (fun s => Real.log (mgfTwo p u v s t)) 0) 0) → A=B := by
  intro p
  let μ := GibbsCurvature.gibbs F
  let : IsProbabilityMeasure μ := GibbsCurvature.gibbs_probability hZ
  let H := bicoeff (PowerSeries.logOf (1+mixedPolynomialSeries p)) (m+1) (n+1)
  let c : ℝ := ((m+1).factorial : ℝ)*((n+1).factorial : ℝ)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  obtain ⟨A,hpoly,hbound,hsym⟩ := formal_cumulant_symmetric_split_bound F ha hF hcv hL hZ hr y m n
  change tensorPoly (m+1) (n+1) A = c • H at hpoly
  have he (u v : V (Sum ι ι)) : evalDirections u v (tensorPoly (m+1) (n+1) A) =
      iteratedDeriv (n+1) (fun t => iteratedDeriv (m+1) (fun s => Real.log (mgfTwo p u v s t)) 0) 0 := by
    have h := jointLaw_appell_log_actual μ F ha hF hL hr y u v
      (show 0<m+1 by omega) (show 0<n+1 by omega)
    change evalDirections u v H = _/c at h
    rw [hpoly,show evalDirections u v (c • H) = c*evalDirections u v H by
      simp [evalDirections,MvPolynomial.smul_eq_C_mul],h,mul_comm c,div_mul_cancel₀ _ hc]
  exact ⟨A,hsym,hbound,he,fun B hB hb => symmetric_diagonal_unique hsym hB (fun u v => (he u v).trans (hb u v).symm)⟩

section MultivariateMGF

open Filter

omit [DecidableEq ι] in
private def wordMomentWeight (L : List (V ι)) (z : V ι) : ℝ :=
  (L.map (fun v => inner ℝ z v)).prod

private def wordMomentNorm (L : List (V ι)) : ℝ := (L.map norm).prod

omit [DecidableEq ι] in
private theorem wordMomentNorm_nonneg (L : List (V ι)) : 0 ≤ wordMomentNorm L := by
  induction L with
  | nil => simp [wordMomentNorm]
  | cons v L ih => exact (mul_nonneg (norm_nonneg v) ih)

omit [DecidableEq ι] in
private theorem wordMomentWeight_bound (L : List (V ι)) (z : V ι) :
    |wordMomentWeight L z| ≤ wordMomentNorm L*‖z‖^L.length := by
  induction L with
  | nil => simp [wordMomentWeight,wordMomentNorm]
  | cons v L ih =>
    change |inner ℝ z v*wordMomentWeight L z| ≤ ‖v‖*wordMomentNorm L*‖z‖^(L.length+1)
    rw [abs_mul]
    calc
      _ ≤ (‖z‖*‖v‖)*(wordMomentNorm L*‖z‖^L.length) :=
        mul_le_mul (abs_real_inner_le_norm _ _) ih (abs_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ]; ring

omit [DecidableEq ι] in
private theorem wordMomentWeight_continuous (L : List (V ι)) : Continuous (wordMomentWeight L) := by
  induction L with
  | nil => exact continuous_const
  | cons v L ih => exact (continuous_id.inner continuous_const).mul ih

/-- Vector exponential moment with the given ordered linear insertions. -/
def vectorMoment (p : Measure (V ι)) (L : List (V ι)) (x : V ι) : ℝ :=
  ∫ z, wordMomentWeight L z * Real.exp (inner ℝ z x) ∂p

/-- True multivariate log moment-generating function. -/
def vectorLogMgf (p : Measure (V ι)) (x : V ι) : ℝ := Real.log (vectorMoment p [] x)

private def momentDifferential (L : List (V ι)) (x z : V ι) : V ι →L[ℝ] ℝ :=
  (wordMomentWeight L z * Real.exp (inner ℝ z x)) • innerSL ℝ z

omit [DecidableEq ι] in
private theorem weight_exp_bound (x z : V ι) (L : List (V ι)) (R : ℝ) (hx : ‖x‖ ≤ R) :
    |wordMomentWeight L z * Real.exp (inner ℝ z x)| ≤
      wordMomentNorm L*(‖z‖^L.length*Real.exp (R*‖z‖)) := by
  rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _),← mul_assoc]
  apply mul_le_mul (wordMomentWeight_bound L z) _ (Real.exp_nonneg _)
    (mul_nonneg (wordMomentNorm_nonneg _) (by positivity))
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ |inner ℝ z x| := le_abs_self _
    _ ≤ ‖z‖*‖x‖ := abs_real_inner_le_norm _ _
    _ ≤ R*‖z‖ := by rw [mul_comm R]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

omit [DecidableEq ι] in
private theorem integrable_weight_exp (p : Measure (V ι)) (hE : HasRadialEnvelopes p)
    (x : V ι) (L : List (V ι)) :
    Integrable (fun z => wordMomentWeight L z * Real.exp (inner ℝ z x)) p := by
  apply ((hE L.length ‖x‖ (norm_nonneg _)).const_mul (wordMomentNorm L)).mono'
  · exact ((wordMomentWeight_continuous L).mul (Real.continuous_exp.comp (continuous_id.inner continuous_const))).aestronglyMeasurable
  · exact Eventually.of_forall fun z => weight_exp_bound x z L ‖x‖ le_rfl

omit [DecidableEq ι] in
private theorem momentDifferential_continuous (L : List (V ι)) (x : V ι) :
    Continuous (momentDifferential L x) :=
  ((wordMomentWeight_continuous L).mul (Real.continuous_exp.comp (continuous_id.inner continuous_const))).smul
    (innerSL ℝ (E := V ι)).continuous

omit [DecidableEq ι] in
private theorem momentDifferential_bound (L : List (V ι)) (x z : V ι) (R : ℝ) (hx : ‖x‖ ≤ R) :
    ‖momentDifferential L x z‖ ≤ wordMomentNorm L*(‖z‖^(L.length+1)*Real.exp (R*‖z‖)) := by
  have hL : ‖innerSL ℝ z‖ ≤ ‖z‖ := by
    apply ContinuousLinearMap.opNorm_le_bound (innerSL ℝ z) (norm_nonneg _)
    intro v
    change |inner ℝ z v| ≤ ‖z‖*‖v‖
    exact abs_real_inner_le_norm _ _
  rw [momentDifferential,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ (wordMomentNorm L*(‖z‖^L.length*Real.exp (R*‖z‖)))*‖z‖ :=
      mul_le_mul (weight_exp_bound x z L R hx) hL (norm_nonneg _)
        (mul_nonneg (wordMomentNorm_nonneg _) (by positivity))
    _ = _ := by rw [pow_succ]; ring

omit [DecidableEq ι] in
private theorem integrable_momentDifferential (p : Measure (V ι)) (hE : HasRadialEnvelopes p)
    (x : V ι) (L : List (V ι)) : Integrable (momentDifferential L x) p := by
  apply ((hE (L.length+1) ‖x‖ (norm_nonneg _)).const_mul (wordMomentNorm L)).mono'
  · exact (momentDifferential_continuous L x).aestronglyMeasurable
  · exact Eventually.of_forall fun z => momentDifferential_bound L x z ‖x‖ le_rfl

omit [DecidableEq ι] in
private theorem momentIntegrand_hasFDerivAt (L : List (V ι)) (x z : V ι) :
    HasFDerivAt (fun y => wordMomentWeight L z*Real.exp (inner ℝ z y)) (momentDifferential L x z) x := by
  exact ((innerSL ℝ z).hasFDerivAt.exp.const_smul (wordMomentWeight L z)).congr_fderiv (by
    simp [momentDifferential,smul_smul])

omit [DecidableEq ι] in
/-- Actual differentiation under the Gaussian-controlled integral,
as a Fréchet derivative rather than separate scalar path derivatives. -/
theorem vectorMoment_hasFDerivAt (p : Measure (V ι)) (hE : HasRadialEnvelopes p)
    (L : List (V ι)) (x : V ι) :
    HasFDerivAt (vectorMoment p L) (∫ z, momentDifferential L x z ∂p) x := by
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x one_pos)
  · exact Eventually.of_forall fun t => (integrable_weight_exp p hE t L).aestronglyMeasurable
  · exact integrable_weight_exp p hE x L
  · exact (momentDifferential_continuous L x).aestronglyMeasurable
  · exact Eventually.of_forall fun z t ht => momentDifferential_bound L t z (‖x‖+1) (by
      have ht' : ‖t-x‖ < 1 := by simpa only [Metric.mem_ball,dist_eq_norm] using ht
      linarith only [norm_le_norm_sub_add t x,ht'])
  · exact (hE (L.length+1) (‖x‖+1) (by positivity)).const_mul (wordMomentNorm L)
  · exact Eventually.of_forall fun z t _ => momentIntegrand_hasFDerivAt L t z

omit [DecidableEq ι] in
theorem vectorMoment_fderiv_apply (p : Measure (V ι)) (hE : HasRadialEnvelopes p)
    (L : List (V ι)) (x v : V ι) :
    fderiv ℝ (vectorMoment p L) x v = vectorMoment p (v::L) x := by
  rw [(vectorMoment_hasFDerivAt p hE L x).fderiv,
    ContinuousLinearMap.integral_apply (integrable_momentDifferential p hE x L) v]
  unfold vectorMoment momentDifferential
  congr 1
  funext z
  change (wordMomentWeight L z * Real.exp (inner ℝ z x))*inner ℝ z v =
    (inner ℝ z v * wordMomentWeight L z)*Real.exp (inner ℝ z x)
  ring

omit [DecidableEq ι] in
/-- The Gaussian posterior's vector integration is jointly smooth in
all coordinates; all Fréchet differentiations are justified. -/
theorem vectorMoment_smooth (p : Measure (V ι)) (hE : HasRadialEnvelopes p) (L : List (V ι)) :
    ContDiff ℝ ∞ (vectorMoment p L) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing L with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr (fun x => (vectorMoment_hasFDerivAt p hE L x).continuousAt))
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x => (vectorMoment_hasFDerivAt p hE L x).differentiableAt, by simp,?_⟩
    intro v
    simp_rw [vectorMoment_fderiv_apply p hE]
    exact ih (v::L)

omit [DecidableEq ι] in
theorem vectorLogMgf_smooth (p : Measure (V ι)) [IsProbabilityMeasure p] (hE : HasRadialEnvelopes p) :
    ContDiff ℝ ∞ (vectorLogMgf p) := by
  apply (vectorMoment_smooth p hE []).log
  intro x
  apply ne_of_gt
  have he := integrable_weight_exp p hE x []
  simp only [wordMomentWeight,List.map_nil,List.prod_nil,one_mul] at he
  simpa only [vectorMoment,wordMomentWeight,List.map_nil,List.prod_nil,one_mul] using integral_exp_pos he

omit [DecidableEq ι] in
private theorem logMgfTwo_eq_vectorLog (p : Measure (V ι)) (u v : V ι) (s t : ℝ) :
    Real.log (mgfTwo p u v s t) = vectorLogMgf p (s • u+t • v) := by
  unfold vectorLogMgf vectorMoment mgfTwo
  simp only [wordMomentWeight,List.map_nil,List.prod_nil,one_mul,inner_add_right,inner_smul_right]
  simp_rw [real_inner_comm u,real_inner_comm v]

end MultivariateMGF

section MultivariateAnalytic

open Filter
open scoped ENNReal

omit [DecidableEq ι] in
private theorem differentiable_iterated_smooth {f : V ι → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    Differentiable ℝ (iteratedFDeriv ℝ n f) := by
  have hh : ContDiff ℝ 1 (iteratedFDeriv ℝ n f) := hf.iteratedFDeriv_right (by simp)
  exact hh.differentiable one_ne_zero

omit [DecidableEq ι] in
/-- Actual all-order vector derivatives of the posterior moment-generating
function insert a different linear functional in every slot. -/
theorem iteratedFDeriv_vectorMoment (p : Measure (V ι)) (hE : HasRadialEnvelopes p)
    (L : List (V ι)) (n : ℕ) (x : V ι) (u : Fin n → V ι) :
    iteratedFDeriv ℝ n (vectorMoment p L) x u = vectorMoment p (List.ofFn u ++ L) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [(differentiable_iterated_smooth (vectorMoment_smooth p hE L) n x).iteratedFDeriv_succ_apply_left']
    simp_rw [ih]
    rw [vectorMoment_fderiv_apply p hE,List.ofFn_succ,List.cons_append]
    rfl

private def vectorMomentSeries (p : Measure (V ι)) (x : V ι) : FormalMultilinearSeries ℝ (V ι) ℝ :=
  fun n => ((n.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ n (vectorMoment p []) x

omit [DecidableEq ι] in
private theorem vectorMomentSeries_apply (p : Measure (V ι)) (hE : HasRadialEnvelopes p)
    (x : V ι) (n : ℕ) (u : Fin n → V ι) :
    vectorMomentSeries p x n u =
      ∫ z, (∏ j, inner ℝ z (u j))/(n.factorial : ℝ) * Real.exp (inner ℝ z x) ∂p := by
  unfold vectorMomentSeries
  rw [smul_apply,iteratedFDeriv_vectorMoment p hE,List.append_nil,smul_eq_mul,
    vectorMoment,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by simp [wordMomentWeight,List.map_ofFn,List.prod_ofFn,div_eq_mul_inv]; ring

omit [DecidableEq ι] in
private theorem integrable_exp_norm (p : Measure (V ι)) (hE : HasRadialEnvelopes p) (x : V ι) :
    Integrable (fun z => Real.exp ((‖x‖+1)*‖z‖)) p := by
  simpa only [pow_zero,one_mul] using hE 0 (‖x‖+1) (by positivity)

omit [DecidableEq ι] in
private theorem vectorMomentSeries_norm_le (p : Measure (V ι))
    (hE : HasRadialEnvelopes p) (x : V ι) (n : ℕ) :
    ‖vectorMomentSeries p x n‖ ≤ ∫ z, Real.exp ((‖x‖+1)*‖z‖) ∂p := by
  let C := ∫ z, Real.exp ((‖x‖+1)*‖z‖) ∂p
  have hC : 0 ≤ C := integral_nonneg (fun z => Real.exp_nonneg _)
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro u
  rw [vectorMomentSeries_apply p hE]
  have hN : (0:ℝ) < (n.factorial : ℝ) := by positivity
  have hprod : 0 ≤ ∏ j : Fin n, ‖u j‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hw (z : V ι) :
      ‖(∏ j, inner ℝ z (u j))/(n.factorial : ℝ)*Real.exp (inner ℝ z x)‖ ≤
        (∏ j : Fin n, ‖u j‖)*Real.exp ((‖x‖+1)*‖z‖) := by
    rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos hN,abs_of_nonneg (Real.exp_nonneg _)]
    have he : |∏ j, inner ℝ z (u j)| ≤ ‖z‖^n*(∏ j, ‖u j‖) := by
      rw [Finset.abs_prod,show ‖z‖ ^ n = ∏ _ : Fin n, ‖z‖ by simp,← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_real_inner_le_norm _ _)
    calc
      _ ≤ ‖z‖^n*(∏ j, ‖u j‖)/(n.factorial : ℝ)*Real.exp (inner ℝ z x) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he hN.le) (Real.exp_nonneg _)
      _ = (∏ j, ‖u j‖)*(‖z‖^n/(n.factorial : ℝ)*Real.exp (inner ℝ z x)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hprod
        rw [add_mul,one_mul,Real.exp_add,mul_comm (Real.exp (‖x‖*‖z‖))]
        exact mul_le_mul (Real.pow_div_factorial_le_exp _ (norm_nonneg _) n)
          (Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [mul_comm]; exact abs_real_inner_le_norm _ _)))
          (Real.exp_nonneg _) (Real.exp_nonneg _)
  refine (norm_integral_le_of_norm_le ((integrable_exp_norm p hE x).const_mul _) (Eventually.of_forall hw)).trans_eq ?_
  rw [integral_const_mul,mul_comm]

private theorem real_exp_hasSum (x : ℝ) : HasSum (fun n : ℕ => x^n/(n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

omit [DecidableEq ι] in
private theorem vectorMoment_analytic (p : Measure (V ι)) (hE : HasRadialEnvelopes p) (x : V ι) :
    AnalyticAt ℝ (vectorMoment p []) x := by
  refine (show HasFPowerSeriesOnBall (vectorMoment p []) (vectorMomentSeries p x) x 1 from ⟨?_, one_pos, ?_⟩).analyticAt
  · have h := (vectorMomentSeries p x).le_radius_of_bound (r := 1)
      (∫ z, Real.exp ((‖x‖+1)*‖z‖) ∂p) (fun n => by simpa using vectorMomentSeries_norm_le p hE x n)
    exact_mod_cast h
  · intro v hv
    have hh : (‖v‖₊ : ℝ≥0∞) < (1:ℝ≥0∞) := by
      simpa only [Metric.mem_eball,edist_zero_right,enorm_eq_nnnorm] using hv
    have hv' : ‖v‖ ≤ 1 := (by exact_mod_cast hh : ‖v‖<1).le
    simp_rw [vectorMomentSeries_apply p hE,Finset.prod_const,card_univ,Fintype.card_fin]
    unfold vectorMoment
    simp only [wordMomentWeight,List.map_nil,List.prod_nil,one_mul,inner_add_right]
    let bound := fun (n : ℕ) (z : V ι) => ‖z‖^n/(n.factorial : ℝ) * Real.exp (‖x‖*‖z‖)
    have hb (z : V ι) : HasSum (fun n => bound n z) (Real.exp ((‖x‖+1)*‖z‖)) := by
      rw [add_mul,one_mul,Real.exp_add,mul_comm (Real.exp (‖x‖*‖z‖))]
      exact (real_exp_hasSum ‖z‖).mul_right _
    apply hasSum_integral_of_dominated_convergence bound
    · intro n
      have hm : Continuous (fun z : V ι => (inner ℝ z v)^n/(n.factorial : ℝ)*Real.exp (inner ℝ z x)) := by fun_prop
      exact hm.aestronglyMeasurable
    · intro n
      apply Eventually.of_forall
      intro z
      have hu : |inner ℝ z v| ≤ ‖z‖ := (abs_real_inner_le_norm _ _).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hv' (norm_nonneg z))
      have hx : inner ℝ z x ≤ ‖x‖*‖z‖ := (le_abs_self _).trans
        (by rw [mul_comm]; exact abs_real_inner_le_norm _ _)
      rw [Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_of_nonneg (by positivity : (0:ℝ) ≤ n.factorial),
        abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hu _) (by positivity))
        (Real.exp_le_exp.mpr hx) (Real.exp_nonneg _) (by positivity)
    · exact Eventually.of_forall fun z => (hb z).summable
    · simp_rw [(hb _).tsum_eq]
      exact integrable_exp_norm p hE x
    · exact Eventually.of_forall fun z => by
        rw [Real.exp_add,mul_comm]
        exact (real_exp_hasSum (inner ℝ z v)).mul_right _

omit [DecidableEq ι] in
/-- The ordinary **multivariate** log MGF is analytic on the whole
finite-dimensional space under the actual Gaussian exponential
certificates. This makes its Fréchet tensor symmetric in all slots. -/
theorem vectorLogMgf_analytic (p : Measure (V ι)) [IsProbabilityMeasure p]
    (hE : HasRadialEnvelopes p) (x : V ι) : AnalyticAt ℝ (vectorLogMgf p) x := by
  apply AnalyticAt.comp _ (vectorMoment_analytic p hE x)
  apply analyticAt_log
  have he := integrable_weight_exp p hE x []
  simp only [wordMomentWeight,List.map_nil,List.prod_nil,one_mul] at he
  simpa only [vectorMoment,wordMomentWeight,List.map_nil,List.prod_nil,one_mul] using integral_exp_pos he

end MultivariateAnalytic

section FrechetGrouping

omit [DecidableEq ι] in
private theorem affine_line_deriv {f : V ι → ℝ} (x v : V ι) (t : ℝ)
    (hf : DifferentiableAt ℝ f (x+t • v)) :
    deriv (fun s : ℝ => f (x+s • v)) t = fderiv ℝ f (x+t • v) v := by
  have hlin : HasDerivAt (fun s : ℝ => x+s • v) v t := by
    simpa only [one_smul,id_eq] using (((hasDerivAt_id t).smul_const v).const_add x)
  exact (hf.hasFDerivAt.comp_hasDerivAt t hlin).deriv

omit [DecidableEq ι] in
private theorem smooth_eval_iterated {f : V ι → ℝ} (hf : ContDiff ℝ ∞ f)
    (m : ℕ) (u : Fin m → V ι) : ContDiff ℝ ∞ (fun x => iteratedFDeriv ℝ m f x u) := by
  exact (ContinuousMultilinearMap.apply ℝ (fun _ => V ι) ℝ u).contDiff.comp
    (hf.iteratedFDeriv_right (m := ∞) (by simp))

omit [DecidableEq ι] in
private theorem iteratedDeriv_affine_append {f : V ι → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfA : ∀ x, AnalyticAt ℝ f x) (x v : V ι) (m n : ℕ) (u : Fin m → V ι) (t : ℝ) :
    iteratedDeriv n (fun s : ℝ => iteratedFDeriv ℝ m f (x+s • v) u) t =
      iteratedFDeriv ℝ (m+n) f (x+t • v) (Fin.append u (fun _ : Fin n => v)) := by
  induction n generalizing t with
  | zero =>
    simp only [iteratedDeriv_zero,Nat.add_zero]
    congr 1
    funext j
    exact (Fin.append_left u (fun _ : Fin 0 => v) j).symm
  | succ n ih =>
    rw [iteratedDeriv_succ,funext ih,affine_line_deriv x v t
      (((smooth_eval_iterated hf (m+n) (Fin.append u (fun _ : Fin n => v))).differentiable (by simp)) _)]
    let w := Fin.append u (fun _ : Fin n => v)
    have hh := (differentiable_iterated_smooth hf (m+n) (x+t • v)).iteratedFDeriv_succ_apply_left'
      (m := Fin.cons v w)
    simp only [Fin.cons_zero,Fin.tail_cons] at hh
    rw [← hh]
    change iteratedFDeriv ℝ (m+n+1) f (x+t • v) (Fin.cons v w) =
      iteratedFDeriv ℝ (m+n+1) f (x+t • v) (Fin.append (m := m) (n := n+1) u (fun _ : Fin (n+1) => v))
    have hconst : (fun _ : Fin (n+1) => v) = Fin.snoc (fun _ : Fin n => v) v := by
      funext j; by_cases hj : (j : ℕ) < n <;> simp [Fin.snoc,hj]
    rw [hconst,Fin.append_snoc,Fin.snoc_eq_cons_rotate]
    have hSym : ContDiffAt ℝ ω f (x+t • v) := (hfA (x+t • v)).contDiffAt
    exact (hSym.iteratedFDeriv_comp_perm (Fin.cons v w) (finRotate (m+n+1))).symm

omit [DecidableEq ι] in
private theorem iteratedDeriv_affine (f : V ι → ℝ) (hf : ContDiff ℝ ∞ f)
    (hfA : ∀ x, AnalyticAt ℝ f x) (x v : V ι) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s : ℝ => f (x+s • v)) t =
      iteratedFDeriv ℝ n f (x+t • v) (fun _ : Fin n => v) := by
  have h := iteratedDeriv_affine_append hf hfA x v 0 n (fun _ => v) t
  simp only [iteratedFDeriv_zero_apply] at h
  have he : (Fin.append (fun _ : Fin 0 => v) (fun _ : Fin n => v)) = (fun _ => v) := by
    funext j
    exact Fin.addCases (fun i : Fin 0 => Fin.elim0 i)
      (fun k : Fin n => Fin.append_right _ _ k) j
  rw [he] at h
  have heq (k : ℕ) (hk : k=n) : iteratedFDeriv ℝ k f (x+t • v) (fun _ => v) =
      iteratedFDeriv ℝ n f (x+t • v) (fun _ => v) := by subst k; rfl
  exact h.trans (heq _ (Nat.zero_add n))

omit [DecidableEq ι] in
/-- Exact identification of the ordinary mixed two-variable derivatives
with the true full Fréchet derivative, with the two coordinate groups
in the stated order. Analyticity is only used for slot reordering. -/
theorem iteratedDeriv_twoDirections_frechet {f : V ι → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfA : ∀ x, AnalyticAt ℝ f x) (u v : V ι) (m n : ℕ) :
    iteratedDeriv n (fun t : ℝ => iteratedDeriv m (fun s : ℝ => f (s • u+t • v)) 0) 0 =
      iteratedFDeriv ℝ (m+n) f 0 (Fin.append (fun _ : Fin m => u) (fun _ : Fin n => v)) := by
  have hl (t : ℝ) : iteratedDeriv m (fun s : ℝ => f (s • u+t • v)) 0 =
      iteratedFDeriv ℝ m f (t • v) (fun _ : Fin m => u) := by
    simpa only [add_comm (t • v),zero_smul,zero_add] using iteratedDeriv_affine f hf hfA (t • v) u m 0
  simp_rw [hl]
  simpa only [zero_add,zero_smul] using iteratedDeriv_affine_append hf hfA 0 v m n (fun _ => u) 0

/-- The true coordinate matrix of an ordinary full Fréchet derivative,
with row and column slots prescribed by their separate groups. -/
def frechetSplit (f : V ι → ℝ) (m n : ℕ) : SplitTensor ι m n :=
  fun i j => iteratedFDeriv ℝ (m+n) f 0 (Fin.append (fun l => basisDir (i l)) (fun k => basisDir (j k)))

private theorem frechetSplit_symm (f : V ι → ℝ) (hf : AnalyticAt ℝ f 0) (m n : ℕ) :
    GroupSymmetric (frechetSplit f m n) := by
  intro σ τ i j
  let e : Equiv.Perm (Fin (m+n)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv)
  have he : Fin.append (fun l => basisDir ((i ∘ σ) l)) (fun k => basisDir ((j ∘ τ) k)) =
      (Fin.append (fun l => basisDir (i l)) (fun k => basisDir (j k))) ∘ e := by
    funext l
    refine Fin.addCases (fun h => ?_) (fun h => ?_) l
    · simp [e]
    · simp [e]
  unfold frechetSplit
  rw [he]
  exact (hf.contDiffAt.iteratedFDeriv_comp_perm _ _)

private theorem basisDir_sum (u : V ι) : (∑ j, (u j) • basisDir j) = u := by
  apply PiLp.ext
  intro j
  change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) j) (∑ i, u i • basisDir i) = u j
  rw [map_sum,sum_eq_single j]
  · simp [basisDir,EuclideanSpace.single]
  · intro i _ hi
    simp [basisDir,EuclideanSpace.single,Ne.symm hi]
  · simp


omit [Fintype ι] [DecidableEq ι] in
private theorem wordPower_prod (x : ι → ℝ) (n : ℕ) (u : Fin n → ι) :
    (wordIndex n u).prod (fun i j => (x i)^j) = ∏ i, x (u i) := by
  classical
  induction n with
  | zero => simp [wordIndex]
  | succ n ih =>
    have h₁ := Finsupp.prod_single_index (a := u 0) (b := (1:ℕ))
      (h := fun i k => (x i)^k) (pow_zero _)
    rw [wordIndex, Finsupp.prod_add_index (fun _ _ => pow_zero _) (fun _ _ _ _ => pow_add ..),
      h₁,pow_one,ih,Fin.prod_univ_succ]
    rfl

private theorem frechetSplit_diag (f : V ι → ℝ) (m n : ℕ) (u v : V ι) :
    evalDirections u v (tensorPoly m n (frechetSplit f m n)) =
      iteratedFDeriv ℝ (m+n) f 0 (Fin.append (fun _ : Fin m => u) (fun _ : Fin n => v)) := by
  classical
  let w := Fin.append (fun _ : Fin m => u) (fun _ : Fin n => v)
  let D := iteratedFDeriv ℝ (m+n) f 0
  have hsum : (fun i => ∑ j, (w i j) • basisDir j) = w := funext fun i => basisDir_sum (w i)
  have hD := D.map_sum (fun i j => (w i j) • basisDir j)
  rw [hsum] at hD
  change _ = D w
  rw [hD]
  unfold tensorPoly evalDirections
  simp only [map_sum,MvPolynomial.eval_monomial,← Finsupp.sumElim_eq_add,Finsupp.prod_sumElim]
  let e : ((Fin m → ι) × (Fin n → ι)) ≃ (Fin (m+n) → ι) :=
    { toFun := fun ij => Fin.append ij.1 ij.2
      invFun := fun w' => (fun i => w' (Fin.castAdd n i),fun j => w' (Fin.natAdd m j))
      left_inv := by intro ij; simp
      right_inv := by intro p; funext i; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) i }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [ContinuousMultilinearMap.map_smul_univ,Fin.prod_univ_add]
  change frechetSplit f m n i j * ((wordIndex m i).prod (fun k p => (u k)^p)*
    (wordIndex n j).prod (fun k p => (v k)^p)) =
    ((∏ k : Fin m, w (Fin.castAdd n k) (e (i,j) (Fin.castAdd n k)))*
      (∏ k : Fin n, w (Fin.natAdd m k) (e (i,j) (Fin.natAdd m k)))) •
      D (fun l => basisDir (e (i,j) l))
  rw [wordPower_prod,wordPower_prod]
  have hEq : (fun l => basisDir (e (i,j) l)) = Fin.append (fun l => basisDir (i l)) (fun k => basisDir (j k)) := by
    funext l
    refine Fin.addCases (fun k => ?_) (fun k => ?_) l <;> simp [e]
  rw [hEq]
  simp only [w,e,Equiv.coe_fn_mk,Fin.append_left,Fin.append_right,smul_eq_mul,frechetSplit,D]
  ring

/-- The factorial split estimate for the **actual full Fréchet**
cumulant tensor of the Gaussian-tilted normalized joint posterior.
The true analytic derivative is identified with the symmetric formal
Appell coefficient tensor by uniqueness of rank-one diagonals. -/
theorem jointLaw_frechet_split_cumulant_bound (F : V ι → ℝ) {a : NNReal} (ha : 0 < a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ Set.univ F) (hL : LipschitzWith a (fderiv ℝ F))
    (hZ : Integrable (fun z => Real.exp (-F z)) volume)
    {r : ℝ} (hr : 0 < r) (y : V ι) (m n : ℕ) :
    let p := jointLaw (GibbsCurvature.gibbs F) r y F a
    splitBound (frechetSplit (vectorLogMgf p) (m+1) (n+1)) ((m+n+1).factorial : ℝ) := by
  intro p
  let μ := GibbsCurvature.gibbs F
  let : IsProbabilityMeasure μ := GibbsCurvature.gibbs_probability hZ
  let : IsProbabilityMeasure p := jointLaw_isProbability μ r y F a hF hL
  have hE : HasRadialEnvelopes p := fun m _ hR => jointLaw_integrable_norm_exp μ F ha hL hr y m hR
  obtain ⟨A,_,hA,_,hu⟩ := jointLaw_canonical_split_cumulant F ha hF hcv hL hZ hr y m n
  have he (u v : V (Sum ι ι)) : evalDirections u v
      (tensorPoly (m+1) (n+1) (frechetSplit (vectorLogMgf p) (m+1) (n+1))) =
      iteratedDeriv (n+1) (fun t => iteratedDeriv (m+1) (fun s => Real.log (mgfTwo p u v s t)) 0) 0 := by
    rw [frechetSplit_diag,← iteratedDeriv_twoDirections_frechet
      (vectorLogMgf_smooth p hE) (vectorLogMgf_analytic p hE)]
    simp_rw [logMgfTwo_eq_vectorLog]
  rw [← hu _ (frechetSplit_symm _ (vectorLogMgf_analytic p hE 0) _ _) he]
  exact hA

end FrechetGrouping

end

end ColdStartV13.CumulantTensorCanonical
