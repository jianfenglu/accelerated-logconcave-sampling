import ColdStartV13.V0808MixedLowerPhaseSpatialGrowth

/-! Fixed finite-basis reconstruction of joint phase log jets. The
same growth constants work for every original precision. -/
namespace ColdStartV13.V0808MixedLowerPhaseOperatorGrowth
open MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace
open ColdStartV13.HeatTail (ballMass)
open ColdStartV13.RelativeDeBruijn (directional)
open ColdStartV13.V0808MixedLowerPhaseSpatialGrowth (L smooth second_uniform third_uniform)
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def UniformNorm {ι A B : Type*} [Norm A] [Norm B] (f : ι→A→B) : Prop :=
  ∃ C : ℝ,0≤C ∧ ∃ n : ℕ,∀ i x,‖f i x‖≤C*(1+‖x‖)^n

/-- No coordinate need be chosen using p, x, or the operator. -/
theorem of_basis {ι I B : Type*} [Fintype I] [SeminormedAddCommGroup B]
    (e : OrthonormalBasis I ℝ E) (A : ι→B→E→L[ℝ]F)
    (hA : ∀ j,UniformNorm (fun i x=>A i x (e j))) : UniformNorm A := by
  classical
  choose C hC n h using hA
  let C₀ := ∑ j,C j
  let N := ∑ j,n j
  have hC₀ : 0≤C₀ := Finset.sum_nonneg (fun j _=>hC j)
  refine ⟨C₀,hC₀,N,fun i x=>?_⟩
  have hN (j : I) : n j≤N :=
    Finset.single_le_sum (f:=n) (fun k _=>Nat.zero_le (n k)) (Finset.mem_univ j)
  have hP : (1:ℝ)≤1+‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
  have hh (j : I) : ‖A i x (e j)‖≤C j*(1+‖x‖)^N :=
    (h j i x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hP (hN j)) (hC j))
  apply (A i x).opNorm_le_bound (by positivity)
  intro v
  have hv : (∑ j,inner ℝ (e j) v • e j)=v := e.sum_repr' v
  have hsum : A i x v = ∑ j,inner ℝ (e j) v • A i x (e j) := by
    have he := congrArg (A i x) hv
    rw [map_sum] at he
    simpa only [map_smul] using he.symm
  rw [hsum]
  calc
    _≤∑ j,‖inner ℝ (e j) v • A i x (e j)‖ := norm_sum_le _ _
    _≤∑ j,‖v‖*(C j*(1+‖x‖)^N) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul,Real.norm_eq_abs]
      have hJ := abs_real_inner_le_norm (e j) v
      rw [e.norm_eq_one,one_mul] at hJ
      exact mul_le_mul hJ (hh j) (norm_nonneg _) (norm_nonneg _)
    _=‖v‖*(∑ j,C j*(1+‖x‖)^N) := (Finset.mul_sum _ _ _).symm
    _=_ := by rw [←Finset.sum_mul]; dsimp [C₀]; ring

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem deriv_eval (f : E → E→L[ℝ]G)
    (hf : Differentiable ℝ f) (x u v : E) :
    fderiv ℝ (fun y=>f y v) x u = fderiv ℝ f x u v := by
  let A : (E→L[ℝ]G)→L[ℝ]G := ContinuousLinearMap.apply ℝ G v
  have hD : fderiv ℝ (fun y=>A (f y)) x = A.comp (fderiv ℝ f x) :=
    (A.hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>A (f y)) x u = A (fderiv ℝ f x u)
  exact congrArg (fun D : E→L[ℝ]G=>D u) hD

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem second_coord (f : E→ℝ) (hf : ContDiff ℝ 2 f) (x u v : E) :
    fderiv ℝ (fderiv ℝ f) x u v = directional (directional f v) u x :=
  (deriv_eval (fderiv ℝ f) (hf.fderiv_right (m:=1) (by norm_num)).differentiable_one x u v).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem third_coord (f : E→ℝ) (hf : ContDiff ℝ 3 f) (x u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w =
      directional (directional (directional f w) v) u x := by
  let A := (ContinuousLinearMap.apply ℝ ℝ w).comp
    (ContinuousLinearMap.apply ℝ (E→L[ℝ]ℝ) v)
  have h2 := (hf.fderiv_right (m:=2) (by norm_num)).fderiv_right (m:=1) (by norm_num)
  have hEq : directional (directional f w) v =
      fun y=>A (fderiv ℝ (fderiv ℝ f) y) :=
    funext (fun y=>(second_coord f (hf.of_le (by norm_num)) y v w).symm)
  unfold directional
  -- Preserve the full functional expression before differentiating.
  change _ = fderiv ℝ (directional (directional f w) v) x u
  rw [hEq,show fderiv ℝ (fun y=>A (fderiv ℝ (fderiv ℝ f) y)) x =
    A.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x) from
      (A.hasFDerivAt.comp x (h2.differentiable_one x).hasFDerivAt).fderiv]
  rfl

theorem second {ι I : Type*} [Fintype I] (e : OrthonormalBasis I ℝ E)
    (μ : ι→Measure E) (hProb : ∀ i,IsProbabilityMeasure (μ i))
    {R m : ℝ} (hR : 0≤R) (hm : 0<m) (hBall : ∀ i,m≤ballMass (μ i) R) :
    UniformNorm (fun i=>fderiv ℝ (fderiv ℝ (L (μ i)))) := by
  apply of_basis e
  intro j
  apply of_basis e
  intro k
  obtain ⟨C,hC,n,h⟩ := second_uniform μ hProb hR hm hBall (e k) (e j)
  refine ⟨C,hC,n,fun i x=>?_⟩
  let : IsProbabilityMeasure (μ i) := hProb i
  change ‖fderiv ℝ (fderiv ℝ (L (μ i))) x (e j) (e k)‖ ≤ C*(1+‖x‖)^n
  rw [second_coord _ ((smooth (μ i)).of_le (by norm_num)),Real.norm_eq_abs]
  exact h i x

set_option synthInstance.maxSize 1024 in
set_option maxSynthPendingDepth 16 in
theorem third {ι I : Type*} [Fintype I] (e : OrthonormalBasis I ℝ E)
    (μ : ι→Measure E) (hProb : ∀ i,IsProbabilityMeasure (μ i))
    {R m : ℝ} (hR : 0≤R) (hm : 0<m) (hBall : ∀ i,m≤ballMass (μ i) R) :
    UniformNorm (B:=E→L[ℝ](E→L[ℝ](E→L[ℝ]ℝ)))
      (fun i (x : E)=>fderiv ℝ (fderiv ℝ (fderiv ℝ (L (μ i)))) x) := by
  apply of_basis e
  intro j
  apply of_basis e
  intro k
  apply of_basis e
  intro l
  obtain ⟨C,hC,n,h⟩ := third_uniform μ hProb hR hm hBall (e l) (e k) (e j)
  refine ⟨C,hC,n,fun i x=>?_⟩
  let : IsProbabilityMeasure (μ i) := hProb i
  change ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (L (μ i)))) x (e j) (e k) (e l)‖ ≤ C*(1+‖x‖)^n
  rw [third_coord _ (smooth (μ i)),Real.norm_eq_abs]
  exact h i x

end
end ColdStartV13.V0808MixedLowerPhaseOperatorGrowth
#assert_standard_axioms ColdStartV13.V0808MixedLowerPhaseOperatorGrowth.second
#assert_standard_axioms ColdStartV13.V0808MixedLowerPhaseOperatorGrowth.third
#print axioms ColdStartV13.V0808MixedLowerPhaseOperatorGrowth.third
