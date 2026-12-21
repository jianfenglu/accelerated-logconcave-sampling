import ColdStartV13.V0808DirectT4ClockScoreChain
import ColdStartV13.V0808BorelSpatialJets
import ColdStartV13.VisitPositionMixedScore

/-! Full operator bounds and Borel spatial jets for the lower clock
score. The parameter may include both erased side and precision; the
differentiation and chain estimates are exclusively spatial. -/
namespace ColdStartV13.V0808DirectT4ClockLowerScoreCore
open MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ContDiff
noncomputable section

variable {Z P F Q : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def pull {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (S : X→L[ℝ]P) : (P→L[ℝ]ℝ)→L[ℝ]X :=
  (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp ((compL ℝ X P ℝ).flip S)

theorem pull_norm {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (S : X→L[ℝ]P) : ‖pull S‖≤‖S‖ := by
  apply (pull S).opNorm_le_bound (norm_nonneg S)
  intro A
  change ‖(toDual ℝ X).symm (A.comp S)‖≤‖S‖*‖A‖
  rw [LinearIsometryEquiv.norm_map]
  simpa only [mul_comm ‖S‖ ‖A‖] using A.opNorm_comp_le S

private theorem post_first (C : F→L[ℝ]Q) (g : Z→F) (hg : Differentiable ℝ g) :
    fderiv ℝ (C ∘ g) = fun z=>C.comp (fderiv ℝ g z) :=
  funext (fun z=>(C.hasFDerivAt.comp z (hg z).hasFDerivAt).fderiv)

private theorem post_second (C : F→L[ℝ]Q) (g : Z→F) (hg : ContDiff ℝ 2 g) (z : Z) :
    fderiv ℝ (fderiv ℝ (C ∘ g)) z =
      (compL ℝ Z F Q C).comp (fderiv ℝ (fderiv ℝ g) z) := by
  rw [post_first C g (hg.differentiable (by norm_num))]
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m:=1) (by norm_num)).differentiable_one z
  exact ((compL ℝ Z F Q C).hasFDerivAt.comp z hd.hasFDerivAt).fderiv

private theorem post_norms (C : F→L[ℝ]Q) (g : Z→F) (hg : ContDiff ℝ 2 g) (z : Z) :
    ‖fderiv ℝ (C ∘ g) z‖≤‖C‖*‖fderiv ℝ g z‖ ∧
      ‖fderiv ℝ (fderiv ℝ (C ∘ g)) z‖≤‖C‖*‖fderiv ℝ (fderiv ℝ g) z‖ := by
  constructor
  · rw [post_first C g (hg.differentiable (by norm_num))]
    exact C.opNorm_comp_le (fderiv ℝ g z)
  · rw [post_second C g hg z]
    have hC : ‖compL ℝ Z F Q C‖≤‖C‖ :=
      (compL ℝ Z F Q C).opNorm_le_bound (norm_nonneg C) (fun A=>C.opNorm_comp_le A)
    exact ((compL ℝ Z F Q C).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_right hC (norm_nonneg (fderiv ℝ (fderiv ℝ g) z)))

/-- A common exponent is chosen before this deterministic operation.
For the physical score take F=D log k, R=the old padded read, and
C=pull of the literal spare direction. -/
theorem transport (f : P→F) (R : Z→P) (C : F→L[ℝ]Q)
    (hf : ContDiff ℝ 2 f) (hR : ContDiff ℝ 2 R) (n : ℕ) {M K : ℝ}
    (hM : 0≤M) (hK : 0≤K)
    (hfG : ∀ y, ‖f y‖≤M*(1+‖y‖)^n ∧
      ‖fderiv ℝ f y‖≤M*(1+‖y‖)^n ∧ ‖fderiv ℝ (fderiv ℝ f) y‖≤M*(1+‖y‖)^n)
    (hRG : ∀ z, ‖R z‖≤K*(1+‖z‖) ∧ ‖fderiv ℝ R z‖≤K ∧
      ‖fderiv ℝ (fderiv ℝ R) z‖≤K) (hC : ‖C‖≤K) :
    let w := C ∘ f ∘ R
    let B := M*(1+K)^n*(K+K^2+K^3)
    ContDiff ℝ 2 w ∧ ∀ z, ‖w z‖≤B*(1+‖z‖)^n ∧
      ‖fderiv ℝ w z‖≤B*(1+‖z‖)^n ∧ ‖fderiv ℝ (fderiv ℝ w) z‖≤B*(1+‖z‖)^n := by
  intro w B
  have hT : ContDiff ℝ 2 (f ∘ R) := hf.comp hR
  refine ⟨C.contDiff.comp hT,fun z=>?_⟩
  obtain ⟨hR₀,hR₁,hR₂⟩ := hRG z
  let L := M*(1+K)^n*(1+‖z‖)^n
  have hL : 0≤L := by dsimp only [L]; positivity
  have hR' : 1+‖R z‖≤(1+K)*(1+‖z‖) := by
    nlinarith only [hR₀,norm_nonneg z]
  have hP : M*(1+‖R z‖)^n≤L := by
    dsimp only [L]
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR' n) hM
  obtain ⟨hF₀,hF₁,hF₂⟩ := hfG (R z)
  have hMix := V0808DirectT4ClockScoreChain.composition_norms f R hf hR z
  have hD₁ : ‖fderiv ℝ (f ∘ R) z‖≤L*K :=
    hMix.1.trans (mul_le_mul (hF₁.trans hP) hR₁ (norm_nonneg (fderiv ℝ R z)) hL)
  have hD₂ : ‖fderiv ℝ (fderiv ℝ (f ∘ R)) z‖≤L*K+K*(L*K) :=
    hMix.2.trans (add_le_add
      (mul_le_mul (hF₁.trans hP) hR₂ (norm_nonneg (fderiv ℝ (fderiv ℝ R) z)) hL)
      (mul_le_mul hR₁ (mul_le_mul (hF₂.trans hP) hR₁ (norm_nonneg (fderiv ℝ R z)) hL)
        (mul_nonneg (norm_nonneg (fderiv ℝ (fderiv ℝ f) (R z)))
          (norm_nonneg (fderiv ℝ R z))) hK))
  have hPost := post_norms C (f ∘ R) hT z
  have hE : B*(1+‖z‖)^n=(K+K^2+K^3)*L := by dsimp only [B,L]; ring
  rw [hE]
  have hK₂ : 0≤K^2 := sq_nonneg K
  have hK₃ : 0≤K^3 := pow_nonneg hK 3
  refine ⟨?_,?_,?_⟩
  · change ‖C (f (R z))‖≤_
    exact ((C.le_opNorm _).trans (mul_le_mul hC (hF₀.trans hP) (norm_nonneg (f (R z))) hK)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hK₂,hK₃]) hL)
  · change ‖fderiv ℝ (C ∘ (f ∘ R)) z‖≤_
    refine (hPost.1.trans (mul_le_mul hC hD₁ (norm_nonneg (fderiv ℝ (f ∘ R) z)) hK)).trans ?_
    rw [show K*(L*K)=K^2*L by ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [hK,hK₃]) hL
  · change ‖fderiv ℝ (fderiv ℝ (C ∘ (f ∘ R))) z‖≤_
    refine (hPost.2.trans (mul_le_mul hC hD₂
      (norm_nonneg (fderiv ℝ (fderiv ℝ (f ∘ R)) z)) hK)).trans ?_
    rw [show K*(L*K+K*(L*K))=(K^2+K^3)*L by ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [hK]) hL

/-- Only Borel dependence on a combined erased/precision parameter. -/
theorem borel_jets {A I : Type*} [MeasurableSpace A] [Fintype I]
    (w : A→(GaussianSobolev.V I × GaussianSobolev.V I)→GaussianSobolev.V I)
    (hm : Measurable (Function.uncurry w)) (h : ∀ a, ContDiff ℝ 2 (w a)) :
    let f₁ := fun a=>fderiv ℝ (w a)
    let f₂ := fun a=>fderiv ℝ (f₁ a)
    Measurable (Function.uncurry f₁) ∧ Measurable (Function.uncurry f₂) := by
  intro f₁ f₂
  have h₁ : Measurable (Function.uncurry f₁) :=
    V0808BorelSpatialJets.fderiv_joint w hm (fun a=>(h a).differentiable (by norm_num))
  refine ⟨h₁,?_⟩
  exact V0808BorelSpatialJets.fderiv_joint f₁ h₁
    (fun a => ((h a).fderiv_right (m:=1) (by norm_num)).differentiable_one)

end
end ColdStartV13.V0808DirectT4ClockLowerScoreCore
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockLowerScoreCore.pull_norm
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockLowerScoreCore.transport
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockLowerScoreCore.borel_jets
