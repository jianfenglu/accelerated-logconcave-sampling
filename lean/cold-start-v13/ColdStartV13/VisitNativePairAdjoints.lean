import ColdStartV13.VisitNativeDensityIBP
import ColdStartV13.VisitActualArrayEnvelope
namespace ColdStartV13.VisitNativePairAdjoints
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitNativeDensityIBP
open ColdStartV13.ExponentialSquareMoment ColdStartV13.VisitActualArrayEnvelope
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def dir (f : E→ℝ) (v : E) (x : E) := fderiv ℝ f x v
theorem dir_C1 {f : E→ℝ} (h : ContDiff ℝ 2 f) (v : E) : ContDiff ℝ 1 (dir f v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (h.fderiv_right (m:=1) (by norm_num))

def Poly (f : E→ℝ) : Prop := ∃ C ≥ (0:ℝ), ∃ n : ℕ, ∀ x, ‖f x‖ ≤ C*(1+‖x‖)^n
omit [NormedSpace ℝ E] in
theorem Poly.mul {f g : E→ℝ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x*g x) := by
  obtain ⟨C,hC,n,hf'⟩ := hf
  obtain ⟨B,hB,k,hg'⟩ := hg
  refine ⟨C*B,mul_nonneg hC hB,n+k,?_⟩
  intro x
  rw [norm_mul,pow_add]
  exact (mul_le_mul (hf' x) (hg' x) (norm_nonneg _) (by positivity)).trans_eq (by ring)
variable [MeasurableSpace E] [BorelSpace E]
omit [NormedSpace ℝ E] in
theorem Poly.memLp_two {μ : Measure E} (hμ : HasMoment μ) {f : E→ℝ}
    (hp : Poly f) (hf : Continuous f) : MemLp f 2 μ := by
  obtain ⟨C,hC,n,h⟩ := hp
  exact polynomial_test_memLp_two hμ f hf.aestronglyMeasurable hC n h

/-- These are *only* polynomial growth statements on derivatives of the
actual density, log likelihood ratio, and velocity, not adjoint identities,
uncertified integrations by parts, or pre-imposed noncompact integrability. -/
def JetPrice (p R V : E→ℝ) (v θ α : E) : Prop :=
  Poly (dir (Real.log ∘ p) v) ∧ Poly (dir R θ) ∧ Poly (dir V α) ∧
    Poly (dir (dir R θ) v) ∧ Poly (dir (dir V α) v)

def adj (p V : E→ℝ) (v α : E) (x : E) : ℝ :=
  -(dir (Real.log ∘ p) v x) * dir V α x - dir (dir V α) v x

variable [FiniteDimensional ℝ E]
theorem tested (m : Measure E) [m.IsAddHaarMeasure] (p R V : E→ℝ) (v θ α : E)
    (hp : ContDiff ℝ 2 p) (hpos : ∀ x, 0 < p x) (hR : ContDiff ℝ 2 R) (hV : ContDiff ℝ 2 V)
    [IsFiniteMeasure (densityLaw m p)] (hm : HasMoment (densityLaw m p))
    (hj : JetPrice p R V v θ α) :
    let μ := densityLaw m p
    let lhs := fun x => dir R θ x * adj p V v α x
    let rhs := fun x => dir (dir R θ) v x * dir V α x
    Integrable lhs μ ∧ Integrable rhs μ ∧ (∫ x, lhs x ∂μ) = ∫ x, rhs x ∂μ := by
  intro μ lhs rhs
  obtain ⟨hs,hφ,hN,hDφ,hDN⟩ := hj
  have hP := dir_C1 (hp.log (fun x => (hpos x).ne')) v
  have hT := dir_C1 hR θ
  have hF := dir_C1 hV α
  have hDT : Continuous (dir (dir R θ) v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (contDiff_one_iff_fderiv.mp hT).2
  have hDF : Continuous (dir (dir V α) v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (contDiff_one_iff_fderiv.mp hF).2
  have hin {f : E→ℝ} (h : Poly f) (hc : Continuous f) : Integrable f μ :=
    (h.memLp_two hm hc).integrable (by norm_num)
  have h₀ := hin (hs.mul (hφ.mul hN)) (hP.continuous.mul (hT.continuous.mul hF.continuous))
  have h₁ := hin (hφ.mul hN) (hT.continuous.mul hF.continuous)
  have h₂ := hin (hDφ.mul hN) (hDT.mul hF.continuous)
  have h₃ := hin (hφ.mul hDN) (hT.continuous.mul hDF)
  have hEq := density_coordinate_ibp m p (dir R θ) (dir V α) v hpos
    (hp.differentiable (by norm_num)) hT.differentiable_one hF.differentiable_one h₀ h₁ h₂ h₃
  refine ⟨(h₀.neg.sub h₃).congr (ae_of_all _ (fun x => ?_)),h₂,hEq⟩
  dsimp only [Pi.sub_apply, Pi.neg_apply,lhs,adj]
  ring

/-- Both genuine angular contractions for the pair-column identity.
For array basis direction v_j, a position coordinate x_i and the
spare-projected array direction λ_i the test/velocity derivatives swap
slots, but the measure, velocity, score and array derivative are the same.
No independent IBP hypotheses are supplied. -/
theorem both_pair_column_adjoints {I J : Type*} [Fintype I] [Fintype J]
    (m : Measure E) [m.IsAddHaarMeasure] (p R : E→ℝ) (V : J→E→ℝ) (e : J→E)
    (dx lam : I→E) (hp : ContDiff ℝ 2 p) (hpos : ∀ x,0<p x)
    (hR : ContDiff ℝ 2 R) (hV : ∀ j,ContDiff ℝ 2 (V j))
    [IsFiniteMeasure (densityLaw m p)] (hm : HasMoment (densityLaw m p))
    (h₁ : ∀ i j, JetPrice p R (V j) (e j) (lam i) (dx i))
    (h₂ : ∀ i j, JetPrice p R (V j) (e j) (dx i) (lam i)) :
    let μ := densityLaw m p
    (∫ x, ∑ i, ∑ j, dir R (lam i) x * adj p (V j) (e j) (dx i) x ∂μ) =
      (∫ x, ∑ i, ∑ j, dir (dir R (lam i)) (e j) x * dir (V j) (dx i) x ∂μ) ∧
    (∫ x, ∑ i, ∑ j, dir R (dx i) x * adj p (V j) (e j) (lam i) x ∂μ) =
      ∫ x, ∑ i, ∑ j, dir (dir R (dx i)) (e j) x * dir (V j) (lam i) x ∂μ := by
  intro μ
  have ids (u w : I→E) (h : ∀ i j, JetPrice p R (V j) (e j) (u i) (w i)) :
      (∫ x, ∑ i, ∑ j, dir R (u i) x * adj p (V j) (e j) (w i) x ∂μ) =
        ∫ x, ∑ i, ∑ j, dir (dir R (u i)) (e j) x * dir (V j) (w i) x ∂μ := by
    have ht (i : I) (j : J) := tested m p R (V j) (e j) (u i) (w i) hp hpos hR (hV j) hm (h i j)
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (ht i j).1)),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (ht i j).2.1))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => (ht i j).1),integral_finsetSum _ (fun j _ => (ht i j).2.1)]
    exact Finset.sum_congr rfl (fun j _ => (ht i j).2.2)
  exact ⟨ids lam dx h₁,ids dx lam h₂⟩
end
end ColdStartV13.VisitNativePairAdjoints
#print axioms ColdStartV13.VisitNativePairAdjoints.both_pair_column_adjoints
