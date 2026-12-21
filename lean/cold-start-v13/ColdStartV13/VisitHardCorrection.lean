import ColdStartV13.VisitMomentumCutoff
import ColdStartV13.VisitMomentumRegression
import ColdStartV13.VisitAdjointHilbertPair
import Mathlib.Algebra.QuadraticDiscriminant

namespace ColdStartV13.VisitHardCorrection
open MeasureTheory ProbabilityTheory Real InnerProductSpace Finset
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.VisitMomentumForm ColdStartV13.VisitMomentumCutoff
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitMatrixCoordinates
open scoped RealInnerProductSpace ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Signed indefinite cross term. The doubled negative-part allowance
avoids a bound in terms of the operator norm or the ambient dimension. -/
theorem shifted_form_cs (Q : E →L[ℝ] E) (c : ℝ) (hc : 0 ≤ c)
    (hs : ∀ a b, ⟪a,Q b⟫_ℝ=⟪b,Q a⟫_ℝ)
    (hl : ∀ x, -c*‖x‖^2 ≤ ⟪x,Q x⟫_ℝ) (a b : E) :
    |⟪a,Q b⟫_ℝ| ≤ √(⟪a,Q a⟫_ℝ+2*c*‖a‖^2)*√(⟪b,Q b⟫_ℝ+2*c*‖b‖^2) := by
  have h (t : ℝ) : 0 ≤ (⟪a,Q a⟫_ℝ+2*c*‖a‖^2)*(t*t)+(2*⟪a,Q b⟫_ℝ)*t+
      (⟪b,Q b⟫_ℝ+2*c*‖b‖^2) := by
    have hp := hl (t • a+b)
    have hm := mul_nonneg hc (sq_nonneg ‖t • a-b‖)
    simp only [←real_inner_self_eq_norm_sq, map_add, map_smul, inner_add_left,inner_add_right,
      inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right] at hp hm
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq]
    rw [hs b a] at hp
    nlinarith only [hp,hm]
  have hd := discrim_le_zero h
  unfold discrim at hd
  have hA : 0 ≤ ⟪a,Q a⟫_ℝ+2*c*‖a‖^2 := by linarith [hl a,mul_nonneg hc (sq_nonneg ‖a‖)]
  have hB : 0 ≤ ⟪b,Q b⟫_ℝ+2*c*‖b‖^2 := by linarith [hl b,mul_nonneg hc (sq_nonneg ‖b‖)]
  have hS : 0 ≤ √(⟪a,Q a⟫_ℝ+2*c*‖a‖^2)*√(⟪b,Q b⟫_ℝ+2*c*‖b‖^2) := by positivity
  apply le_of_sq_le_sq _ hS
  rw [sq_abs,mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB]
  nlinarith only [hd]

variable {Ω : Type*} [MeasurableSpace Ω]
/-- Applied on a whole (precision, physical state) measure. Pointwise
measurability suffices for the cross term: no assumed integrability of
a mixed absolute product. -/
theorem integrated_shifted_form (μ : Measure Ω) (Q : Ω → E →L[ℝ] E) (A B : Ω → E)
    {c : ℝ} (hc : 0 ≤ c) (hs : ∀ z a b, ⟪a,Q z b⟫_ℝ=⟪b,Q z a⟫_ℝ)
    (hl : ∀ z x, -c*‖x‖^2 ≤ ⟪x,Q z x⟫_ℝ)
    (hm : AEStronglyMeasurable (fun z => ⟪A z,Q z (B z)⟫_ℝ) μ) :
    let EA := fun z => ⟪A z,Q z (A z)⟫_ℝ+2*c*‖A z‖^2
    let EB := fun z => ⟪B z,Q z (B z)⟫_ℝ+2*c*‖B z‖^2
    Integrable EA μ → Integrable EB μ →
    Integrable (fun z => ⟪A z,Q z (B z)⟫_ℝ) μ ∧
      (∫ z, |⟪A z,Q z (B z)⟫_ℝ| ∂μ) ≤ √(∫ z, EA z ∂μ)*√(∫ z, EB z ∂μ) := by
  intro EA EB hA hB
  have hnn (z : Ω) (v : E) : 0 ≤ ⟪v,Q z v⟫_ℝ+2*c*‖v‖^2 := by
    linarith [hl z v,mul_nonneg hc (sq_nonneg ‖v‖)]
  have hsA (z : Ω) : ‖√(EA z)‖^2 = EA z := by rw [Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt (hnn z _)]
  have hsB (z : Ω) : ‖√(EB z)‖^2 = EB z := by rw [Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt (hnn z _)]
  have hla : MemLp (fun z => √(EA z)) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable hA.aestronglyMeasurable)).2
    simpa only [hsA] using hA
  have hlb : MemLp (fun z => √(EB z)) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable hB.aestronglyMeasurable)).2
    simpa only [hsB] using hB
  have hI := hla.integrable_mul hlb
  have hpt (z : Ω) : |⟪A z,Q z (B z)⟫_ℝ| ≤ √(EA z)*√(EB z) :=
    shifted_form_cs (Q z) c hc (hs z) (hl z) (A z) (B z)
  have hX : Integrable (fun z => ⟪A z,Q z (B z)⟫_ℝ) μ := hI.mono' hm (ae_of_all _ hpt)
  have hH := (VisitAdjointHilbertPair.inner_pair_energy μ (fun z => √(EA z)) (fun z => √(EB z)) hla hlb).2
  simp only [Real.inner_apply,hsA,hsB] at hH
  refine ⟨hX, (integral_mono hX.abs hI hpt).trans ?_⟩
  exact (le_abs_self _).trans hH

open private qEntry_continuous from ColdStartV13.VisitMomentumPair

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I

theorem q_pair_coords (W : X → ℝ) (x a b : X) :
    ⟪a,toOperator (qCoordinates W x) b⟫_ℝ = ∑ i,∑ j,a i*(qEntry W i j x*b j) := by
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply,toOperator_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change a i*(qEntry W i j x*b j) = a i*(qEntry W i j x*b j)
  rfl

theorem q_symmetric_form (W : X → ℝ) (hW : ContDiff ℝ 2 W) (x a b : X) :
    ⟪a,toOperator (qCoordinates W x) b⟫_ℝ=⟪b,toOperator (qCoordinates W x) a⟫_ℝ := by
  rw [q_pair_coords,q_pair_coords,Finset.sum_comm (f:=fun i j => a i*(qEntry W i j x * b j))]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [qEntry_symmetric W hW j i]
  ring

def jacEnergy (A : X → X) (x : X) := ∑ j, ‖fderiv ℝ A x (basisDir j)‖^2

theorem vector_test_deriv (A : X → X) (ha : Differentiable ℝ A) (x : X) :
    rowDerivSquare (fun (_ : Unit) i y => A y i) x = jacEnergy A x := by
  have d (i j : I) : partialD j (fun y => A y i) x = (fderiv ℝ A x (basisDir j)) i := by
    let ev := EuclideanSpace.proj (𝕜:=ℝ) i
    exact congrArg (fun D : X →L[ℝ] ℝ => D (basisDir j)) (ev.hasFDerivAt.comp x (ha x).hasFDerivAt).fderiv
  simp only [rowDerivSquare,Fintype.sum_unique,d,jacEnergy,EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_comm

theorem physical_diag_price (μ : Measure X) [IsProbabilityMeasure μ] {c p : ℝ}
    (hc₀ : 0≤c) (hc₁ : c≤1/128) (hp : 10≤p) (A : X → X) (hA : ContDiff ℝ 2 A) :
    let ρ := physicalMomentumLaw μ c p
    let W := physicalMomentumPotential μ c p
    let Q := fun z => toOperator (qCoordinates W z)
    Integrable (fun z => ⟪A z,Q z (A z)⟫_ℝ) ρ →
    Integrable (fun z => ‖A z‖^2) ρ → Integrable (jacEnergy A) ρ →
    (∫ z, ⟪A z,Q z (A z)⟫_ℝ ∂ρ) ≤ (∫ z, ‖A z‖^2 ∂ρ)+(∫ z, jacEnergy A z ∂ρ) := by
  intro ρ W Q ih iv id
  let F := fun (_ : Unit) (i : I) (x : X) => A x i
  have hq : momentumQTest W F = fun z => ⟪A z,Q z (A z)⟫_ℝ := by
    funext z
    simp only [momentumQTest,F,Fintype.sum_unique,q_pair_coords,Q]
  have hf : rowSquare F = fun z => ‖A z‖^2 := by
    funext z
    simp only [rowSquare,F,Fintype.sum_unique,EuclideanSpace.real_norm_sq_eq]
  have hd : rowDerivSquare F = jacEnergy A := funext fun z => vector_test_deriv A
    (hA.differentiable (by norm_num)) z
  obtain ⟨hZ,hLaw⟩ := physical_momentum_law_eq_gibbs μ hc₀ hc₁ hp
  have hh := conditional_momentum_form_noncompact W (physical_momentum_contDiff μ hc₀ hc₁ hp)
    hZ F (fun _ i => (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp hA)
  change ρ = ColdStartV13.GaussianGibbsIBP.gibbs W at hLaw
  rw [←hLaw,hq,hf,hd] at hh
  exact hh ih iv id

/-- Genuine lower-momentum law. No spectral-test assumption, upper-adjoint
price or pointwise upper curvature bound is used; `A=Nf` and `B=u`
are the two fields in Appendix B. -/
theorem physical_signed_correction (μ : Measure X) [IsProbabilityMeasure μ] {c p : ℝ}
    (hc₀ : 0≤c) (hc₁ : c≤1/128) (hp : 10≤p) (A B : X → X) (hA : ContDiff ℝ 2 A)
    (hB : ContDiff ℝ 2 B) :
    let ρ := physicalMomentumLaw μ c p
    let W := physicalMomentumPotential μ c p
    let Q := fun z => toOperator (qCoordinates W z)
    let price := fun (F : X→X) => (1+4*p)*(∫ z, ‖F z‖^2 ∂ρ)+(∫ z, jacEnergy F z ∂ρ)
    (∀ F ∈ ({A,B} : Set (X→X)), Integrable (fun z => ⟪F z,Q z (F z)⟫_ℝ) ρ ∧
      Integrable (fun z => ‖F z‖^2) ρ ∧ Integrable (jacEnergy F) ρ) →
    Integrable (fun z => ⟪A z,Q z (B z)⟫_ℝ) ρ ∧
    (∫ z, |⟪A z,Q z (B z)⟫_ℝ| ∂ρ) ≤ √(price A) * √(price B) := by
  intro ρ W Q price h
  let V := fun (F : X → X) z => ⟪F z,Q z (F z)⟫_ℝ+2*(2*p)*‖F z‖^2
  have hV (F : X → X) (hF : ContDiff ℝ 2 F) (hm : F ∈ ({A,B} : Set (X→X))) :
      Integrable (V F) ρ ∧ (∫ z, V F z ∂ρ) ≤ price F := by
    obtain ⟨hq,hn,hd⟩ := h F hm
    have hP := physical_diag_price μ hc₀ hc₁ hp F hF hq hn hd
    refine ⟨hq.add (hn.const_mul _),?_⟩
    unfold V price
    rw [integral_add hq (hn.const_mul _), integral_const_mul]
    linarith
  have pa := hV A hA (by simp)
  have pb := hV B hB (by simp)
  have hW := physical_momentum_contDiff μ hc₀ hc₁ hp
  have hM : Continuous (fun z => ⟪A z,Q z (B z)⟫_ℝ) := by
    simp_rw [show ∀ z, ⟪A z,Q z (B z)⟫_ℝ = ∑ i, ∑ j, A z i*(qEntry W i j z*B z j) from
      fun z => q_pair_coords W z _ _]
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact (((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp hA.continuous).mul
      ((qEntry_continuous W hW i j).mul ((EuclideanSpace.proj (𝕜:=ℝ) j).continuous.comp hB.continuous)))
  have hp₀ : 0 ≤ 2*p := by linarith
  obtain ⟨hI,hbound⟩ := integrated_shifted_form ρ Q A B hp₀
    (fun z => q_symmetric_form W hW z) (physical_momentum_Q_lower μ hc₀ hc₁ hp)
    hM.aestronglyMeasurable pa.1 pb.1
  exact ⟨hI,hbound.trans (mul_le_mul (sqrt_le_sqrt pa.2) (sqrt_le_sqrt pb.2) (sqrt_nonneg _) (sqrt_nonneg _))⟩

end
end ColdStartV13.VisitHardCorrection
#print axioms ColdStartV13.VisitHardCorrection.shifted_form_cs
#print axioms ColdStartV13.VisitHardCorrection.integrated_shifted_form
#print axioms ColdStartV13.VisitHardCorrection.physical_signed_correction
