import ColdStartV13.GaussianSobolevGrowth

/-!
# First `∇δρ` estimate without contracted-slot dimension losses

This is the first spatial derivative of the Gaussian divergence in
the Appendix A gain estimate. Gaussian and gradient slots are kept
inside the Euclidean row energies; the only external cardinality
is the number of force-output rows.
-/

namespace ColdStartV13.V13HigherGainSobolev

open Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth

noncomputable section
variable {z o I : Type*} [Fintype z] [DecidableEq z] [Fintype o] [Fintype I]

omit [DecidableEq z] in
/-- Pull the whole finite list of derivative slots under one
integral before bounding its energy. Bounding indices separately
would introduce unwanted powers of the Gaussian dimension. -/
theorem integrated_squared_row_le (f : I→V z→ℝ) (hf : ∀ i,Continuous (f i))
    (hG : ∀ i,PolyGrowth (f i)) {C : ℝ} (hC : ∀ y, (∑ i,(f i y)^2)≤C) :
    (∑ i,∫ y,(f i y)^2 ∂gaussian z)≤C := by
  have hi (i : I) : Integrable (fun y=>(f i y)^2) (gaussian z) := by
    simpa only [pow_two] using ((hG i).mul (hG i)).integrable ((hf i).mul (hf i)).measurable
  rw [← integral_finsetSum _ (fun i _=>hi i)]
  have h := integral_mono (integrable_finsetSum _ (fun i (_ : i∈(univ : Finset I))=>hi i))
    (integrable_const C) hC
  simpa only [integral_const,probReal_univ,one_smul] using h

private theorem partial_smooth_finite {f : V z→ℝ} (hf : ContDiff ℝ 2 f) (k : z) :
    ContDiff ℝ 1 (partialD k f) :=
  (hf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const

set_option maxHeartbeats 1100000 in
/-- The first nontrivial Gaussian commutator under the source row
Hilbert–Schmidt caps. Uniform split estimates on an output row imply
these caps; only force-output dimension remains. In the manuscript
this applies to the Gaussian columns of ∂τB=∇δρ F*. -/
theorem first_gain_commutator_energy (U : o→z→V z→ℝ)
    (hU : ∀ i j,ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (U i j))
    {ρ C₀ C₁ C₂ : ℝ} (hρ : ρ^2≤1)
    (hG₀ : ∀ i j,PolyGrowth (U i j))
    (hG₁ : ∀ i j k,GrowthTwo (fun y=>ρ*partialD k (U i j) y))
    (h0 : ∀ i y, (∑ j,(U i j y)^2)≤C₀)
    (h1 : ∀ i y, (∑ k,∑ j,(ρ*partialD k (U i j) y)^2)≤C₁)
    (h2 : ∀ i y, (∑ k,∑ j,∑ l,
      (ρ*partialD l (fun x=>ρ*partialD k (U i j) x) y)^2)≤C₂) :
    (∑ i,∑ k,∫ y,(ρ*partialD k (fun x=>ρ*divergence (U i) x) y)^2 ∂gaussian z)≤
      2*(Fintype.card o : ℝ)*(C₁+C₂+ρ^4*C₀) := by
  let D := fun (i : o) (k j : z) (y : V z)=>ρ*partialD k (U i j) y
  let E := fun (i : o) (k j l : z) (y : V z)=>ρ*partialD l (D i k j) y
  have hcD (i : o) (k j : z) : ContDiff ℝ 2 (D i k j) := by
    have hp : ContDiff ℝ 2 (partialD k (U i j)) :=
      ((hU i j).fderiv_right (m:=2) (by simp)).clm_apply contDiff_const
    exact contDiff_const.mul hp
  have hcE (i : o) (k j l : z) : Continuous (E i k j l) :=
    continuous_const.mul (partial_smooth_finite (hcD i k j) l).continuous
  have hRow (i : o) :
      (∑ k,∫ y,(ρ*partialD k (fun x=>ρ*divergence (U i) x) y)^2 ∂gaussian z)≤
      2*(C₁+C₂+ρ^4*C₀) := by
    have hs₀ : (∑ j,∫ y,(U i j y)^2 ∂gaussian z)≤C₀ :=
      integrated_squared_row_le (U i) (fun j=>(hU i j).continuous) (hG₀ i) (h0 i)
    have hs₁ : (∑ k,∑ j,∫ y,(D i k j y)^2 ∂gaussian z)≤C₁ := by
      have hh := integrated_squared_row_le (fun p : z×z=>D i p.1 p.2)
        (fun p=>(hcD i p.1 p.2).continuous) (fun p=>(hG₁ i p.2 p.1).value)
        (by simpa only [Fintype.sum_prod_type,D] using h1 i)
      simpa only [Fintype.sum_prod_type] using hh
    have hs₂ : (∑ k,∑ j,∑ l,∫ y,(E i k j l y)^2 ∂gaussian z)≤C₂ := by
      have hh := integrated_squared_row_le (fun p : z×z×z=>E i p.1 p.2.1 p.2.2)
        (fun p=>hcE i p.1 p.2.1 p.2.2) (fun p=>(growth_const ρ).mul
          ((hG₁ i p.2.1 p.1).first p.2.2))
        (by simpa only [Fintype.sum_prod_type,E,D] using h2 i)
      simpa only [Fintype.sum_prod_type] using hh
    have hK (k : z) :
        (∫ y,(ρ*partialD k (fun x=>ρ*divergence (U i) x) y)^2 ∂gaussian z)≤
        2*((∑ j,∫ y,(D i k j y)^2 ∂gaussian z) +
          ∑ j,∑ l,∫ y,(E i k j l y)^2 ∂gaussian z) +
        2*ρ^4*(∫ y,(U i k y)^2 ∂gaussian z) := by
      have hs := iterated_divergence_row_energy (U i) (hU i) hρ [k]
        (fun j=>hG₁ i j k) (by
          intro f hf
          have he : f=U i k := by simpa [projectionTerms,scaledDerivatives] using hf
          exact he.symm ▸ hG₀ i k)
      simpa [scaledDerivatives,projectionTerms,D,E] using hs
    calc
      _ ≤ ∑ k, (2*((∑ j,∫ y,(D i k j y)^2 ∂gaussian z) +
            ∑ j,∑ l,∫ y,(E i k j l y)^2 ∂gaussian z) +
            2*ρ^4*(∫ y,(U i k y)^2 ∂gaussian z)) := sum_le_sum fun k _=>hK k
      _ = 2*((∑ k,∑ j,∫ y,(D i k j y)^2 ∂gaussian z) +
            (∑ k,∑ j,∑ l,∫ y,(E i k j l y)^2 ∂gaussian z) +
            ρ^4*(∑ k,∫ y,(U i k y)^2 ∂gaussian z)) := by
        simp only [sum_add_distrib,← mul_sum]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hs₁ hs₂) (mul_le_mul_of_nonneg_left hs₀ (by positivity)))
        (by norm_num)
  calc
    _ ≤ ∑ _i : o,2*(C₁+C₂+ρ^4*C₀) := sum_le_sum fun i _=>hRow i
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]; ring

end
end ColdStartV13.V13HigherGainSobolev
