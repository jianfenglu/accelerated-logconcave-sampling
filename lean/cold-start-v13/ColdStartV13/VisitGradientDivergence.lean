import ColdStartV13.VisitObservationBochnerClosure
namespace ColdStartV13.VisitGradientDivergence
open MeasureTheory ProbabilityTheory Finset Set Filter InnerProductSpace
open ColdStartV13.GaussianObservation ColdStartV13.GaussianSobolev
open ColdStartV13.VisitObservationBochner ColdStartV13.VisitObservationBochnerClosure ColdStartV13.ForceMixing
open scoped ContDiff Topology NNReal
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
open private ColdStartV13.GaussianSobolev.partial_contDiff from ColdStartV13.GaussianSobolev

private theorem grad_div {W:E→ℝ} (hW:ContDiff ℝ 2 W) (U:ι→E→ℝ) (hU:∀ i,ContDiff ℝ 2 (U i)) (j:ι) (z:E) :
    partialD j (WeightedRowBochner.divergence W U) z =
      WeightedRowBochner.divergence W (fun i=>partialD j (U i)) z +
      ∑ i, partialD j (partialD i W) z * U i z := by
  have hAc (i:ι) : DifferentiableAt ℝ (WeightedRowBochner.adjoint W i (U i)) z := by
    have hD (f:E→ℝ) (h:ContDiff ℝ 2 f) := (ColdStartV13.GaussianSobolev.partial_contDiff (k:=1) h i).differentiable one_ne_zero z
    exact ((hD W hW).mul ((hU i).differentiable (by norm_num) z)).sub (hD _ (hU i))
  change fderiv ℝ (fun x=>∑ i, WeightedRowBochner.adjoint W i (U i) x) z (basisDir j)=_
  rw [fderiv_fun_sum (u:=univ) (fun i _=>hAc i),_root_.sum_apply]
  change (∑ i,partialD j (WeightedRowBochner.adjoint W i (U i)) z)=_
  simp_rw [WeightedRowBochner.weighted_adjoint_comm W hW (hU _) j];rw [sum_add_distrib];rfl

/-- One spatial derivative may pass an *actual* unbounded observation
divergence at dimension-free Sobolev cost. The only multiplicative
curvature constant is the squared score-Jacobian operator norm. -/
theorem gradient_divergence_price (μ:Measure E) [IsProbabilityMeasure μ] (X:E)
    {r s g:ℝ} (hr:0<r) (hs:0<s) (hg:s^2+g^2=1)
    (U:ι→E→ℝ) (hu:∀ i,ContDiff ℝ 3 (U i)) (M:ℝ)
    (hmat:∀ z:E, ∀ v:ι→ℝ,(∑ j,(∑ i,partialD j (partialD i (obsPotential μ X r g s)) z*v i)^2)≤M*(∑ i,(v i)^2)) :
    let ν := (linearObservationJoint μ X r g s).fst
    let W := obsPotential μ X r g s
    (∀ i,MemLp (U i) 2 ν) → (∀ j i,MemLp (partialD j (U i)) 2 ν) →
    (∀ l j i,MemLp (partialD l (partialD j (U i))) 2 ν) →
    (∀ j,MemLp (partialD j (WeightedRowBochner.divergence W U)) 2 ν) ∧
    (∑ j,∫ z,(partialD j (WeightedRowBochner.divergence W U) z)^2 ∂ν) ≤
      2*(s⁻¹^2*(∑ j,∑ i,∫ z,(partialD j (U i) z)^2 ∂ν)+
         (∑ j,∑ i,∑ l,∫ z,(partialD l (partialD j (U i)) z)^2 ∂ν)+M*(∑ i,∫ z,(U i z)^2 ∂ν)) := by
  intro ν W h₀ h₁ h₂
  let : IsProbabilityMeasure (linearObservationJoint μ X r g s) := scalarObservation_probability μ X hr g s
  let : IsProbabilityMeasure ν := by dsimp [ν];infer_instance
  have hW : ContDiff ℝ 2 W := obs_contDiff μ X g hr hs
  let a := fun j:ι=> WeightedRowBochner.divergence W (fun i=>partialD j (U i))
  let b := fun (j:ι) (z:E)=>∑ i,partialD j (partialD i W) z*U i z
  let q := fun j:ι=>partialD j (WeightedRowBochner.divergence W U)
  have hB (j:ι) := actual_observation_bochner μ X hr hs hg (fun i=>partialD j (U i))
    (fun i=>ColdStartV13.GaussianSobolev.partial_contDiff (k:=2) (hu i) j) (h₁ j) (fun i l=>h₂ l j i)
  have hsum (z:E) : (∑ j,(b j z)^2)≤M*(∑ i,(U i z)^2) := hmat z (fun i=>U i z)
  have hc (j:ι) : Continuous (b j) := continuous_finsetSum univ (fun i _=>
    ((ColdStartV13.GaussianSobolev.partial_contDiff (k:=0) (ColdStartV13.GaussianSobolev.partial_contDiff (k:=1) hW i) j).continuous.mul (hu i).continuous))
  have hir : Integrable (fun z:E=>∑ i,(U i z)^2) ν := integrable_finsetSum univ (fun i _=>(h₀ i).integrable_sq)
  have hbl (j:ι) : MemLp (b j) 2 ν := by
    apply (memLp_two_iff_integrable_sq (hc j).aestronglyMeasurable).2
    refine (hir.const_mul M).mono' ((hc j).pow 2).aestronglyMeasurable (ae_of_all _ fun z=>?_ )
    change ‖(b j z)^2‖≤M*(∑ i,(U i z)^2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (f:=fun i=>(b i z)^2) (fun i _=>sq_nonneg _) (Finset.mem_univ j)).trans (hsum z)
  have hbcap := integral_mono (integrable_finsetSum univ (fun i _=>(hbl i).integrable_sq)) (hir.const_mul M) hsum
  rw [integral_finsetSum univ (fun i _=>(hbl i).integrable_sq),integral_const_mul,integral_finsetSum univ (fun i _=>(h₀ i).integrable_sq)] at hbcap
  have hq (j:ι) : q j=fun z:E=>a j z+b j z := funext (fun z=>grad_div hW U (fun i=>(hu i).of_le (by norm_num)) j z)
  have hal (j:ι) : MemLp (a j) 2 ν := (hB j).1
  have hqs (j:ι) : MemLp (q j) 2 ν := by rw [hq j]; exact (hal j).add (hbl j)
  refine ⟨hqs,?_⟩
  have hqb (j:ι) : (∫ z,(q j z)^2 ∂ν)≤2*((∫ z,(a j z)^2 ∂ν)+(∫ z,(b j z)^2 ∂ν)) := by
    have hsumI : Integrable (fun z:E=>(a j z)^2+(b j z)^2) ν := (hal j).integrable_sq.add (hbl j).integrable_sq
    have h := integral_mono (hqs j).integrable_sq (hsumI.const_mul 2)
      (fun z=>show (q j z)^2≤2*((a j z)^2+(b j z)^2) by rw [hq];nlinarith only [sq_nonneg (a j z-b j z)])
    rwa [integral_const_mul,integral_add (hal j).integrable_sq (hbl j).integrable_sq] at h
  have hqcap := Finset.sum_le_sum (s:=univ) (fun j _=>hqb j)
  have hacap := Finset.sum_le_sum (s:=univ) (fun j _=>(hB j).2)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib] at hacap hqcap
  change _ ≤ s⁻¹^2*(∑ j, ∑ i, ∫ z,(partialD j (U i) z)^2 ∂ν) +
    ∑ j,∑ i,∑ l,∫ z,(partialD l (partialD j (U i)) z)^2 ∂ν at hacap
  change (∑ j,∫ z,(q j z)^2 ∂ν)≤_
  change (∑ j,∫ z,(a j z)^2 ∂ν)≤_ at hacap
  exact hqcap.trans (mul_le_mul_of_nonneg_left (add_le_add hacap hbcap) (by norm_num))

end
end ColdStartV13.VisitGradientDivergence

#print axioms ColdStartV13.VisitGradientDivergence.gradient_divergence_price
