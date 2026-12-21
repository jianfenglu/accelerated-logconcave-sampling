import ColdStartV13.V13SignedAngularSkewRule
import ColdStartV13.V13GainProductCaps
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.SignedAngularSkewRule
open ColdStartV13.CumulantMajorant ColdStartV13.V13GainProductCaps
namespace ColdStartV13.SignedAngularDivergenceProduct
noncomputable section
variable {ι m o:Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [Fintype o]
local notation "W"=>V ι

/-- Exact compensating derivative when a test field is inserted in
one slot of the genuine Gaussian adjoint. The noise index is an
output in the first term and is contracted in the second. -/
theorem contract_divergence (T:m→ι→W→ℝ) (V:m→W→ℝ) (ρ:ℝ) (w:W)
    (hT:∀j i,DifferentiableAt ℝ (T j i) w) (hV:∀j,DifferentiableAt ℝ (V j) w):
    (∑j:m,(ρ*noiseDiv univ (T j) w)*V j w)=
      ρ*noiseDiv univ (fun i p=>∑j:m,T j i p*V j p) w+
      ∑j:m,∑i:ι,T j i w*(ρ*partialD i (V j) w):=by
  rw [noiseDiv_sum univ univ (fun j i p=>T j i p*V j p) w (fun j _ i _=>(hT j i).mul (hV j))]
  simp only [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [mul_assoc,noiseDiv_product univ (T j) (V j) w (fun i _=>hT j i) (hV j),mul_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

/-- Price the true contracted correction using one rectangular split.
The derivative bank is summed first; dimension does not appear. -/
theorem correction_price (T:o→m→ι→W→ℝ) (V:m→W→ℝ) (ρ:ℝ) (w:W)
    {C:ℝ} (hC:0≤C)
    (hT:splitBound (fun (p:m×ι) i=>T i p.1 p.2 w) C):
    energy (fun i:o=>∑j:m,∑k:ι,T i j k w*(ρ*partialD k (V j) w))≤
      C^2*energy (fun p:m×ι=>ρ*partialD p.2 (V p.1) w):=by
  have h:=contracted_row_energy (fun p:m×ι=>ρ*partialD p.2 (V p.1) w)
    (fun p i=>T i p.1 p.2 w) hC hT
  simpa only [Fintype.sum_prod_type,mul_comm] using h

omit [DecidableEq ι] in
/-- The complementary orientation keeps the same spectral price on
the Gaussian-output bank rather than paying one price per coordinate. -/
theorem output_price (T:o→m→ι→W→ℝ) (V:m→W→ℝ) (w:W)
    {C:ℝ} (hC:0≤C) (hT:splitBound (fun j (p:o×ι)=>T p.1 j p.2 w) C):
    energy (fun p:o×ι=>∑j:m,T p.1 j p.2 w*V j w)≤
      C^2*energy (fun j=>V j w):=by
  have h:=contracted_row_energy (fun j=>V j w) (fun j (p:o×ι)=>T p.1 j p.2 w) hC hT
  simpa only [mul_comm] using h
end
end ColdStartV13.SignedAngularDivergenceProduct
#print axioms ColdStartV13.SignedAngularDivergenceProduct.contract_divergence
#print axioms ColdStartV13.SignedAngularDivergenceProduct.correction_price
#print axioms ColdStartV13.SignedAngularDivergenceProduct.output_price

