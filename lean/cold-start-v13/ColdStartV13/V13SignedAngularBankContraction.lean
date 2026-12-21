import ColdStartV13.V13SignedAngularDivergenceProduct
import ColdStartV13.V13SignedAngularPolynomialJets
open Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.CumulantMajorant ColdStartV13.V13GainProductCaps
open private ColdStartV13.GaussianSobolevGrowth.growth_finset_sum from ColdStartV13.GaussianSobolevGrowth
namespace ColdStartV13.SignedAngularBankContraction
noncomputable section
variable {z o u m v:Type*} [Fintype z] [DecidableEq z] [Fintype o] [Fintype u] [Fintype m] [Fintype v]
local notation "W"=>V z

/-- Tensor-field product at a fixed split of derivative slots.
All unused test-field slots are retained. The operator bound is
incurred once, not once per product of coordinate sets. -/
theorem product_bank (A:m→(o×u)→ℝ) (V:m→v→ℝ) {C:ℝ}
    (hC:0≤C) (hA:splitBound A C):
    (∑ j:v,energy (fun p:o×u=>∑i:m,V i j*A i p))≤
      C^2*(∑ j:v,energy (fun i:m=>V i j)) :=by
  rw [mul_sum]
  exact sum_le_sum fun j _=>contracted_row_energy (fun i=>V i j) A hC hA

omit [DecidableEq z] in
theorem product_bank_gaussian (A:m→(o×u)→W→ℝ) (V:m→v→W→ℝ) {C:ℝ}
    (hC:0≤C) (hA:∀w,splitBound (fun i p=>A i p w) C)
    (hAmeas:∀i p,Measurable (A i p)) (hVmeas:∀i j,Measurable (V i j))
    (hAg:∀i p,PolyGrowth (A i p)) (hVg:∀i j,PolyGrowth (V i j)) :
    (∑ j:v,∑ p:o×u,∫ w,(∑i:m,V i j w*A i p w)^2 ∂gaussian z)≤
      C^2*(∑ j:v,∑ i:m,∫ w,(V i j w)^2 ∂gaussian z) :=by
  let P:=fun (j:v) (p:o×u) (w:W)=>(∑i:m,V i j w*A i p w)^2
  let Q:=fun (j:v) (i:m) (w:W)=>(V i j w)^2
  have hP (j:v) (p:o×u):Integrable (P j p) (gaussian z):=by
    have hm:Measurable (fun w=>∑i:m,V i j w*A i p w):=
      Finset.measurable_fun_sum _ (fun i _=>(hVmeas i j).mul (hAmeas i p))
    have hg:PolyGrowth (fun w=>∑i:m,V i j w*A i p w):=
      ColdStartV13.GaussianSobolevGrowth.growth_finset_sum _ _ (fun i _=>(hVg i j).mul (hAg i p))
    simpa only [P,pow_two] using (hg.mul hg).integrable (hm.mul hm)
  have hQ (j:v) (i:m):Integrable (Q j i) (gaussian z):=by
    simpa only [Q,pow_two] using ((hVg i j).mul (hVg i j)).integrable ((hVmeas i j).mul (hVmeas i j))
  change (∑ j:v,∑ p:o×u,∫ w,P j p w ∂gaussian z)≤C^2*(∑ j:v,∑ i:m,∫ w,Q j i w ∂gaussian z)
  simp_rw [←integral_finsetSum _ (fun p _=>hP _ p),←integral_finsetSum _ (fun i _=>hQ _ i)]
  rw [←integral_finsetSum _ (fun j _=>integrable_finsetSum _ (fun p _=>hP j p)),
    ←integral_finsetSum _ (fun j _=>integrable_finsetSum _ (fun i _=>hQ j i)),←integral_const_mul]
  refine integral_mono (integrable_finsetSum _ (fun j _=>integrable_finsetSum _ (fun p _=>hP j p)))
    ((integrable_finsetSum _ (fun j _=>integrable_finsetSum _ (fun i _=>hQ j i))).const_mul _) ?_
  intro w
  exact product_bank (fun i p=>A i p w) (fun i j=>V i j w) hC (hA w)
end
end ColdStartV13.SignedAngularBankContraction
#print axioms ColdStartV13.SignedAngularBankContraction.product_bank_gaussian

