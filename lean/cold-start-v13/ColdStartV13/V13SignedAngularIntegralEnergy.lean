import ColdStartV13.V13SignedAngularBankContraction
import Mathlib.MeasureTheory.Integral.Prod
open Set Finset MeasureTheory
namespace ColdStartV13.SignedAngularIntegralEnergy
noncomputable section

theorem square_integral {X:Type*} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]
    (hμ:μ Set.univ≤1) (f:X→ℝ) (hf:Integrable f μ) (h₂:Integrable (fun x=>(f x)^2) μ):
    (∫ x,f x ∂μ)^2≤∫ x,(f x)^2 ∂μ:=by
  let c:=∫ x,f x ∂μ
  have hc:Integrable (fun _ : X =>c^2) μ:=integrable_const _
  have hcf:Integrable (fun x=>2*c*f x) μ:=hf.const_mul _
  have hp:0≤∫x,(f x-c)^2 ∂μ:=integral_nonneg (fun _=>sq_nonneg _)
  have he' : (fun x=>(f x-c)^2)=(fun x=>(f x)^2-2*c*f x+c^2):=funext fun x=>by ring
  have hB:Integrable (fun x=>(f x)^2-(2*c)*f x) μ:=h₂.sub hcf
  have he₀ : (∫ x,(f x-c)^2 ∂μ)=
      (∫ x,(f x)^2-(2*c)*f x ∂μ)+(∫ _ : X,c^2 ∂μ):=by
    rw [he']
    exact integral_add hB hc
  have he₁ : (∫ x,(f x)^2-(2*c)*f x ∂μ)=(∫ x,(f x)^2 ∂μ)-(∫ x,(2*c)*f x ∂μ):=integral_sub h₂ hcf
  rw [he₀,he₁,integral_const_mul,integral_const,smul_eq_mul] at hp
  have hμ₁:(μ Set.univ).toReal≤1:=by exact_mod_cast ENNReal.toReal_mono (by simp) hμ
  have hh:=mul_le_mul_of_nonneg_right hμ₁ (sq_nonneg c)
  change c^2≤_
  change (0:ℝ)≤(∫x,(f x)^2 ∂μ) - 2*c*c + (μ Set.univ).toReal*c^2 at hp
  nlinarith only [hp,hh]

/-- A compact-prefix integral costs no dimension and no extra factor
in the weighted Gaussian bank after fixing any derivative and any
oriented test split. The rows can be carried jointly. -/
theorem integrated_bank {X Y ι:Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι]
    (μ:Measure X) [IsFiniteMeasure μ] (ν:Measure Y) [IsProbabilityMeasure ν]
    (hμ:μ Set.univ≤1) (f:ι→X→Y→ℝ) (C:ℝ) (hC:0≤C)
    (hI:∀i y,Integrable (fun x=>f i x y) μ)
    (h₂:∀i y,Integrable (fun x=>(f i x y)^2) μ)
    (hJ:∀i,Integrable (fun p:X×Y=>(f i p.1 p.2)^2) (μ.prod ν))
    (hL:∀i,Integrable (fun y=>(∫x,f i x y ∂μ)^2) ν)
    (hB:∀ x,∑i:ι,∫ y,(f i x y)^2 ∂ν≤C):
    (∑i:ι,∫y,(∫x,f i x y ∂μ)^2 ∂ν)≤C:=by
  have hF(i:ι):Integrable (fun y=>∫ x,(f i x y)^2 ∂μ) ν:=(hJ i).swap.integral_prod_left
  calc
    _ ≤ ∑ i:ι,∫y,∫x,(f i x y)^2 ∂μ ∂ν:=by
      apply sum_le_sum
      intro i _
      exact integral_mono (hL i) (hF i) (fun y=>square_integral μ hμ _ (hI i y) (h₂ i y))
    _ = ∑ i:ι,∫x,∫y,(f i x y)^2 ∂ν ∂μ:=by
      apply sum_congr rfl
      intro i _
      exact (integral_integral_swap (hJ i)).symm
    _ = ∫ x,∑ i:ι,∫ y,(f i x y)^2 ∂ν ∂μ:=by
      exact (integral_finsetSum _ (fun i _=>(hJ i).integral_prod_left)).symm
    _ ≤ ∫ _ : X,C ∂μ:=integral_mono
      (integrable_finsetSum _ (fun i _=>(hJ i).integral_prod_left)) (integrable_const _) hB
    _ ≤ C:=by
      rw [integral_const,smul_eq_mul]
      exact mul_le_of_le_one_left hC (by exact_mod_cast ENNReal.toReal_mono (by simp) hμ)
end
end ColdStartV13.SignedAngularIntegralEnergy
#print axioms ColdStartV13.SignedAngularIntegralEnergy.square_integral
#print axioms ColdStartV13.SignedAngularIntegralEnergy.integrated_bank
