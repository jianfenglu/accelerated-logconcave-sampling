import ColdStartV13.V13SignedAngularMaterialTools
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open Set Filter MeasureTheory
open scoped Topology
namespace ColdStartV13.SignedAngularIntegralSkew
noncomputable section

section FTC
variable {W:Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
/-- Integrate the two actual one-sided calibrated velocities from the
same zero correction. No artificial differentiability across the seam. -/
theorem two_leg_ftc {l m b:ℝ} (hlm:l≤m) (hmb:m≤b)
    (V A B:ℝ→W) (h₀:V l=0)
    (hA:∀t∈Set.Icc l m,HasDerivWithinAt V (A t) (Set.Icc l m) t)
    (hB:∀t∈Set.Icc m b,HasDerivWithinAt V (B t) (Set.Icc m b) t)
    (hIA:IntervalIntegrable A volume l m) (hIB:IntervalIntegrable B volume m b) :
    V b=(∫ t in l..m,A t)+(∫ t in m..b,B t):=by
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hlm
    (fun t ht=>(hA t ht).continuousWithinAt)
    (fun t ht=>((hA t (Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem (Ioo_subset_Ico_self ht))).mono Ioi_subset_Ici_self) hIA
  have h₂ := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hmb
    (fun t ht=>(hB t ht).continuousWithinAt)
    (fun t ht=>((hB t (Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem (Ioo_subset_Ico_self ht))).mono Ioi_subset_Ici_self) hIB
  rw [h₁,h₂,h₀]
  abel
end FTC

section Fubini
variable {W T:Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [MeasurableSpace W] [MeasurableSpace T]
/-- Pull a genuinely varying path skew coefficient through the weak
Gaussian adjoint by Fubini. Integrability conditions refer only to
the compactly tested scalar functions and the finite time path. -/
theorem adjoint_under_time_integral (Γ:Measure W) (ν:Measure T) [SFinite Γ] [SFinite ν]
    (G:T→W→ℝ) (U:T→W→W) (ψ:W→ℝ) (F:W→W→L[ℝ]ℝ)
    (hU:∀w,Integrable (fun t=>U t w) ν)
    (hL:Integrable (fun q:W×T=>ψ q.1*G q.2 q.1) (Γ.prod ν))
    (hD:Integrable (fun q:W×T=>F q.1 (U q.2 q.1)) (Γ.prod ν))
    (hPair:∀ᵐ t ∂ν,(∫w,ψ w*G t w ∂Γ)=∫w,F w (U t w) ∂Γ) :
    (∫w,ψ w*(∫t,G t w ∂ν) ∂Γ)=∫w,F w (∫t,U t w ∂ν) ∂Γ:=by
  let X:=fun q:W×T=>ψ q.1*G q.2 q.1
  let Y:=fun q:W×T=>F q.1 (U q.2 q.1)
  change (∫w,ψ w*(∫t,G t w ∂ν) ∂Γ)=_
  calc
    _ = ∫ w,∫t,X (w,t) ∂ν ∂Γ :=integral_congr_ae (ae_of_all _ fun w=>by
      dsimp only [X]
      exact (integral_const_mul (ψ w) (fun t=>G t w)).symm)
    _ = ∫ q,X q ∂(Γ.prod ν):=(integral_prod X hL).symm
    _ = ∫ t,∫w,X (w,t) ∂Γ ∂ν :=integral_prod_symm X hL
    _ = ∫ t,∫w,Y (w,t) ∂Γ ∂ν:=integral_congr_ae hPair
    _ = ∫ q,Y q ∂(Γ.prod ν):=(integral_prod_symm Y hD).symm
    _ = ∫ w,∫t,Y (w,t) ∂ν ∂Γ:=integral_prod Y hD
    _ = _:=integral_congr_ae (ae_of_all _ fun w=>((F w).integral_comp_comm (hU w)))
end Fubini
end
end ColdStartV13.SignedAngularIntegralSkew
#print axioms ColdStartV13.SignedAngularIntegralSkew.two_leg_ftc
#print axioms ColdStartV13.SignedAngularIntegralSkew.adjoint_under_time_integral

