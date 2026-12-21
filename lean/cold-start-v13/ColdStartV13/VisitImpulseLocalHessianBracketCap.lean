import ColdStartV13.VisitImpulseLocalBracketWindow
import ColdStartV13.VisitTerminalScheduledBorel
import ColdStartV13.VisitTerminalSourceTable
import ColdStartV13.VisitTerminalPhaseBudget

/-! Coarse uniform native Hessian row power, integrated over the exact
history and precision bracket at every original length. We use verified
unit-precision windows, never uniform pointwise-in-precision finiteness
or independence of the conditional law. -/
namespace ColdStartV13.VisitImpulseLocalHessianBracketCap
open Set Finset MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitTerminalSourceTable ColdStartV13.VisitTerminalScheduledBorel
open ColdStartV13.VisitTerminalPhaseBudget ColdStartV13.VisitPrecisionAverage
open ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)

def multiplier (C:Data d):ℝ≥0∞ := ENNReal.ofReal (Real.exp 1)*(100*C.L:ℕ)

theorem one (C:Data d) {t:ℝ} (ht:t∈Icc (0:ℝ) (1/2)) (u:C.ClockChoice)
    (μ:Measure E) [IsProbabilityMeasure μ] (hKL:klDiv μ (stdGaussian E)≠⊤) (x:E)
    (ζ:Reduction C.p C.H) (s:ℝ) (hs:s∈Icc (0:ℝ) (1/16)) (a:C.Idx):
    (∫⁻p,rowCost C t u μ x ζ s (max 10 p) a ∂bracketMeasure (C.L:ℝ))≤
      multiplier C*klDiv μ (stdGaussian E) :=by
  let F:=fun p=>rowCost C t u μ x ζ s (max 10 p) a
  let K:=klDiv μ (stdGaussian E)
  have hF:Measurable F:=by
    simpa only [F,Kernel.const_apply] using
      (scheduled C ht u (Kernel.const ℝ μ) x (fun _=>ζ) (fun _=>s) (fun p=>max 10 p)
        (fun _=>hs) (fun p=>le_max_left 10 p) (measurable_const.max measurable_id) (fun _=>measurable_const) a)
  apply VisitImpulseLocalBracketWindow.actual C.L C.pars.2.2 F hF K
  intro j hj
  have h0:(10:ℝ)≤10+j:=le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hj':(j:ℝ)≤100*(C.L:ℝ):=by exact_mod_cast hj.le
  have h1:(10:ℝ)+j≤endPoint C.L+6:=by unfold endPoint;linarith only [hj']
  have hRows:=source_window C ht u μ hKL x ζ s hs h0 h1
  have he:(∫⁻p in Icc (10+(j:ℝ)) (10+j+1),F p)=
      ∫⁻p in Icc (10+(j:ℝ)) (10+j+1),rowCost C t u μ x ζ s p a:=by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
    simp only [F,max_eq_right (h0.trans hp.1)]
  rw [he]
  exact (Finset.single_le_sum (f:=fun i:C.Idx=>∫⁻p in Icc (10+(j:ℝ)) (10+j+1),rowCost C t u μ x ζ s p i)
    (fun _ _=>bot_le) (Finset.mem_univ a)).trans hRows

theorem actual (C:Data d) {t:ℝ} (ht:t∈Icc (0:ℝ) (1/2)) (u:C.ClockChoice)
    (Λ:Measure (E×E)) [IsProbabilityMeasure Λ] (ν:Measure E) [IsProbabilityMeasure ν]
    (hKL:klDiv Λ (ν.prod (stdGaussian E))≠⊤)
    (ζ:Reduction C.p C.H) (s:ℝ) (hs:s∈Icc (0:ℝ) (1/16)) (a:C.Idx):
    (∫⁻x,∫⁻p,rowCost C t u (Λ.condKernel x) x ζ s (max 10 p) a ∂bracketMeasure (C.L:ℝ) ∂Λ.fst)≤
      multiplier C*ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian E))).toReal-(klDiv Λ.fst ν).toReal) :=by
  let F:=fun x:E=>∫⁻p,rowCost C t u (Λ.condKernel x) x ζ s (max 10 p) a ∂bracketMeasure (C.L:ℝ)
  have h:=VisitTerminalPhaseBudget.phase Λ ν hKL F (fun _=>0) (multiplier C)
    (ae_of_all _ (fun x hx=>by simpa only [mul_zero,zero_add] using one C ht u (Λ.condKernel x) hx x ζ s hs a))
  simpa only [F,lintegral_zero,mul_zero,zero_add] using h

end
end ColdStartV13.VisitImpulseLocalHessianBracketCap
#print axioms ColdStartV13.VisitImpulseLocalHessianBracketCap.one
#print axioms ColdStartV13.VisitImpulseLocalHessianBracketCap.actual
