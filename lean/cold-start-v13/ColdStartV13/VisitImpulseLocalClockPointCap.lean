import ColdStartV13.VisitImpulseLocalClockNativePointPrice
import ColdStartV13.VisitCoefficientActualLocalOrigin
import ColdStartV13.VisitTerminalPhysicalPointwise

/-! Uniform fixed original length and precision square-integral cap for
the native Δ_C and Rloc fields used in the local clock tail. The numerical
anchor is the true fresh Gaussian fit and the transported remainder is
the original phase excess, not an unrelated global score bound. -/
namespace ColdStartV13.VisitImpulseLocalClockPointCap
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.VisitCoefficientLocalEndpoint
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientLocalZeroFibre
open ColdStartV13.VisitImpulseLocalClockNativeParameters
open ColdStartV13.VisitTerminalCrudeBill ColdStartV13.VisitPrecisionAverage
open scoped ENNReal
noncomputable section
variable {d:ℕ}

def budget (C:Data d) (Λ:Measure (V (Fin d)×V (Fin d))) (ν:Measure (V (Fin d))) (f:Field):ℝ≥0∞ :=
  2*ENNReal.ofReal ((base C)⁻¹^4)+4*localCap C f*
    ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian (V (Fin d))))).toReal-(klDiv Λ.fst ν).toReal)

theorem physical : ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A)
    (Λ:Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ] (ν:Measure (V (Fin d))) [IsProbabilityMeasure ν]
    (_hKL:klDiv Λ (ν.prod (stdGaussian (V (Fin d))))≠⊤)
    {t₀:ℝ} (_ht₀:t₀∈Icc (0:ℝ) (1/2)) (u:C.ClockChoice)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) (f:Field)
    {s p:ℝ} (_hs:s∈Ioc (0:ℝ) (1/16)) (_hp:10≤p) (_hmax:p≤endPoint C.L+6),
    (∫⁻x,energy C u i a true f Λ ζ 1 s x p ∂Λ.fst)≤budget C Λ ν f:=by
  obtain ⟨Amin,HA⟩:=VisitCoefficientActualLocalOrigin.fibre 4
  refine ⟨Amin,?_⟩
  intro d C hA Λ _ ν _ hKL t₀ ht₀ u i a ζ f s p hs hp hmax
  have hPhys:=VisitTerminalPhysicalPointwise.actual_local C ht₀ u Λ ν hKL i a ζ
    ⟨hs.1.le,hs.2⟩ hp hmax true f
  let K:=ENNReal.ofReal ((base C)⁻¹^4)
  have hz:(∫⁻x,energy C u i a true f Λ ζ 0 s x p ∂Λ.fst)≤K:=by
    calc
      _≤∫⁻x,K ∂Λ.fst:=lintegral_mono (fun x=>
        VisitCoefficientZeroCollapse.local_input_cap C ht₀ u Λ x i a true f ζ hs hp K
          (fun y=>HA C hA u i a true f y))
      _=K:=by simp
  exact hPhys.trans (add_le_add (mul_le_mul' (le_refl (2:ℝ≥0∞)) hz) le_rfl)

theorem actual : ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A)
    (Λ:Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ] (ν:Measure (V (Fin d))) [IsProbabilityMeasure ν]
    (_hKL:klDiv Λ (ν.prod (stdGaussian (V (Fin d))))≠⊤)
    {t₀ t:ℝ} (_ht₀:t₀∈Icc (0:ℝ) (1/2)) (_ht:t∈Icc (0:ℝ) 1)
    (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H)
    {s p:ℝ} (_hs:s∈Ioc (0:ℝ) (1/16)) (_hp:10≤p) (_hmax:p≤endPoint C.L+6),
    (∫⁻x,deltaSq C Λ i a ζ s x p t ∂Λ.fst)≤budget C Λ ν .vel ∧
    (∫⁻x,residualSq C Λ i a ζ s x p t ∂Λ.fst)≤budget C Λ ν .residual:=by
  obtain ⟨Amin,HA⟩:=physical
  refine ⟨Amin,?_⟩
  intro d C hA Λ _ ν _ hKL t₀ t ht₀ ht i a ζ s p hs hp hmax
  let u:C.ClockChoice:=fun _ _=>⟨t,ht⟩
  have hD:=HA C hA Λ ν hKL ht₀ u i a ζ .vel hs hp hmax
  have hR:=HA C hA Λ ν hKL ht₀ u i a ζ .residual hs hp hmax
  exact ⟨(lintegral_mono (fun x=>VisitImpulseLocalClockNativePointPrice.delta_end
      C Λ x i a ζ s hp ht)).trans hD,
    (lintegral_mono (fun x=>(VisitImpulseLocalClockNativePointPrice.residual_end
      C Λ x i a ζ s p ht).le)).trans hR⟩

end
end ColdStartV13.VisitImpulseLocalClockPointCap
#print axioms ColdStartV13.VisitImpulseLocalClockPointCap.physical
#print axioms ColdStartV13.VisitImpulseLocalClockPointCap.actual
