import ColdStartV13.VisitImpulseNativeTrueAvClock
import ColdStartV13.VisitImpulseNativeTypedSignedClock
import ColdStartV13.VisitImpulseFixedMeanProductJoin
import ColdStartV13.VisitCoefficientOmegaResidual
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

namespace ColdStartV13.VisitImpulseNativeTrueAvSignedClock
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientOmegaResidual
open ColdStartV13.VisitImpulseNativeTypedCovector ColdStartV13.VisitImpulseNativeTrueAvSource
open ColdStartV13.VisitImpulseNativeTrueAvClock ColdStartV13.ExponentialSquareMoment
open ColdStartV13.OuterTableColumns ColdStartV13.ClockSurvivalTablePrice
open scoped ProbabilityTheory
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

open ColdStartV13.VisitLengthDensity ColdStartV13.VisitGaussianSupply
  ColdStartV13.VisitGaussianDirection in
private theorem length_support (d step : ℕ) :
    ∀ᵐ s ∂VisitLengthDensity.law d step,s∈Icc (0:ℝ) VisitLengthDensity.hi := by
  change ∀ᵐ s ∂(baseMeasure d).map (sample step),s∈Icc (0:ℝ) hi
  apply (ae_map_iff (p:=fun s : ℝ=>s∈Icc (0:ℝ) hi)
    (sample_measurable step).aemeasurable measurableSet_Icc).mpr
  exact ae_of_all _ (fun ω=>sampleLength_small (readScalar ω step 0) (readScalar ω step 1))

/-- The original signed integrand, on exactly the array that enters the
cutoff. The two covectors are not tested against separate draws. -/
def payoff (C : Data d) (u : C.ClockChoice) (Λ : Measure (X × X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (z : Param d × Raw C) : ℝ :=
  let x := z.1.1.2
  let μ := Λ.condKernel x
  let s := sRead z.1
  let p := pRead z.1
  let j := nodeSlot C i a
  let y := z.2
  let D := WithLp.ofLp (VisitImpulseNativeDeltaEnergy.delta C u μ x i a false ζ s p y)
  input C μ ζ s p j y D + lag C u μ x i a ζ s p y D

def signedMean (C : Data d) (u : C.ClockChoice) (Λ : Measure (X × X)) [IsProbabilityMeasure Λ]
    (step : ℕ) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) : ℝ :=
  ∫ s, ∫ p, ∫ x, ∫ y, payoff C u Λ i a ζ (((s,x),p),y)
    ∂tape C Λ ζ ((s,x),p) ∂Λ.fst ∂bracketMeasure (C.L : ℝ) ∂VisitLengthDensity.law d step

/-- At each fixed clock use the original paid lag on the genuine sampled
length. Bochner Fubini is used for
the literal rate (proved integrable), and the signed expectation is
substituted by the fibre identity. No time-uniform exceptional set or
joint payoff moment is inserted as an extra premise. -/
theorem fixed (C : Data d) (u : C.ClockChoice) (Λ : Measure (X × X)) [IsProbabilityMeasure Λ]
    (hΛ : HasMoment Λ) (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X)) ≠ ⊤)
    (step : ℕ) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    (hu : (u i a : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hPaid : ∀ᵐ s ∂VisitLengthDensity.law d step, ∀ᵐ p ∂bracketMeasure (C.L : ℝ), ∀ᵐ x ∂Λ.fst,
      VisitCoefficientLocalEndpoint.energy C u i a false .lag Λ ζ 1 s x p ≠ ⊤) :
    (∫ z, rate C i a (u i a) z ∂joint C step Λ ζ) = signedMean C u Λ step i a ζ := by
  let ρs := VisitLengthDensity.law d step
  let π := bracketMeasure (C.L : ℝ)
  let : IsProbabilityMeasure π := VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  let f := rate C i a (u i a)
  let κ := tape C Λ ζ
  let G := fun h : Param d => ∫ y,payoff C u Λ i a ζ (h,y) ∂κ h
  have hLS : ∀ᵐ s ∂ρs, s ∈ Icc (0 : ℝ) (1/16) := by
    simpa only [ρs,VisitLengthDensity.hi] using length_support d step
  have hfibre : ∀ᵐ s ∂ρs, ∀ᵐ p ∂π, ∀ᵐ x ∂Λ.fst,
      (∫ y,f (((s,x),p),y) ∂κ ((s,x),p)) = G ((s,x),p) := by
    filter_upwards [hLS,hPaid] with s hs hsPaid
    filter_upwards [supportP C,hsPaid] with p hp hpPaid
    filter_upwards [fibre_finite Λ ν hKL,hpPaid] with x hxKL hxPaid
    let h : Param d := ((s,x),p)
    have hs' : sRead h = s := sRead_eq h hs
    have hp' : pRead h = p := max_eq_right hp.1.le
    change (∫ y,rate C i a (u i a) (h,y) ∂tape C Λ ζ h) =
      ∫ y,payoff C u Λ i a ζ (h,y) ∂tape C Λ ζ h
    simp only [tape_apply,payoff,hs',hp']
    exact VisitImpulseNativeTypedSignedClock.actual C u Λ x i a ζ (s:=s) (w:=p)
      hs hp.1.le hu hxKL hxPaid
  obtain ⟨hf,hI⟩ := rate_l1 C Λ hΛ step ζ i a (u i a).property
  exact VisitImpulseFixedMeanProductJoin.actual ρs Λ.fst π κ f hf hI G hfibre

def clockChoice (C : Data d) (t : ℝ) : C.ClockChoice :=
  fun _ _ => ⟨max 0 (min 1 t),le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clockChoice_eq (C : Data d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (i : Root C.p) (a : Prefix C.p C.H) : (clockChoice C t i a : ℝ) = t := by
  change max 0 (min 1 t) = t
  rw [min_eq_right ht.2,max_eq_right ht.1]

/-- Integrate the original signed conditional marks along the physical
clock from zero, in the literal sampled-length Av mean. The paid lag
assumption is each-time almost everywhere, in this order. -/
theorem endpoint (C : Data d) (Λ : Measure (X × X)) [IsProbabilityMeasure Λ]
    (hΛ : HasMoment Λ) (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X)) ≠ ⊤)
    (step : ℕ) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    (hPaid : ∀ t ∈ Ioo (0 : ℝ) 1,
      ∀ᵐ s ∂VisitLengthDensity.law d step, ∀ᵐ p ∂bracketMeasure (C.L : ℝ), ∀ᵐ x ∂Λ.fst,
      VisitCoefficientLocalEndpoint.energy C (clockChoice C t) i a false .lag Λ ζ 1 s x p ≠ ⊤) :
    (∫ z, logAt C i a 1 z ∂joint C step Λ ζ) =
      ∫ t in (0 : ℝ)..1, signedMean C (clockChoice C t) Λ step i a ζ := by
  rw [(VisitImpulseNativeTrueAvClock.endpoint C Λ hΛ step ζ i a (b:=1) (by norm_num)).2]
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
  intro t ht
  have he := clockChoice_eq C ⟨ht.1.le,ht.2.le⟩ i a
  have hu : (clockChoice C t i a : ℝ) ∈ Ioo (0 : ℝ) 1 := he.symm ▸ ht
  have h := fixed C (clockChoice C t) Λ hΛ ν hKL step i a ζ hu (hPaid t ht)
  simpa only [he] using h

end
end ColdStartV13.VisitImpulseNativeTrueAvSignedClock
#print axioms ColdStartV13.VisitImpulseNativeTrueAvSignedClock.fixed
#print axioms ColdStartV13.VisitImpulseNativeTrueAvSignedClock.endpoint
