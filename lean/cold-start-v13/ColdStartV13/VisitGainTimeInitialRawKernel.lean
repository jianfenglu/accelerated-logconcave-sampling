import ColdStartV13.VisitImpulseNativeObservableBorel
import ColdStartV13.VisitImpulseLocalRawMoments
import ColdStartV13.VisitInitialEntropyProductParams
import Mathlib.Probability.Kernel.WithDensity

/-! The literal conditional raw law as a Markov kernel on the joint
sampled length, retained X and precision; time is not resampled.
This gives a single physical measure for the initial gain/time
square and signed Cauchy/Fubini tests. -/
namespace ColdStartV13.VisitGainTimeInitialRawKernel
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.VisitTerminalBorelSource
open ColdStartV13.ParametricRetainedLikelihood
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitInitialEntropyProductParams
open scoped ENNReal
noncomputable section

variable {T : Type*} [MeasurableSpace T] {d m : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d

theorem joint (K : Kernel T X) [IsMarkovKernel K] (β : T→ℝ)
    (hb : Measurable β) (hb₀ : ∀t,0<β t) (hb₁ : ∀t,(β t)^2<1)
    (e : T→Fin m→ℝ) (he : ∀j,Measurable (fun t=>e t j)) (hlen : ∀t,(∑j,e t j^2)=(β t)^2) :
    ∃ J : Kernel T Y, IsMarkovKernel J ∧
      ∀ t,J t=(sourceRetainedJoint (K t) (axis (β t) (e t)) (β t)).fst := by
  let R := fun q : T×Y=>normalizedRead (β q.1) (e q.1) q.2
  have hR : Measurable R := read_joint β hb e he
  let D := fun t (y : Y)=>ENNReal.ofReal (Real.exp (ell (K t) (β t) (R (t,y))))
  have hD : Measurable (Function.uncurry D) :=
    (((parametric_ell_measurable K hb).comp (measurable_fst.prodMk hR)).exp).ennreal_ofReal
  let J := (Kernel.const T (stdGaussian Y)).withDensity D
  have hEq (t : T) : J t=(sourceRetainedJoint (K t) (axis (β t) (e t)) (β t)).fst := by
    calc
      J t = (stdGaussian Y).withDensity (D t) := by
        change ((Kernel.const T (stdGaussian Y)).withDensity D) t=_
        rw [Kernel.withDensity_apply _ hD,Kernel.const_apply]
      _ = _ := (law_density (K t) (hb₀ t) (hb₁ t) (e t) (hlen t)).symm
  refine ⟨J,⟨fun t=>?_⟩,hEq⟩
  rw [hEq t]
  exact VisitImpulseLocalRawMoments.probability (K t) (β t) (e t)

theorem actual (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) :
    ∃ J : Kernel (Param d) (ArraySpace (Total C.p C.H+1) d), IsMarkovKernel J ∧
      ∀ t,J t=(sourceRetainedJoint (Λ.condKernel (x t)) (axis (β t) (e C ζ t)) (β t)).fst := by
  obtain ⟨hx,_,_,hb,hb₀,hb₁,he,hLen⟩ := parameters C ζ
  let K := Λ.condKernel.comap (x (d:=d)) hx
  obtain ⟨J,hJ,hEq⟩ := joint K β hb hb₀ hb₁ (e C ζ) he hLen
  refine ⟨J,hJ,fun t=>?_⟩
  simpa only [K,Kernel.comap_apply] using hEq t

#print axioms joint
#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialRawKernel
