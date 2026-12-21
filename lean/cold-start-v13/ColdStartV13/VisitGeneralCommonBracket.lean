import ColdStartV13.VisitGeneralGainFacts
import ColdStartV13.VisitMixedBracketTail
import ColdStartV13.VisitGeneralMixedNormalize
import ColdStartV13.VisitObservedBracket

namespace ColdStartV13.VisitGeneralCommonBracket

open Real Set MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.VisitRetainedLikelihoodBridge
open ColdStartV13.VisitRetainedOUProjection ColdStartV13.VisitGeneralGainClock
open ColdStartV13.VisitHardSignedPosition (lowerLaw)
open ColdStartV13.VisitHardActualLowerLaw (refLog)
open ColdStartV13.VisitPrecisionAverage ColdStartV13.OuterTableColumns
open ColdStartV13.VisitObservedBracket (transport_window)
open scoped ENNReal
noncomputable section

variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => X×X

/-- The genuine retained lower integrals on different upper windows are
exactly the same observable after attenuation along the actual gain path. -/
theorem common_integral (ν : Measure X) [IsProbabilityMeasure ν]
    (κ Hi : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel Hi]
    (A J : X→ℝ) (hA : Measurable A) (hJ : Measurable J)
    (hν : ν=volume.withDensity (fun x=>ENNReal.ofReal (exp (A x-J x))))
    {gain speed : ℝ→ℝ} {a v m p η : ℝ} (w : Window gain speed a v m)
    (hp : p∈Icc a (a+1)) (hη : 0<η) (hn : ∀r∈Icc a v,η/r≤1-(gain r)^2)
    (hHi : ∀ x,Hi x=retainedLaw (κ x) (gain v))
    (Pay : (S→ℝ)→S→ℝ)
    (hG : Measurable (Function.uncurry (relativeJointLog κ A (gain p)))) :
    let t := time gain v
    let G := Function.uncurry (relativeJointLog κ A (exp (-t p)*gain v))
    let B := Function.uncurry (relativeJointLog κ A (gain p))
    (∫ z, Pay G z ∂retainedLower (ν ⊗ₘ Hi) (t p)) =
     ∫ z,Pay B z ∂lowerLaw J refLog B := by
  intro t G B
  have eq : G = B := by
    dsimp only [G,B,t]
    rw [(attenuation w hp).2]
  rw [eq,VisitGeneralGainObservation.joint_lower ν κ Hi A J hA hJ hν w hp hη hn hHi hG]

/-- Bracket any generic one-observation estimate on its actual overlapping
precision windows. Only the original separately priced terminal error
through p*+2 enters; no terminal inequality is deduced from mere L²
integrability. -/
theorem common_multest (Q F G : ℝ→ℝ)
    (hq : Measurable Q) (hf : Measurable F) (hg : Measurable G)
    (hq₀ : ∀ p,0≤Q p) (hf₀ : ∀ p,0≤F p) (hg₀ : ∀ p,0≤G p)
    (L : ℕ) (hL : 1≤L) {C S₀ : ℝ} (hC : 0≤C) (hS : 1≤S₀)
    (hFI : Integrable F (bracketMeasure L)) (hGI : Integrable G (bracketMeasure L))
    (E : ℝ→ℝ→ℝ) :
    let ε := (2:ℝ)^(-4*(L:ℝ))
    let iStar := ε*S₀
    let P := endPoint L
    (∀ j : ℕ, j<100*L → ∀ v∈Icc (10+(j:ℝ)+2) (10+(j:ℝ)+3),
      IntegrableOn (E v) (Icc (10+(j:ℝ)) (10+(j:ℝ)+1)) ∧
      (∫ p in Icc (10+(j:ℝ)) (10+(j:ℝ)+1), |E v p|)≤C*√(F v)*√(G v+ε) ∧
      (∀ p∈Icc (10+(j:ℝ)) (10+(j:ℝ)+1),Q p=|E v p|)) →
    (∀ v∈Ioc P (P+2),F v≤(2:ℝ)^(20*(L:ℝ))*S₀ ∧ G v+ε≤(2:ℝ)^(20*(L:ℝ))*S₀) →
    Integrable Q (bracketMeasure L) ∧
      (∫ p,Q p ∂bracketMeasure L) ≤ (2*C*exp 3)*
        √((∫ p,F p ∂bracketMeasure L)+iStar)*√((∫ p,G p ∂bracketMeasure L)+iStar) := by
  intro ε iStar P hLocal hEnd
  refine VisitMixedBracketTail.multest Q F G hq hf hg hq₀ hf₀ hg₀ L hL hC hS hFI hGI ?_ hEnd
  intro j hj v hv
  obtain ⟨hI,hB,hEq⟩ := hLocal j hj v hv
  exact transport_window (E v) Q _ _ hI hB hEq

#print axioms common_integral
#print axioms common_multest
end
end ColdStartV13.VisitGeneralCommonBracket
