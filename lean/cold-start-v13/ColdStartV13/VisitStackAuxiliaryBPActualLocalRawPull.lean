import ColdStartV13.VisitStackAuxiliaryBPActualRowView
import ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector

namespace ColdStartV13.VisitStackAuxiliaryBPActualLocalRawPull
open Filter Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientLocalEndpoint
open ColdStartV13.VisitCoefficientLocalNativeLag ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitLocalActualRayEnvelope (rayPath)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitTerminalActualUpperLaw (pack)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped BigOperators ENNReal ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X

/-- Original local score through the actual full-tree chart. The
selected smooth k is converted to the true conditional rank-one
mark before testing the retained coordinate; a replacement score
or a separate Gaussian fibre is not used. -/
theorem actual (C : Data d) (H : C.H=h+1) (w : N C.p h) (u : C.ClockChoice)
    (term : Bool) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (J : X→ℝ) (hJ : ContDiff ℝ 1 J)
    (ζ : Reduction C.p C.H) (s : ℝ) {p : ℝ} (hp : 10≤p)
    (g₁ g₂ : ℝ) (θ : X→B≃ᵐB)
    (E : State d (M C.p h)≃State d (M C.p h))
    (b : Fin (M C.p h)→ℝ)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    let hA : Total C.p C.H+1=Total C.p (h+1)+1 := congrArg (fun j=>Total C.p j+1) H
    let i := root C w
    let a := branch C H w
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    let β := precisionGain p
    let e := full β (retained C.p C.H ζ s)
    let e' : Fin (Total C.p (h+1)+1)→ℝ := hA ▸ e
    let I := select (p:=C.p) (h:=h)
    Matches C hr.1 hr.2 term (u i a) θ →
    (e' ∘ I=fun j=>β*b j) →
    (∀ y : ArraySpace (Total C.p (h+1)+1) d,
      normalizedRead β e' y=(lift (d:=d) b).adjoint (keep I y)) →
    ∀ᵐ x ∂Λ.fst,∀ y : ArraySpace (Total C.p C.H+1) d,
      let y' : ArraySpace (Total C.p (h+1)+1) d := hA ▸ y
      ‖VisitStackAuxiliaryBPActualRowView.localView C w g₁ g₂ E θ term (rel J k b)
        (pack (E (x,keep I y')))‖^2=
        ∑ q : Option Bool×Fin d,(residual (Λ.condKernel x) β e
          (nativeBare C u i a term .lag x q) (localN C u x i a term .lag q) y)^2 := by
  intro hA i a hr β e e' I hθ hColumn hRead
  have hRaw := VisitStackAuxiliaryBPNativeRawCovector.actual Λ J hJ hp b k hk hkP hLaw
  have hβ : β≠0 := (precisionGain_bounds hp).1.ne'
  filter_upwards [hRaw] with x hx
  intro y y'
  let K := (fderiv ℝ (rel J k b) (x,keep I y')).comp
    (ContinuousLinearMap.inr ℝ X (ArraySpace (M C.p h) d))
  have hK (v : ArraySpace (M C.p h) d) :
      K v=inner ℝ (lift (e' ∘ I) (z (Λ.condKernel x) β (normalizedRead β e' y'))) v := by
    change fderiv ℝ (rel J k b) (x,keep I y') (0,v)=_
    rw [hColumn,hRead y',←VisitStackAuxiliaryBPNativeRawCovector.normalized_lift hβ b (keep I y')]
    exact hx (keep I y') v
  rw [VisitStackAuxiliaryBPActualRowView.at_chart]
  exact VisitStackAuxiliaryCompactCoefficientLag.actual C H w u term (Λ.condKernel x)
    x ζ s hp g₁ g₂ y θ K hθ hK

end
end ColdStartV13.VisitStackAuxiliaryBPActualLocalRawPull
#print axioms ColdStartV13.VisitStackAuxiliaryBPActualLocalRawPull.actual
