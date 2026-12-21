import ColdStartV13.VisitStackAuxiliaryCompactCoefficientRoot
import ColdStartV13.VisitStackAuxiliaryBPNativeLaw
import ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector
import ColdStartV13.VisitStackAuxiliaryCoefficientKeepRead

namespace ColdStartV13.VisitStackAuxiliaryBPActualRootView
open ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitCoefficientFreshRefresh (port)
open ColdStartV13.VisitStackAuxiliaryCompactCoefficientRoot (rootVec)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- Original root hat as a function of the actual finite-p chart
observation, not the score of an independently chosen initial fibre. -/
def rootView (C : Data d) (t : ℝ) (E : State d (M C.p h)≃State d (M C.p h))
    (θ : X→X≃ᵐX) (raw : State d (M C.p h)→ℝ)
    (v : ColdStartV13.VisitTerminalActualUpperLaw.Block d
      (physicalCount C.p h+VisitStackAuxiliaryFullLabels.size C.p h)) :
    V (Bool×Fin d) :=
  let x := E.symm (ColdStartV13.VisitTerminalActualUpperLaw.unpack v)
  let j := slot (p:=C.p) (h:=h) none
  let K := (fderiv ℝ raw x).comp (ContinuousLinearMap.inr ℝ X (ArraySpace (M C.p h) d))
  rootVec C t θ (x.1,readBlock j x.2) (K.comp (port j))

theorem at_chart (C : Data d) (t : ℝ) (E : State d (M C.p h)≃State d (M C.p h))
    (θ : X→X≃ᵐX) (raw : State d (M C.p h)→ℝ) (x : State d (M C.p h)) :
    let j := slot (p:=C.p) (h:=h) none
    let K := (fderiv ℝ raw x).comp (ContinuousLinearMap.inr ℝ X (ArraySpace (M C.p h) d))
    rootView C t E θ raw (ColdStartV13.VisitTerminalActualUpperLaw.pack (E x))=
      rootVec C t θ (x.1,readBlock j x.2) (K.comp (port j)) := by
  intro j K
  have hc : ColdStartV13.VisitTerminalActualUpperLaw.unpack
      (ColdStartV13.VisitTerminalActualUpperLaw.pack (E x))=E x :=
    (ColdStartV13.VisitTerminalActualUpperLaw.equiv d
      (physicalCount C.p h+VisitStackAuxiliaryFullLabels.size C.p h)).left_inv (E x)
  rw [rootView,hc,E.symm_apply_apply]

end
end ColdStartV13.VisitStackAuxiliaryBPActualRootView
#print axioms ColdStartV13.VisitStackAuxiliaryBPActualRootView.at_chart

namespace ColdStartV13.VisitStackAuxiliaryBPActualRootOriginal
open Filter Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientLocalEndpoint
open ColdStartV13.VisitCoefficientInitialNativeLag (Matches)
open ColdStartV13.VisitCoefficientInitialNativePrice (bareScore)
open ColdStartV13.VisitCoefficientInitialEndpoint (scoreN)
open ColdStartV13.VisitCoefficientMaterialAdjoint (residual)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitStackAuxiliaryCompactColumn (reduceAt)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep spareCompletion)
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

/-- The actual initial/root hatted covector at physical t=1/2, on
the same selected finite-p likelihood and original packed observed
chart. The exact compact rank-one read and the initial original
scalar residual squares are both attached before taking any mean. -/
theorem actual (C : Data d) (H : C.H=h+1)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (J : X→ℝ) (hJ : ContDiff ℝ 1 J)
    (ζ : Reduction C.p C.H) {p : ℝ} (hp : 10≤p)
    (g₁ g₂ : ℝ) (θ : X→X≃ᵐX) (hθ : Matches C (1/2) θ)
    (E : State d (M C.p h)≃State d (M C.p h))
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v) :
    let hA : Total C.p C.H+1=Total C.p (h+1)+1 := congrArg (fun j=>Total C.p j+1) H
    let s := sampleLength (1/16) g₁ g₂
    let ζ' : Reduction C.p (h+1) := H ▸ ζ
    let eqn := paddedRows_length C.p (h+1) (VisitStackAuxiliaryFullLabels.size C.p h) g₁ g₂
    let R := fun j=>reduceAt ζ' (j.cast eqn)
    let η : Fin (physicalCount C.p h+VisitStackAuxiliaryFullLabels.size C.p h)→ℝ :=
      fun j=>reduced (paddedCoeff C.p (h+1) (VisitStackAuxiliaryFullLabels.size C.p h) g₁ g₂) R (j.cast eqn.symm)
    let b := observedColumn (spareCompletion η) (Fin.last _) (precisionGain p)
    (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian (Joint X)) k →
    let β := precisionGain p
    let e := full β (retained C.p C.H ζ s)
    let I := select (p:=C.p) (h:=h)
    ∀ᵐ x ∂Λ.fst,∀ y : ArraySpace (Total C.p C.H+1) d,
      let y' : ArraySpace (Total C.p (h+1)+1) d := hA ▸ y
      ‖VisitStackAuxiliaryBPActualRootView.rootView C (1/2) E θ (rel J k b)
        (pack (E (x,keep I y')))‖^2=
        ∑ q : Bool×Fin d,(residual (Λ.condKernel x) β e
          (bareScore C (1/2) x q) (scoreN C (1/2) x q) y)^2 := by
  intro hA s ζ' eqn R η b hLaw β e I
  let e' : Fin (Total C.p (h+1)+1)→ℝ := hA ▸ e
  have hE : e'=full β (retained C.p (h+1) ζ' s) := by
    have aux {H₀ : ℕ} (H' : H₀=h+1) (ζ₀ : Reduction C.p H₀) :
        ((congrArg (fun j=>Total C.p j+1) H') ▸ full β (retained C.p H₀ ζ₀ s) :
          Fin (Total C.p (h+1)+1)→ℝ)=full β (retained C.p (h+1) (H' ▸ ζ₀) s) := by
      subst H₀
      rfl
    exact aux H ζ
  have hColumn : e' ∘ I=fun j=>β*b j := by
    rw [hE]
    exact VisitStackAuxiliaryCompactColumnPoint.actual C.p1 ζ' g₁ g₂ hp
  have hRead (y : ArraySpace (Total C.p (h+1)+1) d) :
      normalizedRead β e' y=(lift (d:=d) b).adjoint (keep I y) := by
    rw [hE]
    exact VisitStackAuxiliaryCoefficientKeepRead.actual C.p1 ζ' g₁ g₂ hp y
  have hRaw := VisitStackAuxiliaryBPNativeRawCovector.actual Λ J hJ hp b k hk hkP hLaw
  have hb : β≠0 := (precisionGain_bounds hp).1.ne'
  have hβ : β^2<1 := by
    change (Real.sqrt (p/(1+p)))^2<1
    have hd : 0<1+p := by linarith
    rw [Real.sq_sqrt (div_nonneg (by linarith) hd.le)]
    exact (div_lt_one₀ hd).2 (by linarith)
  filter_upwards [hRaw] with x hx
  intro y y'
  let K := (fderiv ℝ (rel J k b) (x,keep I y')).comp
    (ContinuousLinearMap.inr ℝ X (ArraySpace (M C.p h) d))
  have hK (v : ArraySpace (M C.p h) d) :
      K v=inner ℝ (lift (e' ∘ I) (z (Λ.condKernel x) β (normalizedRead β e' y'))) v := by
    change fderiv ℝ (rel J k b) (x,keep I y') (0,v)=_
    rw [hColumn,hRead y',←VisitStackAuxiliaryBPNativeRawCovector.normalized_lift hb b (keep I y')]
    exact hx (keep I y') v
  rw [VisitStackAuxiliaryBPActualRootView.at_chart]
  exact VisitStackAuxiliaryCompactCoefficientRoot.actual C H (by constructor <;> norm_num)
    θ hθ (Λ.condKernel x) hβ e x y K hK

end
end ColdStartV13.VisitStackAuxiliaryBPActualRootOriginal
#print axioms ColdStartV13.VisitStackAuxiliaryBPActualRootOriginal.actual
