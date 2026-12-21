import ColdStartV13.VisitStackAuxiliaryFixedLengthColumn
import ColdStartV13.VisitStackAuxiliaryBPActualLocalRawPull
import ColdStartV13.VisitStackAuxiliaryBPActualRootOriginalBundle

namespace ColdStartV13.VisitStackAuxiliaryFixedLengthLocalMark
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
open ColdStartV13.VisitSubarrayCoordinates (keep spareCompletion)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitTerminalActualUpperLaw (pack)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open scoped BigOperators ENNReal ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X

/-- The actual local coefficient-one mark at each original deterministic
survival length. The two Gaussian serialization coordinates do not
replace the coefficient length s. -/
theorem actual (C : Data d) (H : C.H=h+1) (w : N C.p h) (u : C.ClockChoice)
    (term : Bool) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (J : X→ℝ) (hJ : ContDiff ℝ 1 J)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (g₁ g₂ : ℝ) (θ : X→B≃ᵐB)
    (E : State d (M C.p h)≃State d (M C.p h))
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v) :
    let hA : Total C.p C.H+1=Total C.p (h+1)+1 := congrArg (fun j=>Total C.p j+1) H
    let ζ' : Reduction C.p (h+1) := H ▸ ζ
    let b := column ζ' s p
    (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian (Joint X)) k →
    let i := root C w
    let a := branch C H w
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    let β := precisionGain p
    let e := full β (retained C.p C.H ζ s)
    let I := select (p:=C.p) (h:=h)
    Matches C hr.1 hr.2 term (u i a) θ →
    ∀ᵐ x ∂Λ.fst,∀ y : ArraySpace (Total C.p C.H+1) d,
      let y' : ArraySpace (Total C.p (h+1)+1) d := hA ▸ y
      ‖VisitStackAuxiliaryBPActualRowView.localView C w g₁ g₂ E θ term (rel J k b)
        (pack (E (x,keep I y')))‖^2=
        ∑ q : Option Bool×Fin d,(residual (Λ.condKernel x) β e
          (nativeBare C u i a term .lag x q) (localN C u x i a term .lag q) y)^2 := by
  intro hA ζ' b hLaw i a hr β e I hθ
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
    exact (VisitStackAuxiliaryFixedLengthColumn.actual (d:=d) C.p1 ζ' hs hp).1
  have hRead (y : ArraySpace (Total C.p (h+1)+1) d) :
      normalizedRead β e' y=(lift (d:=d) b).adjoint (keep I y) := by
    rw [hE]
    exact (VisitStackAuxiliaryFixedLengthColumn.actual (d:=d) C.p1 ζ' hs hp).2.1 y
  exact VisitStackAuxiliaryBPActualLocalRawPull.actual C H w u term Λ J hJ ζ s hp
    g₁ g₂ θ E b k hk hkP hLaw hθ hColumn hRead

end
end ColdStartV13.VisitStackAuxiliaryFixedLengthLocalMark
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthLocalMark.actual

namespace ColdStartV13.VisitStackAuxiliaryFixedLengthRootMark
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
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep spareCompletion)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitTerminalActualUpperLaw (pack)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open scoped BigOperators ENNReal ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X

/-- The actual original root hat at every deterministic survival length
and every admissible root clock, on the same compact score and chart. -/
theorem actual (C : Data d) (H : C.H=h+1)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (J : X→ℝ) (hJ : ContDiff ℝ 1 J)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (θ : X→X≃ᵐX) (hθ : Matches C t θ)
    (E : State d (M C.p h)≃State d (M C.p h))
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v) :
    let hA : Total C.p C.H+1=Total C.p (h+1)+1 := congrArg (fun j=>Total C.p j+1) H
    let ζ' : Reduction C.p (h+1) := H ▸ ζ
    let b := column ζ' s p
    (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian (Joint X)) k →
    let β := precisionGain p
    let e := full β (retained C.p C.H ζ s)
    let I := select (p:=C.p) (h:=h)
    ∀ᵐ x ∂Λ.fst,∀ y : ArraySpace (Total C.p C.H+1) d,
      let y' : ArraySpace (Total C.p (h+1)+1) d := hA ▸ y
      ‖VisitStackAuxiliaryBPActualRootView.rootView C t E θ (rel J k b)
        (pack (E (x,keep I y')))‖^2=
        ∑ q : Bool×Fin d,(residual (Λ.condKernel x) β e
          (bareScore C t x q) (scoreN C t x q) y)^2 := by
  intro hA ζ' b hLaw β e I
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
    exact (VisitStackAuxiliaryFixedLengthColumn.actual (d:=d) C.p1 ζ' hs hp).1
  have hRead (y : ArraySpace (Total C.p (h+1)+1) d) :
      normalizedRead β e' y=(lift (d:=d) b).adjoint (keep I y) := by
    rw [hE]
    exact (VisitStackAuxiliaryFixedLengthColumn.actual (d:=d) C.p1 ζ' hs hp).2.1 y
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
  exact VisitStackAuxiliaryCompactCoefficientRoot.actual C H ht
    θ hθ (Λ.condKernel x) hβ e x y K hK

end
end ColdStartV13.VisitStackAuxiliaryFixedLengthRootMark
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthRootMark.actual
