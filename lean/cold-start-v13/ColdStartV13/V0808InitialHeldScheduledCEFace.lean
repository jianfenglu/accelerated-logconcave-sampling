import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialActualHighHeldIntegrable
import ColdStartV13.V0808MixedHeldCanonicalToFace
import ColdStartV13.V0808GainOldEntropy

/-! The ambient held score is integrable on the high face of the exact
original root-only schedule. Typed inputs keep the ambient dimension,
chart and laws fixed throughout the bridge. -/
namespace ColdStartV13.V0808InitialHeldScheduledCEFace
open Set Filter Finset MeasureTheory ProbabilityTheory WithLp InformationTheory
open scoped ENNReal Gradient MeasureTheory ProbabilityTheory BigOperators
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitSparePhysical (basis precisionGain observedColumn)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff paddedCoeff_mass)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced reduced_mass)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitFullArrayChart (replaceRow)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitMomentumRegression (absoluteGain physical_noise_lower)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential gibbs_probability scaled_integrable gibbs_integrable_of_mode)
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.HeatEndpoint (isProbabilityMeasure_heatLaw)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.RetainedWarmLikelihood (ell)
open ColdStartV13.V0808OldBracketL1 (likelihood)
open ColdStartV13.V0808InitialHeldSideHaar (face)
open ColdStartV13.V0808InitialCanonicalUpperContinuous (row)
open ColdStartV13.V0808InitialHeldUnitRows (unitSpare)
open ColdStartV13.V0808InitialHeldSideFactor (swapSpare)
open ColdStartV13.V0808InitialFixedArrayPosition (held)
open ColdStartV13.V0808InitialHEBRootProduct (rootOnly)
open ColdStartV13.V0808InitialUnitInputEnvelope (unitInput)
open ColdStartV13.V0808InitialHeldScheduledUpper (NativeFactor)
open ColdStartV13.V0808MixedHeldCanonicalToFace (heatRef)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized sideMass)
open ColdStartV13.V0808MixedHeldNormalizedSideLaw (sideLaw)
open ColdStartV13.V0808MixedHeldNormalizedPosteriorScore (U)
open ColdStartV13.V0808MixedHeldOriginalCondExp (lowRead)
noncomputable section

/-- Only the original scheduled inputs. No regularity or probability
obligation is stored as an additional assumption. -/
structure Inputs (d : ℕ) where
  C : Data d
  depth : ℕ
  ξ : ℝ
  hist : ℕ→ℝ×ℝ
  step : ℕ
  H : ℕ
  nw : ℕ
  time : ℕ
  g₁ : ℝ
  g₂ : ℝ
  paths : Fin nw→List (Edge C.p)

namespace Inputs

abbrev count {d : ℕ} (D : Inputs d) : ℕ :=
  (paddedRows D.C.p D.H D.nw D.g₁ D.g₂).length

abbrev Ambient {d : ℕ} (D : Inputs d) : Type := State d (D.count+1)
abbrev Erased {d : ℕ} (D : Inputs d) : Type := ArraySpace (D.count+1) d

abbrev root {d : ℕ} (D : Inputs d) : Fin (D.count+1) := 0
abbrev spare {d : ℕ} (D : Inputs d) : Fin (D.count+1) := Fin.last D.count
abbrev reduction {d : ℕ} (D : Inputs d) : Fin D.count→ℝ := rootOnly

def rootMap {d : ℕ} (D : Inputs d) : Space d→L[ℝ]D.Erased :=
  lift (d:=d) (basis D.root)

def retainedColumn {d : ℕ} (D : Inputs d) : Fin D.count→ℝ :=
  reduced (paddedCoeff D.C.p D.H D.nw D.g₁ D.g₂) D.reduction

def retainedMass {d : ℕ} (D : Inputs d) : ℝ :=
  ∑ k : Fin D.count,(D.retainedColumn k)^2

def reference {d : ℕ} (D : Inputs d) : Measure (Space d) :=
  gibbs (scaledPotential D.C.U D.C.a)

theorem reference_probability {d : ℕ} (D : Inputs d) :
    IsProbabilityMeasure D.reference :=
  gibbs_probability (scaled_integrable D.C.pars.1 (gibbs_integrable_of_mode
    (inv_pos.mpr (zero_lt_one.trans_le D.C.hk)) D.C.hsc D.C.hU.continuous D.C.x₀ D.C.hmode))

theorem reduction_bounds {d : ℕ} (D : Inputs d) (k : Fin D.count) :
    0≤D.reduction k ∧ D.reduction k≤1 := by
  change 0≤rootOnly k ∧ rootOnly k≤1
  unfold rootOnly
  split_ifs <;> norm_num

def Chart {d : ℕ} (D : Inputs d) (t : ℝ) (E : D.Ambient≃D.Ambient) : Prop :=
  ∀ y : D.Ambient,E y=replaceRow D.rootMap
    (fun x z=>initialMomentumAt D.C.frame D.C.p1 ((2*t,x),z)) y

def fullLaw {d : ℕ} (D : Inputs d) (E : D.Ambient≃D.Ambient) (p : ℝ) :
    Measure D.Ambient :=
  (rawLaw D.C.frame D.depth D.ξ D.hist D.step D.H D.nw D.time D.g₁ D.g₂ D.paths D.reduction p).map E

def unitLaw {d : ℕ} (D : Inputs d) (E : D.Ambient≃D.Ambient) :
    Measure D.Ambient :=
  (unitInput D.C.frame D.depth D.ξ D.hist D.step D.H D.nw D.time D.g₁ D.g₂ D.paths D.reduction).map E

abbrev Factor {d : ℕ} (D : Inputs d) (E : D.Ambient≃D.Ambient) (p : ℝ) : Type :=
  NativeFactor D.spare (absoluteGain D.retainedMass p) (D.unitLaw E) (D.fullLaw E p)

def heatField {d : ℕ} (D : Inputs d) (t : ℝ) : D.Erased→Space d→ℝ :=
  heatRef D.reference (1-t^2) t D.rootMap

def highFaceMark {d : ℕ} (D : Inputs d) (t : ℝ) (f : D.Ambient→ℝ) :
    D.Erased×(Space d×Space d)→Space d :=
  fun q=>U (normalized D.spare f q.1) (D.heatField t q.1) q.2.1 q.2.2

end Inputs

/-- The same original native factor supplies the full density, positive
side mass, and the conditional unit density. -/
theorem face_integrable {d : ℕ} (D : Inputs d) (hξ : 0<D.ξ)
    (hpaths : Function.Injective D.paths) {t v : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (hv : 10≤v)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (rv : D.Factor E v) :
    Integrable (D.highFaceMark t rv.fullDensity) ((D.fullLaw E v).map (face D.spare)) := by
  let C := D.C
  let n := D.count
  let ζ := D.reduction
  let M := D.Ambient
  let i := D.root
  let j := D.spare
  let R := D.rootMap
  let η := D.retainedColumn
  let c := D.retainedMass
  let P := D.reference
  let Γ := D.fullLaw E
  let Γ₁ := D.unitLaw E
  let : IsProbabilityMeasure P := D.reference_probability
  let ν := heatLaw P 1
  let : IsProbabilityMeasure ν := isProbabilityMeasure_heatLaw P 1
  have hKL : klDiv (phaseLaw C.frame D.depth D.ξ D.hist (D.step+1)) (ν.prod (stdGaussian (Space d)))≠⊤ :=
    V0808GainOldEntropy.actual C.frame D.depth hξ D.hist D.step P
  have hn : 0<n := by simp [n,Inputs.count,paddedRows]
  have hij : i≠j := fun h=>Nat.ne_of_lt hn (congrArg Fin.val h)
  have hC₀ : 0≤c := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hC₁ : c≤1/128 :=
    (reduced_mass _ ζ (fun a=>(D.reduction_bounds a).1) (fun a=>(D.reduction_bounds a).2)).trans
      (paddedCoeff_mass C.p D.H D.nw C.p1 D.g₁ D.g₂)
  have hβ : (absoluteGain c v)^2<1 := by
    have hN := physical_noise_lower hC₀ hC₁ hv
    change 1/(2*v)≤1-(absoluteGain c v)^2 at hN
    have hv₀ : 0<v := (show (0:ℝ)<10 by norm_num).trans_le hv
    have hv₁ : 0<1/(2*v) := by positivity
    linarith only [hN,hv₁]
  have hr : 0<1-t^2 := by
    nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  let k := likelihood C D.depth D.ξ D.hist D.step v
  have hKData : ContDiff ℝ 2 k ∧ (∀ y,0<k y) ∧
      (momentumObservedLaw (phaseLaw C.frame D.depth D.ξ D.hist (D.step+1))
        (precisionGain v) (Real.sqrt (1-(precisionGain v)^2))).map (WithLp.toLp 2)=
        densityLaw (stdGaussian (Joint (Space d))) k :=
    (V0808CanonicalOldLikelihood.actual C.frame D.depth hξ D.hist D.step).2 v hv
  obtain ⟨hk,hkP,hK⟩ := hKData
  obtain ⟨_,_,_,_,_,_,_,_,_,hE,hI⟩ := V0808InitialPositionSelectedChart.actual C ht i E he
  let b := observedColumn (spareCompletion η) j (precisionGain v)
  let f : M→ℝ := obs E (raw k b)
  have hf : rv.fullDensity=f :=
    V0808InitialHeldChosenDensity.actual C.frame D.depth hξ D.hist D.step D.H D.nw D.time C.p1
      D.g₁ D.g₂ D.paths hpaths ζ (fun a=>(D.reduction_bounds a).1) (fun a=>(D.reduction_bounds a).2)
      hv k hk hkP hK E hE hI rv.fullDensity rv.fullSmooth.continuous rv.fullPos rv.fullLaw
  let B := fun y : M=>sideMass j rv.fullDensity (face j y).1
  have hB : ∀ᵐ y ∂(Γ v),0<B y := ae_of_all _ (fun y=>rv.sideMassPos (face j y).1)
  let AHigh := fun y : M=>gradient
    (held P (1-t^2) (t • R.adjoint) f y.2 (readBlock j y.2) (B y)) y.1
  have hAHigh : Integrable AHigh (Γ v) :=
    (V0808InitialActualHighHeldIntegrable.actual C D.depth hξ D.hist D.step D.H D.nw D.time
      D.g₁ D.g₂ D.paths hpaths ν hKL ht hv k hk hkP hK E he B hB).2
  let κ := fun a : D.Erased=>Kernel.sectR (swapSpare (unitSpare j rv.unitDensity)) a
  let J := D.heatField t
  let A₀ := fun (a : D.Erased) (x : Space d)=>
    Real.log (row j a rv.unitDensity x/sideMass j rv.unitDensity a)+J a x
  let HHigh := fun y : M=>gradient
    (fun x=>A₀ (face j y).1 x+ell (κ (face j y).1 x) (absoluteGain c v) (readBlock j y.2)) y.1
  have hNative := V0808InitialHeldScheduledUpper.native_gradient P hr i j hij t hβ Γ₁ (Γ v) rv
  have hSame : HHigh=ᵐ[Γ v] AHigh := by
    filter_upwards [hNative] with y hy
    let g := fun f₀ : M→ℝ=>gradient
      (held P (1-t^2) (t • R.adjoint) f₀ y.2 (readBlock j y.2) (B y)) y.1
    have hy' : HHigh y=g rv.fullDensity := hy
    exact hy'.trans (congrArg g hf)
  have hHHigh : Integrable HHigh (Γ v) := hAHigh.congr hSame.symm
  exact V0808MixedHeldCanonicalToFace.transport_native_integrable P hr i j hij t hβ Γ₁ (Γ v) rv hHHigh
end
end ColdStartV13.V0808InitialHeldScheduledCEFace
#assert_standard_axioms ColdStartV13.V0808InitialHeldScheduledCEFace.face_integrable
#print axioms ColdStartV13.V0808InitialHeldScheduledCEFace.face_integrable
