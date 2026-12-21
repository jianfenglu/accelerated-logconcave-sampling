import ColdStartV13.VisitStackAuxiliaryFixedLengthColumn
import ColdStartV13.V0808GainGridCompactMark
import ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector
import ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw
import ColdStartV13.VisitCoefficientInitialEndpoint

namespace ColdStartV13.V0808GainGridWideMark
open Filter Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitCoefficientNativeTwoFields (Nrow)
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
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitScheduledPhysicalScore (physicalN)
open ColdStartV13.VisitStackAuxiliaryWeightedN (fittedRows)
open ColdStartV13.V0808GainGridBsrcAlign (Bsrc)
open ColdStartV13.VisitCoefficientQuietDirections (chart)
open ColdStartV13.VisitCoefficientBlockExtraction (localP)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (take observed wide_integral)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitLocalActualRayEnvelope (actualW actualG boxNode)
open ColdStartV13.VisitCoefficientInitialEndpoint (energyAt)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.VisitShift ColdStartV13.VisitProjectionWeights
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitScales
open scoped BigOperators ENNReal ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X

/-! Thin original-law wide read, avoiding quantitative grid and zero
baseline imports. `energy` is the literal coefficient phase formula.
An already selected Book mark is transported by its *pointwise* identity,
not by another draw or an alternate measurable equivalence. -/

def pairTimes {p : ℕ} (u : Times) : Option (Cube p)→Times
  | none=>u
  | some j=>boxNode j

def pairG₁ {p : ℕ} (q : ℝ) : Option (Cube p)→ℝ
  | none=>0
  | some j=>tAt p (q^2) j

def pairG₂ {p : ℕ} (q L : ℝ) : Option (Cube p)→ℝ
  | none=>0
  | some j=>θAt p (q^2) L j

theorem pair_disk (C : Data d) (k : Option (Cube C.p)) :
    (pairG₁ C.q k)^2+(pairG₂ C.q C.L k)^2<1 := by
  cases k with
  | none=>norm_num [pairG₁,pairG₂]
  | some j=>
    have h := (geometry (sq_pos_of_pos C.frame.q_pos) C.frame.q_ceil C.frame.L_floor j).radial_bounds
    have hS := scale_bounds (sq_pos_of_pos C.frame.q_pos) C.frame.q_ceil C.frame.L_floor j
    have hEq : (scale C.p (C.q^2) C.L j)^2=
        1-(tAt C.p (C.q^2) j)^2-(θAt C.p (C.q^2) C.L j)^2 := h.1
    change (tAt C.p (C.q^2) j)^2+(θAt C.p (C.q^2) C.L j)^2<1
    nlinarith only [hEq,sq_pos_of_pos hS.1]

def energy (C : Data d) (i : Root C.p) (a : Prefix C.p C.H)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (k : Option (Cube C.p)) (v₀ : Times) (θ : X→B≃ᵐB)
    (τ s : ℝ) (x : X) (p : ℝ) :=
  let j := nodeSlot C i a
  let l := List.ofFn a.2
  let r := radius C.q i.val l
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let β := gain p
  let F := physicalN none r (fittedRows C.frame hr.1 hr.2 0 (pairWeights C.p r C.q C.L (pairTimes v₀ k)))
  energyAt (Λ.condKernel x) β (full β (localRetained ζ j s τ))
    (Bsrc C x r (pairG₁ C.q k) (pairG₂ C.q C.L k) i.val l j θ)
    (Nrow (chart C.frame r x i.val l j) (localP (d:=d) j) F)

/-- Literal raw local mark at the selected signed cube/zero reference
read, using the same actual rank-one conditional score. The entering
point still comes from the original chronological raw chart. -/
def mark (C : Data d) (w : N C.p h) (g₀ h₀ g₁ g₂ : ℝ)
    (θ : X→B≃ᵐB) (raw : State d (M C.p h)→ℝ) (z : State d (M C.p h)) :=
  let T := draw g₀ h₀ (pack C.p h d z)
  let a := (centerRay C.frame g₀ h₀ w.val T,actualW w.val T,actualG g₀ h₀ w.val T)
  let p := (fderiv ℝ raw z).comp (ContinuousLinearMap.inr ℝ X (ArraySpace (M C.p h) d))
  V0808GainGridCompactMark.rowVec C (radius C.q w.val.2.1 (rayPath w.val))
    g₁ g₂ θ a (p.comp (V0808GainGridCompactMark.insertPair w))

theorem at_wide (C : Data d) (H : C.H=h+1) (w : N C.p h)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (J : X→ℝ) (hJ : ContDiff ℝ 1 J)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (g₀ h₀ : ℝ) (j₀ : Option (Cube C.p)) (v₀ : Times) (θ : X→B≃ᵐB)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian (Joint X)) k) :
    let hA : Total C.p C.H+1=Total C.p (h+1)+1 := congrArg (fun j=>Total C.p j+1) H
    let ζ' : Reduction C.p (h+1) := H ▸ ζ
    let b := column ζ' s p
    let i := root C w
    let a := branch C H w
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j := nodeSlot C i a
    let β := precisionGain p
    let e := full β (retained C.p C.H ζ s)
    let I := select (p:=C.p) (h:=h)
    let tm := pairTimes v₀ j₀
    let g₁ := pairG₁ C.q j₀
    let g₂ := pairG₂ C.q C.L j₀
    let F := physicalN none r (fittedRows C.frame hr.1 hr.2 0 (pairWeights C.p r C.q C.L tm))
    (∀ α v,θ α v=v+correction C.frame hr.1 hr.2 tm α v) →
    ∀ᵐ x ∂Λ.fst,∀ y : ArraySpace (Total C.p C.H+1) d,
      let y' : ArraySpace (Total C.p (h+1)+1) d := hA ▸ y
      let T := chart C.frame r x i.val l j
      ‖mark C w g₀ h₀ g₁ g₂ θ (rel J k b) (x,keep I y')‖^2=
        ∑ q : Option Bool×Fin d,(residual (Λ.condKernel x) β e
          (Bsrc C x r g₁ g₂ i.val l j θ q) (Nrow T (localP j) F q) y)^2 := by
  intro hA ζ' b i a l r hr j β e I tm g₁ g₂ F hθ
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
  have hβ : β≠0 := (precisionGain_bounds hp).1.ne'
  filter_upwards [hRaw] with x hx
  intro y y' T
  let K := (fderiv ℝ (rel J k b) (x,keep I y')).comp
    (ContinuousLinearMap.inr ℝ X (ArraySpace (M C.p h) d))
  have hK (v : ArraySpace (M C.p h) d) :
      K v=inner ℝ (lift (e' ∘ I) (z (Λ.condKernel x) β (normalizedRead β e' y'))) v := by
    change fderiv ℝ (rel J k b) (x,keep I y') (0,v)=_
    rw [hColumn,hRead y',←VisitStackAuxiliaryBPNativeRawCovector.normalized_lift hβ b (keep I y')]
    exact hx (keep I y') v
  exact V0808GainGridCompactMark.actual C H w tm (Λ.condKernel x) x ζ s hp
    g₀ h₀ g₁ g₂ (pair_disk C j₀) y θ K hθ hK

/-- A measurable Book mark already identified with the exact local
quadratic on the compact chart consumes the coefficient-one signed bank
under the same observed law. No independent measurability in p needed. -/
theorem at_length (C : Data d) (H : C.H=h+1) (w : N C.p h)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (J : X→ℝ) (hJ : ContDiff ℝ 1 J)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (g₀ h₀ : ℝ) (j₀ : Option (Cube C.p)) (v₀ : Times) (θ : X→B≃ᵐB)
    (E : State d (M C.p h)≃State d (M C.p h)) (hE : Measurable E)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian (Joint X)) k) (Z : State d (M C.p h)→ℝ≥0∞) (hZ : Measurable Z) :
    let i := root C w
    let a := branch C H w
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    (∀ α v,θ α v=v+correction C.frame hr.1 hr.2 (pairTimes v₀ j₀) α v) →
    let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
    (∀ raw,Z (E raw)=ENNReal.ofReal
      (‖mark C w g₀ h₀ (pairG₁ C.q j₀) (pairG₂ C.q C.L j₀) θ (rel J k b) raw‖^2)) →
    (∫⁻ y,Z y ∂observed Λ ζ s p H E)=∫⁻ x,energy C i a Λ ζ j₀ v₀ θ 1 s x p ∂Λ.fst := by
  intro i a hr hθ b hMk
  rw [wide_integral Λ ζ s p H E hE Z hZ]
  have he : localRetained ζ (nodeSlot C i a) s 1=retained C.p C.H ζ s := by
    funext q
    simp only [localRetained,one_mul,ite_self]
  simp only [energy,energyAt]
  rw [he]
  have hm := at_wide C H w Λ J hJ ζ hs hp g₀ h₀ j₀ v₀ θ k hk hkP hLaw hθ
  apply lintegral_congr_ae
  filter_upwards [hm] with x hx
  exact lintegral_congr (fun y=>(hMk (take H (x,y))).trans (congrArg ENNReal.ofReal (hx y)))


end
end ColdStartV13.V0808GainGridWideMark
