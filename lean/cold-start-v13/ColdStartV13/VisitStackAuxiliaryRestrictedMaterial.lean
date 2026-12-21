import ColdStartV13.VisitStackAuxiliaryBareGridPoint
import ColdStartV13.VisitStackAuxiliaryMaterialBill
import ColdStartV13.VisitStackAuxiliaryRestrictedBill
import ColdStartV13.VisitCoefficientLocalOmega

namespace ColdStartV13.VisitStackAuxiliaryRestrictedMaterial
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientBlockExtraction
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientScheduledMaterial ColdStartV13.VisitCoefficientFinitePricing
open ColdStartV13.VisitCoefficientInitialEndpoint ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitStackAuxiliaryWeightedN
open ColdStartV13.VisitStackAuxiliaryBareGeometry ColdStartV13.VisitScheduledPhysicalScore
open ColdStartV13.VisitScheduledInverseScore
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitCoefficientLocalBareBill ColdStartV13.VisitCoefficientLocalBareFrozenPrice
open ColdStartV13.VisitCoefficientLocalNativePrice ColdStartV13.VisitCoefficientLocalPolynomial
open ColdStartV13.VisitCoefficientQuietDirections ColdStartV13.VisitCoefficientLocalOmega
open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.VisitCoefficientOmegaPrice
open ColdStartV13.VisitLengthDensity ColdStartV13.VisitCoefficientOrderedCharge
open ColdStartV13.VisitCoefficientLocalEndpoint ColdStartV13.VisitPrecisionAverage
open ColdStartV13.ClockSurvivalTablePrice ColdStartV13.VisitCoefficientWeightedTable
open ColdStartV13.VisitStackAuxiliaryBareGridPoint ColdStartV13.VisitStackAuxiliaryRestrictedBill
open ColdStartV13.ComparisonTableTree
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

/-- The phasewise material estimate for actual normalized lag components.
The bare derivative and corrected inverse-divergence matrix both charge
the exact same conditional retained law; no independent fresh draw. -/
theorem material_price (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (x : X) (i : Root C.p) (a : Prefix C.p C.H)
    (ζ : Reduction C.p C.H) (τ : Icc (0:ℝ) 1) (μ : Measure X) [IsProbabilityMeasure μ]
    {s p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16)) (hp : 10≤p)
    (k : Option (Cube C.p)) (v₀ : Times) :
    let j := nodeSlot C i a
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let Tm := pairTimes v₀ k
    let β := gain p
    let e := full β (localRetained ζ j s τ)
    let h := tangent β (localRetained ζ j s τ) (localDirection ζ j s)
    let T := chart C.frame r x i.val l j
    let P := localP (d:=d) j
    let F := physicalN none r (fittedRows C.frame hr.1 hr.2 0 (pairWeights C.p r C.q C.L Tm))
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    ∀ (θ : X→B≃ᵐB) (_ : ∀ α b,θ α b=b+correction C.frame hr.1 hr.2 Tm α b),
      let B₀ := Bsrc C x r (pairG₁ C.q k) (pairG₂ C.q C.L k) i.val l j θ
      Priced law (fun y=>∑ k,(material μ β e h B₀ T P F k y)^2)
        (mulC C s p .lag*localSlice C t u μ x i a (atReduction ζ j τ) s p) := by
  intro j l r hr Tm β e h T P F law θ hθ B₀
  let c := bareP C*C.a*(2*s)^2
  let G := fun y=>localCharge C t u i a x y (z μ β (normalizedRead β e y))
  let R := localSlice C t u μ x i a (atReduction ζ j τ) s p
  have hc : 0≤c := mul_nonneg (mul_nonneg (sq_nonneg _) C.pars.1.le) (sq_nonneg _)
  have hpnt := VisitStackAuxiliaryBareGridPoint.actual C ht u x i a ζ τ μ hs hp k v₀ θ hθ
  have hBare : (∫⁻ y,ENNReal.ofReal (∑ k,(motion μ β e h B₀ k y)^2) ∂law)≤
      bareC C s * R := calc
    _ ≤ ∫⁻ y,ENNReal.ofReal (c*G y) ∂law :=
      lintegral_mono fun y=>ENNReal.ofReal_le_ofReal (hpnt y)
    _ = ENNReal.ofReal c*(∫⁻ y,ENNReal.ofReal (G y) ∂law) := by
      simp_rw [ENNReal.ofReal_mul hc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := mul_le_mul_right (local_energy_lintegral_restricted C ht u μ x i a ζ τ ⟨hs.1.le,hs.2⟩ hp) _
  have hB : ∀ k,ContDiff ℝ 1 (B₀ k) :=
    source C x hr.1 hr.2 (pair_disk C k) i.val l j Tm θ hθ
  have HH := VisitStackAuxiliaryMaterialBill.score C ht u μ x i a ζ τ hs hp Tm B₀ hB
  apply HH.mono
  have hh := add_le_add hBare
    (mul_le_mul_right (grid_le_slice C t u μ x i a (atReduction ζ j τ) s p)
      (ENNReal.ofReal (VisitCoefficientScaledPricing.scale (12*priceC C.q) C.a p (2*s))))
  exact (mul_le_mul_right hh 3).trans_eq (by dsimp only [R]; unfold mulC bareC; ring)

/-- Widen only after material is proved on its exact local Hessian slice. -/
theorem widen (C : Data d) (t s p : ℝ) (u : C.ClockChoice) (x : X) (i : Root C.p)
    (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (μ : Measure X) :
    mulC C s p .lag * localSlice C t u μ x i a ζ s p ≤
      mulC C s p .lag * billRows C t u μ x ζ s p :=
  mul_le_mul_right (le_weighted C t u μ x i a ζ s p) _
end
end ColdStartV13.VisitStackAuxiliaryRestrictedMaterial
#print axioms ColdStartV13.VisitStackAuxiliaryRestrictedMaterial.material_price
#print axioms ColdStartV13.VisitStackAuxiliaryRestrictedMaterial.widen
