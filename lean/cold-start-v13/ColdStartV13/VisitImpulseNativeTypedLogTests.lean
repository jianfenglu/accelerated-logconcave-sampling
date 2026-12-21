import ColdStartV13.VisitImpulseNativeTypedLogPort
import ColdStartV13.VisitImpulseNativeCutoffProducts
import ColdStartV13.VisitImpulseNativeSkewL2
import ColdStartV13.VisitImpulseNativeCutoffEntry

namespace ColdStartV13.VisitImpulseNativeTypedLogTests
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitImpulseNativeRawRate ColdStartV13.VisitImpulseNativeDeltaCurrent
open ColdStartV13.VisitImpulseNativeSignedAlgebra ColdStartV13.VisitImpulseNativeCutoffProducts
open ColdStartV13.VisitImpulseNativeNonzeroAdjoint ColdStartV13.VisitImpulseNativeTypedCovector
open ColdStartV13.VisitImpulseNativeTypedLogPort
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X × X

private theorem add_covectors {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    {L : Measure Y} (P H : Y → E)
    (hP : MemLp P 2 L) (hH : MemLp H 2 L) : MemLp (P + H) 2 L :=
  MemLp.add hP hH

/-- Only the two genuinely supported rate products are packaged here.
The ordinary vector remains the original V with its native L² proof;
the corrected skew field is derived from the original conditional KL. -/
theorem rate_products (C : Data d) (u : C.ClockChoice) (Λ : Measure (X × X)) [IsProbabilityMeasure Λ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    {s w : ℝ} (hs : s ∈ Icc (0 : ℝ) (1/16)) (hw : 10 ≤ w)
    (hKL : klDiv (Λ.condKernel x) (stdGaussian X) ≠ ⊤)
    (hFin : VisitCoefficientLocalEndpoint.energy C u i a false .lag Λ ζ 1 s x w ≠ ⊤) :
    let l := List.ofFn a.2
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j := nodeSlot C i a
    let μ := Λ.condKernel x
    let L := law C μ ζ s w
    let Q : B →L[ℝ] Raw C := putPair j
    let φ := loss C u μ x i a ζ s w
    let V : Raw C → B := v C hr.1 hr.2 (u i a) x i.val l j
    let S : Raw C → B := skewPair C hr.1 hr.2 x i.val l j μ (gain w) ζ s
    MemLp V 2 L →
      Integrable (fun y => fderiv ℝ φ y (Q (V y - S y))) L ∧
      Integrable (fun y => fderiv ℝ φ y (Q (S y))) L := by
  intro l hr j μ L Q φ V S hV
  let P : Raw C → Cov d := input C μ ζ s w j
  let H : Raw C → Cov d := lag C u μ x i a ζ s w
  let A : Raw C → Cov d := P + H
  let J : Raw C → (B →L[ℝ] B) := jac C u x i a
  have hP : MemLp P 2 L := input_L2 C μ hKL ζ (s:=s) (w:=w) hs hw j
  have hH : MemLp H 2 L := lag_L2 C u Λ x i a ζ (s:=s) (w:=w) hw hFin
  have hA : MemLp A 2 L := add_covectors P H hP hH
  have hS : MemLp S 2 L := VisitImpulseNativeSkewL2.actual C hr.1 hr.2 x i.val l j μ hKL ζ hs hw
  have hφ : ContDiff ℝ 1 φ := loss_smooth C u μ x i a ζ s hw
  exact tested (L:=L) Q φ hφ A hA J (by norm_num : (0 : ℝ) ≤ 2)
    (jac_le C u x i a) (derivative C u μ x i a ζ s hw) V S hV hS

/-- A single actual skew-matrix entry requires no ordinary or skew
velocity premise. It uses the same conditional lag row and the exact
physical inlet of the genuine cutoff derivative. -/
theorem entry_product (C : Data d) (u : C.ClockChoice) (Λ : Measure (X × X)) [IsProbabilityMeasure Λ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    {s w : ℝ} (hs : s ∈ Icc (0 : ℝ) (1/16)) (hw : 10 ≤ w)
    (hKL : klDiv (Λ.condKernel x) (stdGaussian X) ≠ ⊤)
    (hFin : VisitCoefficientLocalEndpoint.energy C u i a false .lag Λ ζ 1 s x w ≠ ⊤)
    (b c : Bool × Fin d) :
    let l := List.ofFn a.2
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j := nodeSlot C i a
    let μ := Λ.condKernel x
    let L := law C μ ζ s w
    let φ := loss C u μ x i a ζ s w
    let k : Raw C → ℝ := VisitImpulseFullArrayCurrent.field C hr.1 hr.2 x i.val l j b c
    Integrable (fun y => fderiv ℝ φ y (VisitImpulseFullArrayCurrent.basis C j b) * k y) L := by
  intro l hr j μ L φ k
  let Q : B →L[ℝ] Raw C := putPair j
  let P : Raw C → Cov d := input C μ ζ s w j
  let H : Raw C → Cov d := lag C u μ x i a ζ s w
  let A : Raw C → Cov d := P + H
  let J : Raw C → (B →L[ℝ] B) := jac C u x i a
  have hP : MemLp P 2 L := input_L2 C μ hKL ζ (s:=s) (w:=w) hs hw j
  have hH : MemLp H 2 L := lag_L2 C u Λ x i a ζ (s:=s) (w:=w) hw hFin
  have hA : MemLp A 2 L := add_covectors P H hP hH
  have hφ : ContDiff ℝ 1 φ := loss_smooth C u μ x i a ζ s hw
  let β := gain w
  let e := full β (retained C.p C.H ζ s)
  let : IsProbabilityMeasure L := VisitImpulseLocalRawMoments.probability μ β e
  have hk : AEStronglyMeasurable k L :=
    (VisitImpulseFullArrayCurrent.smooth C hr.1 hr.2 x i.val l j b c).continuous.aestronglyMeasurable
  obtain ⟨K,_hK,hB⟩ := VisitImpulseNativeCutoffEntry.entries C hr.1 hr.2 x i.val l j b c
  have hK (y : Raw C) : ‖k y‖ ≤ K := hB y
  have hBasis : Q (pairBasis b) = VisitImpulseFullArrayCurrent.basis C j b := by
    exact congrArg (fun m : B →L[ℝ] Raw C => m (pairBasis b))
      (VisitImpulseNativeDeltaFibre.put_eq (d:=d) j)
  have hI := cutoff_entry (L:=L) Q φ hφ A hA J (by norm_num : (0 : ℝ) ≤ 2)
    (jac_le C u x i a) (derivative C u μ x i a ζ s hw) (pairBasis b) k hk hK
  exact hBasis ▸ hI

end
end ColdStartV13.VisitImpulseNativeTypedLogTests
#print axioms ColdStartV13.VisitImpulseNativeTypedLogTests.rate_products
#print axioms ColdStartV13.VisitImpulseNativeTypedLogTests.entry_product
