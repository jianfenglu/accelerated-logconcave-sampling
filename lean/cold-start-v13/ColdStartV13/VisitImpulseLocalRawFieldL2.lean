import ColdStartV13.VisitImpulseLocalRawFieldBaseL2
import ColdStartV13.VisitImpulseLocalRawMoments
import ColdStartV13.VisitImpulseLocalInputSquareTransfer
import ColdStartV13.VisitImpulseJointMatrix
import ColdStartV13.VisitImpulseLocalResidualRegularity
import ColdStartV13.VisitImpulseLocalSkewTest
import ColdStartV13.VisitImpulseNativeDeltaColumn
import ColdStartV13.VisitImpulseTestIntegrability

/-! Finiteness of the literal nonzero-score phase fields on the actual
native tape. All bounds here are qualitative; quantitative L² bills
are retained separately in the native Hessian and endpoint theorems. -/
namespace ColdStartV13.VisitImpulseLocalRawFieldL2
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientPhysicalChart
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitImpulseFullArrayPair ColdStartV13.VisitImpulseLocalSkewTest
open ColdStartV13.VisitImpulseLocalRawMoments ColdStartV13.VisitImpulseJointMatrix
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitImpulseNativeDeltaColumn
open ColdStartV13.VisitImpulseLocalResidualRegularity ColdStartV13.LocalResidualNodes
open scoped ENNReal NNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

open ColdStartV13.VisitImpulseLocalRawFieldBaseL2
export VisitImpulseLocalRawFieldBaseL2 (center_lip residual)

theorem canonical_cont (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) :
    Continuous (fun a:E×Z=>velocity C a.1 hr hr1 a.2) :=by
  let G:E×Z→E×E:=fun a=>(a.1,a.2.1)
  let M:E×Z→(E→L[ℝ]E):=fun a=>(1/2:ℝ) • matV C (G a).1 hr hr1 (G a).2
  let w₂:E×Z→E:=fun a=>a.2.2
  let U:E×E→E:=fun a=>(1/2:ℝ) • driftV C a.1 hr hr1 a.2
  have hG:Continuous G:=continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hM:Continuous M:=((VisitImpulseJointMatrix.smooth C hr hr1).continuous.comp hG).const_smul (1/2:ℝ)
  have hw₂:Continuous w₂:=continuous_snd.comp continuous_snd
  have hU:Continuous U:=VisitImpulseLocalInputSquareTransfer.vg_cont C hr hr1
  have h₁:Continuous (fun a:E×Z=>M a (w₂ a)):=hM.clm_apply hw₂
  have h₂:Continuous (U ∘ G):=hU.comp hG
  exact h₁.prodMk h₂

theorem gaussian_read {A:Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] {ρ:Measure A} [IsFiniteMeasure ρ]
    (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (q:A→E×Z) (hq:Continuous q)
    (hW:MemLp (fun y=> (q y).2) 2 ρ) :
    MemLp (fun y=>velocity C (q y).1 hr hr1 (q y).2) 2 ρ :=by
  let b:=endpoint (C.q^2)
  let P:=VisitFreshPhysicalSkewCaps.fieldPrice d C.a r b (1/2)
  let F₀:E×Z→Z:=fun a=>velocity C a.1 hr hr1 a.2
  let F:A→Z:=F₀ ∘ q
  have hF₀:Continuous F₀:=canonical_cont C hr hr1
  have hF:Continuous F:=hF₀.comp hq
  have hP:0≤P:=by
    have h0:=VisitImpulseJointMatrix.growth C hr hr1 (0:E) (0:Z)
    simpa only [norm_zero,add_zero,mul_one] using (norm_nonneg _).trans h0
  exact linear_growth_memLp hF.aestronglyMeasurable hW hP
    (fun y=>VisitImpulseJointMatrix.growth C hr hr1 (q y).1 (q y).2)

theorem corrected_read {A:Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] {ρ:Measure A} [IsFiniteMeasure ρ]
    (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (q:A→E×Z) (hq:Continuous q)
    (hW:MemLp (fun y=> (q y).2) 2 ρ) (S:A→E) (hS:MemLp S 2 ρ) (hCont:Continuous S) :
    MemLp (fun y=>velocity C (q y).1 hr hr1 (q y).2-
      skewScore C hr hr1 (q y).1 (q y).2 (S y)) 2 ρ :=by
  let b:=endpoint (C.q^2)
  let P:=Real.exp (C.a*r^2*b)*(r*C.a*b)
  let J:E×Z→E×E:=fun a=>(a.1,a.2.1)
  let M₀:E×E→(E→L[ℝ]E):=fun a=>matV C a.1 hr hr1 a.2
  let M:A→(E→L[ℝ]E):=M₀ ∘ (J ∘ q)
  have hJ:Continuous J:=continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hM₀:Continuous M₀:=(VisitImpulseJointMatrix.smooth C hr hr1).continuous
  have hM:Continuous M:=hM₀.comp (hJ.comp hq)
  have hP:0≤P:=(norm_nonneg _).trans (VisitImpulseJointMatrix.bounded C hr hr1 (0:E) 0)
  have hMV:MemLp (fun y=>M y (S y)) 2 ρ:=
    VisitImpulseTestIntegrability.bounded_apply hS hP
      (fun y=>VisitImpulseJointMatrix.bounded C hr hr1 (q y).1 (q y).2.1)
      ((hM.clm_apply hCont).aestronglyMeasurable)
  let addZero:=ContinuousLinearMap.inl ℝ E E
  have hCorr:MemLp (fun y=>skewScore C hr hr1 (q y).1 (q y).2 (S y)) 2 ρ:=
    addZero.comp_memLp' (hMV.const_smul (1/2:ℝ))
  exact (gaussian_read C hr hr1 q hq hW).sub hCorr

theorem gaussian_current (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E)
    (i:Clock C.p) (l:List (Clock C.p)) (j:Fin (size C.p C.H))
    (ρ:Measure (Tape C)) [IsFiniteMeasure ρ] (hρ:MemLp (id:Tape C→Tape C) 2 ρ) :
    MemLp (fun y=>velocity C (center C.frame x i l y) hr hr1 (VisitImpulseFullArrayPair.pair j y)) 2 ρ :=by
  let J:Tape C→L[ℝ]Z:=pairLin j
  let q:Tape C→E×Z:=fun y=>(center C.frame x i l y,J y)
  exact gaussian_read C hr hr1 q ((center_cont C.frame x i l).prodMk J.continuous) (J.comp_memLp' hρ)

theorem corrected_current (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E)
    (i:Clock C.p) (l:List (Clock C.p)) (j:Fin (size C.p C.H))
    (ρ:Measure (Tape C)) [IsFiniteMeasure ρ] (hρ:MemLp (id:Tape C→Tape C) 2 ρ)
    (S:Tape C→E) (hS:MemLp S 2 ρ) (hCont:Continuous S) :
    let xc:=center (H:=C.H) C.frame x i l
    let w:=VisitImpulseFullArrayPair.pair (d:=d) j
    MemLp (fun y=>velocity C (xc y) hr hr1 (w y)-
      skewScore C hr hr1 (xc y) (w y) (S y)) 2 ρ :=by
  intro xc w
  let J:Tape C→L[ℝ]Z:=pairLin j
  let q:Tape C→E×Z:=fun y=>(xc y,J y)
  exact corrected_read C hr hr1 q ((center_cont C.frame x i l).prodMk J.continuous)
    (J.comp_memLp' hρ) S hS hCont

end
end ColdStartV13.VisitImpulseLocalRawFieldL2
#print axioms ColdStartV13.VisitImpulseLocalRawFieldL2.canonical_cont
#print axioms ColdStartV13.VisitImpulseLocalRawFieldL2.gaussian_read
#print axioms ColdStartV13.VisitImpulseLocalRawFieldL2.corrected_read
#print axioms ColdStartV13.VisitImpulseLocalRawFieldL2.gaussian_current
#print axioms ColdStartV13.VisitImpulseLocalRawFieldL2.corrected_current
