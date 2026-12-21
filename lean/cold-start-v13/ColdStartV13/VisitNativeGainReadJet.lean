import ColdStartV13.VisitActualPositionSourceLaw
import ColdStartV13.VisitObservedPhaseDensityEnvelope
import Mathlib.Analysis.Calculus.ContDiff.WithLp
namespace ColdStartV13.VisitNativeGainReadJet
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitSpareRead
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitJointPhaseWhite
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
set_option maxHeartbeats 1000000

/-- All scalar columns of the literal observed gain have smooth germs in
the reductions, including the spare square roots, even at a closed-face
reduction point. Only the actual small mass at that point is required. -/
theorem observed_gain_jet {n : ℕ} (c : Fin n→ℝ) (hm : ∑ i, (c i)^2 ≤ 1/128)
    (ζ : P→Fin n→ℝ) (z : P) (hz : ∀ i, 0 ≤ ζ z i ∧ ζ z i ≤ 1)
    (hζ : ∀ i, ContDiffAt ℝ 2 (fun t => ζ t i) z)
    {p : ℝ} (hp : 10 ≤ p) (i : Fin (n+1)) :
    ContDiffAt ℝ 2 (fun t => observedColumn (spareCompletion (reduced c (ζ t)))
      (Fin.last n) (precisionGain p) i) z := by
  let η := fun t => reduced c (ζ t)
  let e := fun t => spareCompletion (η t)
  let j := Fin.last n
  let β := precisionGain p
  have hη : ∀ i, ContDiffAt ℝ 2 (fun t => η t i) z := fun i => (hζ i).mul contDiffAt_const
  let m := fun t => ∑ i, (η t i)^2
  have hmD : ContDiffAt ℝ 2 m z := ContDiffAt.sum (fun i _ => (hη i).pow 2)
  have hmass : m z ≤ 1/128 := (reduced_mass c (ζ z) (fun i => (hz i).1) (fun i => (hz i).2)).trans hm
  have hpos : 0 < 1-m z := by linarith
  have hlast (t : P) : e t j = √(1-m t) := Fin.snoc_last _ _
  have he : ∀ i, ContDiffAt ℝ 2 (fun t => e t i) z := by
    intro k
    induction k using Fin.lastCases with
    | last => simpa only [show (fun t => e t (Fin.last n)) = (fun t => √(1-m t)) from funext hlast] using
                (contDiffAt_const.sub hmD).sqrt hpos.ne'
    | cast k => simpa only [e,spareCompletion,Fin.snoc_castSucc] using hη k
  have hsp : 0 < e z j := hlast z ▸ Real.sqrt_pos.2 hpos
  have hsquare : (e z j)^2 = 1-m z := by rw [hlast,Real.sq_sqrt hpos.le]
  have hβ := precisionGain_bounds hp
  have hβpos : 0 < β := hβ.1
  have hβlo : 10/11 ≤ β^2 := hβ.2.1
  have hrad : 0 < β^2-(1-(e z j)^2) := by linarith
  have hnum : ContDiffAt ℝ 2 (fun t => √(β^2-(1-(e t j)^2))) z :=
    (contDiffAt_const.sub (contDiffAt_const.sub ((he j).pow 2))).sqrt hrad.ne'
  have hspare : ContDiffAt ℝ 2 (fun t => spareGain (e t) j β) z := hnum.div (he j) hsp.ne'
  change ContDiffAt ℝ 2 (fun t => (if i=j then spareGain (e t) j β*e t i else e t i)/β) z
  by_cases hi : i = j
  · simp only [hi, ↓reduceIte]
    exact (hspare.mul (he j)).div contDiffAt_const hβpos.ne'
  · simp only [hi, ↓reduceIte]
    exact (he i).div contDiffAt_const hβpos.ne'

/-- Joint C² gain/state read on the original physical-array space, on
a single permanent ambient Gaussian reference. -/
theorem actual_observed_read_jet {grid d : ℕ} (H nw : ℕ) (hgrid : 1 ≤ grid) (g₁ g₂ : ℝ)
    (ζ : P→Fin (paddedRows grid H nw g₁ g₂).length→ℝ) (z : P)
    (hz : ∀ i, 0 ≤ ζ z i ∧ ζ z i ≤ 1)
    (hζ : ∀ i, ContDiffAt ℝ 2 (fun t => ζ t i) z)
    {p : ℝ} (hp : 10 ≤ p)
    (X : P→Space d) (A : P→ArraySpace ((paddedRows grid H nw g₁ g₂).length+1) d)
    (hX : ContDiffAt ℝ 2 X z) (hA : ContDiffAt ℝ 2 A z) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let Q := fun t => lift (d:=d) (observedColumn (spareCompletion
      (reduced (paddedCoeff grid H nw g₁ g₂) (ζ t))) (Fin.last n) (precisionGain p))
    ContDiffAt ℝ 2 (fun t => WithLp.toLp 2 (X t,(Q t).adjoint (A t))) z := by
  intro n Q
  let c := paddedCoeff grid H nw g₁ g₂
  let b := fun t => observedColumn (spareCompletion (reduced c (ζ t))) (Fin.last n) (precisionGain p)
  have hc := paddedCoeff_mass grid H nw hgrid g₁ g₂
  have hV : ContDiffAt ℝ 2 (fun t => (Q t).adjoint (A t)) z := by
    apply (contDiffAt_piLp 2).2
    intro i
    change ContDiffAt ℝ 2 (fun t => (lift (b t)).adjoint (A t) i) z
    simp only [adjoint_apply_coord]
    apply ContDiffAt.sum
    intro j _
    exact (observed_gain_jet c hc ζ z hz hζ hp j).mul ((contDiffAt_piLp 2).1 hA (j,i))
  let W := (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).symm
  exact W.contDiff.contDiffAt.comp z (hX.prodMk hV)
end
end ColdStartV13.VisitNativeGainReadJet
#print axioms ColdStartV13.VisitNativeGainReadJet.actual_observed_read_jet