import ColdStartV13.VisitInitialEntropyCompactColumn
import ColdStartV13.VisitImpulseCompactConditionalSource

namespace ColdStartV13.VisitEdropInitialPairMarginal
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitSparePhysical ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitImpulseKeepLaw ColdStartV13.VisitImpulseTreeRestriction
open ColdStartV13.VisitImpulseCompactObservedRaw ColdStartV13.VisitInitialEntropyCompactColumn
open ColdStartV13.VisitImpulseCompactColumn ColdStartV13.VisitImpulseCompactPhysicalCoeff
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitActualTraceSlots
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitRankOneGaussian
noncomputable section
variable {p h d : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

def read {n : ℕ} (j : Fin n) (β : ℝ) (v : Fin n→ℝ) (y : ArraySpace n d) : X×X :=
  (readBlock j y,normalizedRead β v y)

private theorem cast_measurable_exact {n m : ℕ} (eqn : n=m) :
    Measurable (castArray (d:=d) eqn) := by
  subst m
  exact measurable_id

theorem read_measurable {n : ℕ} (j : Fin n) (β : ℝ) (v : Fin n→ℝ) :
    Measurable (read (d:=d) j β v) := by
  unfold read normalizedRead
  fun_prop

/-- The true same-law joint position-conditioned (root Z, observed
momentum V_β) read, rather than a test on one selected payoff.
The physical keep preserves both at every precision; this factors
any signed C* test through the fixed padded carrier without a density
or inverse selector depending on the random length coordinates. -/
theorem actual (hp : 1≤p) (μ : Measure X) [IsProbabilityMeasure μ]
    (g₁ g₂ : ℝ) {w : ℝ} (hw : 10≤w) :
    let β := precisionGain w
    let s := sampleLength (1/16) g₁ g₂
    let n := (paddedRows p (h+1) (Wn p h) g₁ g₂).length
    let a := paddedCoeff p (h+1) (Wn p h) g₁ g₂
    let b := observedColumn (spareCompletion a) (Fin.last n) β
    let v := full β (retained p (h+1) (ones (p:=p) (h:=h)) s)
    ((sourceRetainedJoint μ (axis β v) β).fst).map (read 0 β v) =
      ((sourceRetainedJoint μ (lift b) β).fst).map (fun y=>(readBlock 0 y,(lift b).adjoint y)) := by
  intro β s n a b v
  let K := select (p:=p) (h:=h)
  let j := slot (p:=p) (h:=h) none
  let eqn := paddedRows_length p (h+1) (Wn p h) g₁ g₂
  let cast := castArray (d:=d) (congrArg (·+1) eqn)
  let Y := ArraySpace (Total p (h+1)+1) d
  let ρ : Measure Y := (sourceRetainedJoint μ (axis β v) β).fst
  let σ := (sourceRetainedJoint μ (lift b) β).fst
  let R := read (d:=d) j β (v ∘ K)
  have hR := read_measurable (d:=d) j β (v ∘ K)
  have hK : Measurable (keep (d:=d) K) := (keep K).continuous.measurable
  have hC : Measurable cast := cast_measurable_exact (congrArg (·+1) eqn)
  have hKρ := VisitImpulseCompactConditionalSource.actual (d:=d) (h:=h) hp μ g₁ g₂ hw
  have hCσ := VisitImpulseCompactObservedRaw.cast_source (d:=d) (congrArg (·+1) eqn) μ b β
  change σ.map cast=(sourceRetainedJoint μ
    (lift (fun j=>b (j.cast (congrArg (·+1) eqn).symm))) β).fst at hCσ
  have hB : (fun j=>b (j.cast (congrArg (·+1) eqn).symm))=
      observedColumn (spareCompletion (fun j=>a (j.cast eqn.symm))) (Fin.last _) β :=
    VisitImpulseCompactObservedRaw.cast_observed eqn a β
  have hρσ : ρ.map (keep K)=σ.map cast := by
    rw [hCσ,hB]
    exact hKρ
  have hRK : R ∘ keep K=read 0 β v := by
    funext y
    have hkeep := VisitImpulseKeepLaw.read_keep (d:=d) K v
      (coeff_support (ones (p:=p) (h:=h)) s β)
    have hv : normalizedRead β (v ∘ K) (keep K y)=normalizedRead β v y := by
      change β⁻¹ • ((lift (v ∘ K)).adjoint (keep K y))=β⁻¹ • ((lift v).adjoint y)
      rw [hkeep,comp_apply]
    have h0 : readBlock j (keep K y)=readBlock 0 y := by
      change readBlock (slot (p:=p) (h:=h) none) (keep (select (p:=p) (h:=h)) y)=readBlock 0 y
      exact read_keep_root (p:=p) (h:=h) y
    change (readBlock j (keep K y),normalizedRead β (v ∘ K) (keep K y))=
      (readBlock 0 y,normalizedRead β v y)
    exact Prod.ext h0 hv
  have hRC : R ∘ cast=fun y=>(readBlock 0 y,(lift b).adjoint y) := by
    funext y
    have hj : j=(0:Fin (dim p h (Wn p h))) := Fin.ext rfl
    have h0 : readBlock j (cast y)=readBlock 0 y := by
      rw [hj]
      exact cast_root eqn y
    have hν : normalizedRead β (v ∘ K) (cast y)=(lift b).adjoint y :=
      normalized_actual (d:=d) (h:=h) hp g₁ g₂ hw y
    change (readBlock j (cast y),normalizedRead β (v ∘ K) (cast y))=
      (readBlock 0 y,(lift b).adjoint y)
    exact Prod.ext h0 hν
  change ρ.map (read 0 β v)=_
  rw [←hRK,←Measure.map_map hR hK,hρσ,Measure.map_map hR hC,hRC]

end
end ColdStartV13.VisitEdropInitialPairMarginal
#print axioms ColdStartV13.VisitEdropInitialPairMarginal.actual
