import ColdStartV13.VisitDependencyMaximum
import ColdStartV13.VisitActualTerminalMaximum

/-! Apply the verified terminal absorption once to the exact finite
auxiliary dependency family of the source decoder. -/
namespace ColdStartV13.VisitDependencyAbsorption

open MeasureTheory
open ColdStartV13.VisitCanonicalAuxiliary ColdStartV13.VisitDependencyFamily
open ColdStartV13.VisitDependencyMaximum ColdStartV13.VisitActualTerminalMaximum
open ColdStartV13.VisitCreatorScopeBudget ColdStartV13.VisitRMS

noncomputable section
variable {A K s d k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Parameters A K s d}

def auxiliaryLeaf (v : Node P k Ω) (i : AuxIndex (trueGrad P) v) : Leaf P Ω :=
  let t := auxNode (trueGrad P) v i
  ⟨t.n,t.cfg,t.live,t.depth,t.auxStates i.2⟩

/-- The verified manuscript terminal absorption on precisely the
gradient leaves that really execute, not all possible configurations.
Creator budgets and canonical second moments are the only inputs from
the still separate per-node analysis. -/
theorem absorb_actual_dependency_maximum (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Node P k Ω) [Nonempty (AuxIndex (trueGrad P) v)]
    (hMode : ∀ x, P.prior.U 0≤P.prior.U x)
    {CQ CF M : ℝ} (hCQ : 0≤CQ) (hCF : 0≤CF) (hM : 1≤M)
    (hCenter : ∀ i, let t := auxiliaryLeaf v i;
      MemLp (fun ω => (t.states ω).comparison.1) 2 μ ∧
      rms μ (fun ω => (t.states ω).comparison.1)+
        2*√(Module.finrank ℝ (VisitArrayConditioning.Space d):ℝ) ≤ CF*M)
    (hForce : ∀ i j, let t := auxiliaryLeaf v i;
      MemLp (fun ω => scopeQ P (t.states ω) j) 2 μ ∧
      rms μ (fun ω => scopeQ P (t.states ω) j)≤CQ*M)
    (hBudget : ∀ i, let t := auxiliaryLeaf v i;
      Budget μ P t.n 0 t.states (globalMaximum μ (trueGrad P) v+1)) :
    let q := Precision.q A K
    let G := (K:ℝ)*(q^50)⁻¹+(q^18)⁻¹*CQ+2*CF
    globalMaximum μ (trueGrad P) v≤2*(Precision.a A K)*G*M ∧
    (∀ i, let t := auxiliaryLeaf v i;
      rms μ (fun ω => positionError (t.states ω))≤
        (t.cfg.row.radius*t.cfg.row.speed)*(2*G)*M) ∧
    (∀ i, let t := auxiliaryLeaf v i;
      rms μ (auxError (trueGrad P) v i)≤(t.cfg.row.radius*t.cfg.row.speed)*(2*G)*M) :=
  close_actual_terminal_maximum μ P (auxiliaryLeaf v) hMode hCQ hCF hM hCenter hForce hBudget

end
end ColdStartV13.VisitDependencyAbsorption

#print axioms ColdStartV13.VisitDependencyAbsorption.absorb_actual_dependency_maximum
