import ColdStartV13.ImplicitRowVolterra
import ColdStartV13.ImplicitRowTaylor

/-!
# Actual continuum row jets through the bounded path integral

The derivative interchange is exact by evaluation and bounded
linear postcomposition on the Banach space of continuous paths.
No separate differentiated integrand domination is needed.
-/

namespace ColdStartV13.ImplicitRowVolterraJet

open Set MeasureTheory
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowVolterra
open scoped ContDiff Topology

noncomputable section

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
/-- Normalized actual derivatives commute with bounded linear postcomposition. -/
theorem jet_clm_apply (L : E→L[ℝ]F) (f : X→E) (hf : ContDiff ℝ ω f)
    (x : X) (n : ℕ) (v : Fin n→X) :
    jet (L ∘ f) x n v = L (jet f x n v) := by
  have hc : ContDiffAt ℝ n f x := (hf.of_le (by simp)).contDiffAt
  rw [jet,L.iteratedFDeriv_comp_left hc le_rfl,jet]
  simp only [smul_apply,map_smul]; rfl

omit [CompleteSpace E] in
/-- Exact parameter derivative of the evaluated actual continuous
path, as an evaluation bounded by the path sup norm. -/
theorem jet_path_eval {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    (Q : X→C(Ω,E)) (hQ : ContDiff ℝ ω Q)
    (x : X) (n : ℕ) (v : Fin n→X) (t : Ω) :
    jet (fun y=>Q y t) x n v = jet Q x n v t := by
  let L : C(Ω,E)→L[ℝ]E := ContinuousMap.evalCLM ℝ t
  change jet (L ∘ Q) x n v = L (jet Q x n v)
  exact jet_clm_apply L Q hQ x n v

omit [CompleteSpace E] in
/-- For the actual signed Volterra row, the normalized derivative
is the same Volterra integral of the actual local integrand jet.
Its statement uses the physical finite interval, not quadrature. -/
theorem actual_volterra_row_jet (A : ℝ→ℝ) (hA : IntegrableOn A (Icc 0 1) volume)
    (Q Y d : X→C(UnitInterval,E)) (hQ : ContDiff ℝ ω Q)
    (hEq : ∀ y, Y y-d y=prefixCLM A hA (Q y))
    (x : X) (n : ℕ) (v : Fin n→X) (t : UnitInterval) :
    jet (fun y=>Y y t-d y t) x n v =
      ∫ s in Icc 0 (t:ℝ), A s • extend (jet Q x n v) s := by
  let L : C(UnitInterval,E)→L[ℝ]E := (ContinuousMap.evalCLM ℝ t).comp (prefixCLM A hA)
  have he : (fun y=>Y y t-d y t)=L ∘ Q := by
    funext y
    exact congrArg (fun p : C(UnitInterval,E)=>p t) (hEq y)
  rw [he,jet_clm_apply L Q hQ]
  exact prefixCLM_apply A hA _ t

end
end ColdStartV13.ImplicitRowVolterraJet
