import ColdStartV13.FallbackGaussianTape
import ColdStartV13.StandardAxiomAudit

/-! Transport of independent vector draws between orthonormal charts. This is
a proof-level coupling, not a dense matrix operation in the program. -/
namespace ColdStartV13.V0107ChangeTape
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.FallbackGaussianTape
noncomputable section

def mapTape {X Y : Type*} (f : X → Y) : (n : ℕ) → Tape X n → Tape Y n
  | 0, x => f x
  | n+1, x => (mapTape f n x.1, f x.2)

theorem initial_mapTape {X Y : Type*} (f : X → Y) (n : ℕ) (w : Tape X n) :
    initial n (mapTape f n w) = f (initial n w) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih w.1

theorem draws_mapTape {X Y : Type*} (f : X → Y) (n : ℕ) (w : Tape X n) :
    draws n (mapTape f n w) = (draws n w).map f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [mapTape,draws,ih,List.map_append,List.map_cons,List.map_nil]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem gaussian_tape_isometry (e : E ≃ₗᵢ[ℝ] F) (n : ℕ) :
    MeasurePreserving (mapTape e n) (tapeLaw n) (tapeLaw n) := by
  have hp : MeasurePreserving e (stdGaussian E) (stdGaussian F) :=
    ⟨e.continuous.measurable,stdGaussian_map e⟩
  induction n with
  | zero => exact hp
  | succ n ih => exact ih.prod hp

end
end ColdStartV13.V0107ChangeTape

#assert_standard_axioms ColdStartV13.V0107ChangeTape.gaussian_tape_isometry
