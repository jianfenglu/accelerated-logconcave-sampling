import ColdStartV13.V0704ExactDecoderPath
import ColdStartV13.ComparisonTableTree

/-! The exact posterior chain's radius is the radius on the original named
comparison path, not a bound on that radius or an alternative schedule. -/
namespace ColdStartV13.V0704FittedDecoderPath
open VisitGrid VisitController ComparisonTableTree V0704ExactDecoderPath GaussianSobolev MeasureTheory
noncomputable section

def path (p n : ℕ) : List (Clock p) := List.replicate n 0

theorem radius_at_zero_path (p : ℕ) (q : ℝ) (n : ℕ) :
    radius q (firstRoot p) (path p n)=rayRadius p q n := by
  simp only [radius,path,List.length_replicate,rayRadius,rootRadius,firstGain]

theorem rootSolve_measurable {d p : ℕ} {q L : ℝ} (F : Frame p q L (V (Fin d)))
    (x : V (Fin d)) (i : Clock p) :
    Measurable (fun z=>F.rootSolve x z i) := by
  let E := V (Fin d)
  obtain ⟨_,h⟩ := F.physicalCenter_lipschitz (D:=E) (X:=fun _=>x) (Z:=id)
    (W:=fun _ _=>0) (G:=fun _ _=>0) (LipschitzWith.const x) LipschitzWith.id
    (fun _=>⟨0,LipschitzWith.const 0⟩) (fun _=>⟨0,LipschitzWith.const 0⟩) i []
  exact h.continuous.measurable

end
end ColdStartV13.V0704FittedDecoderPath
#print axioms ColdStartV13.V0704FittedDecoderPath.radius_at_zero_path
#print axioms ColdStartV13.V0704FittedDecoderPath.rootSolve_measurable
