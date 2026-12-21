import ColdStartV13.VisitFittedLocal
import ColdStartV13.FreshReadoutAlgebra

/-! Literal Bochner primitive form of the fitted clocks in eq:cube,
including the derivative of the weighted horizontal primitive. -/
namespace ColdStartV13.VisitFittedPrimitive
open MeasureTheory
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients ColdStartV13.VisitFittedLocal
open ColdStartV13.FreshReadoutAlgebra ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
private theorem tensored_z_outer (p : ℕ) (ρ σ ω : ℕ→ℝ) (F : ℝ→ℝ→ℝ→V) :
    tensored p ρ σ ω F = gridRead (2^p) ω (fun z =>
      gridRead ((2^p)^2) ρ (fun x => gridRead (2^p) σ (fun y => F x y z))) := by
  unfold tensored
  have hs (x : ℝ) :
      gridRead (2^p) σ (fun y => gridRead (2^p) ω (F x y)) =
        gridRead (2^p) ω (fun z => gridRead (2^p) σ (fun y => F x y z)) :=
    gridRead_comm _ _ _ _ (F x)
  simp_rw [hs]
  exact gridRead_comm _ _ _ _ (fun x z => gridRead (2^p) σ (fun y => F x y z))

/-- The source angular derivative really differentiates the weighted
horizontal primitive: exchanging finite Chebyshev reads supplies a
one-variable polynomial before differentiation. -/
theorem weighted_fitted_hasDerivZ (p : ℕ) (R : ℝ) (F : ℝ→ℝ→ℝ→V) (u v z : ℝ) :
    HasDerivAt (fun t => ∫ y in (0:ℝ)..v, gradeWeight p R y • Qcube p F u y t)
      (∫ y in (0:ℝ)..v, gradeWeight p R y • QcubeZ p F u y z) z := by
  let ρ := fun i => mode i u
  let σ := moments (gradeWeight p R) v
  let data := fun t => gridRead ((2^p)^2) ρ (fun x => gridRead (2^p) σ (fun y => F x y t))
  have hD (t : ℝ) : (∫ y in (0:ℝ)..v, gradeWeight p R y • Qcube p F u y t) =
      interpolate (2^p) data t := by
    have hh := tensored_primitiveV p (gradeWeight p R) (grade_cont p R) v ρ (fun i => mode i t) F
    simp only [ρ,gridRead_value_cube] at hh
    change tensored p ρ σ (fun i => mode i t) F =
      (∫ y in (0:ℝ)..v, gradeWeight p R y • Qcube p F u y t) at hh
    rw [← hh,tensored_z_outer]
    rfl
  have hD' : (∫ y in (0:ℝ)..v, gradeWeight p R y • QcubeZ p F u y z) =
      interpolateSlope (2^p) data z := by
    have hh := tensored_primitiveV p (gradeWeight p R) (grade_cont p R) v ρ (fun i => modeSlope i z) F
    simp only [ρ,gridRead_slope_cube] at hh
    change tensored p ρ σ (fun i => modeSlope i z) F =
      (∫ y in (0:ℝ)..v, gradeWeight p R y • QcubeZ p F u y z) at hh
    rw [← hh,tensored_z_outer]
    rfl
  rw [show (fun t => ∫ y in (0:ℝ)..v, gradeWeight p R y • Qcube p F u y t) =
    interpolate (2^p) data from funext hD,hD']
  exact interpolate_hasDerivAt (2^p) data z

def fittedD (p : ℕ) (R : ℝ) (Q : Cube p→V) (u v z : ℝ) : V :=
  ∫ y in (0:ℝ)..v, gradeWeight p R y • fittedValue p Q u y z

set_option maxHeartbeats 350000 in
/-- Exact paper primitive formulas for any fitted force table, in
particular the implicit solution table. No error, source derivative
cap or extension of the table is a hypothesis. -/
theorem actual_fitted_primitives (p : ℕ) (r δ R L : ℝ) (W G : V) (Q : Cube p→V) (u : ℝ) :
    fittedC p r δ R L W Q u =
      W-r • fittedD p R Q 0 1 (1/2)-
        (δ/(R^2/L)) • (∫ w in (0:ℝ)..u, deriv (fittedD p R Q w 1) (1/2)) ∧
    fittedG p δ G Q u =
      G+δ • ((∫ w in (0:ℝ)..u, fittedValue p Q w 0 (1/2))-
        (∫ w in (0:ℝ)..u, fittedValue p Q w 1 (1/2))) ∧
    (∀ v z, fittedHoriz p r δ R L W Q u v z =
      fittedC p r δ R L W Q u + r • fittedD p R Q u 1 (1/2)-r • fittedD p R Q u v z) ∧
    ∀ z, fittedVert p r δ R L G Q u z =
      fittedG p δ G Q u + (r*(R^2/L)) •
        ((∫ w in (0:ℝ)..z, fittedValue p Q u 0 w)-(∫ w in (0:ℝ)..(1/2), fittedValue p Q u 0 w)) := by
  let F := fittedValue p Q
  have hN : nodal p F=Q := funext (fittedValue_at_node p Q)
  have hP : Qcube p F=fittedValue p Q := by
    funext u v z
    symm
    unfold fittedValue rowEval value
    rw [← hN,tensor_eq_gridRead,gridRead_value_cube]
    rfl
  have hD (a b c : ℝ) : rowEval (dRow p R a b c) Q=fittedD p R Q a b c := by
    have h := dRow_read p R F a b c
    change rowEval (dRow p R a b c) (nodal p F)=_ at h
    rw [hN,hP] at h
    exact h
  have hDz (a : ℝ) : deriv (fittedD p R Q a 1) (1/2) =
      ∫ y in (0:ℝ)..1, gradeWeight p R y • QcubeZ p F a y (1/2) := by
    have h := weighted_fitted_hasDerivZ p R F a 1 (1/2)
    rw [hP] at h
    exact h.deriv
  have hZd : rowEval (zdRow p R u) Q=∫ w in (0:ℝ)..u, deriv (fittedD p R Q w 1) (1/2) := by
    have h := zdRow_read p R F u
    change rowEval (zdRow p R u) (nodal p F)=_ at h
    rw [hN] at h
    simpa only [hDz] using h
  have hG := gRow_read p F u
  change rowEval (gRow p u) (nodal p F)=_ at hG
  rw [hN,hP] at hG
  have hZ (z : ℝ) := zRow_read p F u z
  refine ⟨?_,?_,?_,?_⟩
  · rw [fittedC,hD,hZd]
  · rw [fittedG,hG]
  · intro v z
    rw [fittedHoriz,hD,hD]
  · intro z
    have hz := hZ z
    change rowEval (zRow p u z) (nodal p F)=_ at hz
    rw [hN,hP] at hz
    rw [fittedVert,hz]

end
end ColdStartV13.VisitFittedPrimitive

#print axioms ColdStartV13.VisitFittedPrimitive.weighted_fitted_hasDerivZ
#print axioms ColdStartV13.VisitFittedPrimitive.actual_fitted_primitives
