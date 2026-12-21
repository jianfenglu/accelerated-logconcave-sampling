import ColdStartV13.VisitFullArrayChart
namespace ColdStartV13.VisitMovingFullArray
open Set MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitFullArrayChart
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]

def timeRow (Q R : X→L[ℝ] E) (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ X)
    (B : (ℝ×X)×X→X) (z : ℝ×(Joint X×Complement Q)) : Joint X×Complement Q :=
  let C := coordinates Q hQ
  let x := C.symm z.2
  C (x.1,x.2+R (B ((z.1,x.1),R.adjoint x.2)-R.adjoint x.2))

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem timeRow_C3 (Q R : X→L[ℝ] E) (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ X)
    (B : (ℝ×X)×X→X) (hb : ContDiff ℝ 3 B) : ContDiff ℝ 3 (timeRow Q R hQ B) := by
  let C := coordinates Q hQ
  let raw := fun z : ℝ×(Joint X×Complement Q) => C.symm z.2
  have hRaw : ContDiff ℝ 3 raw := C.symm.toContinuousLinearMap.contDiff.comp contDiff_snd
  have hX := contDiff_fst.comp hRaw
  have hY := contDiff_snd.comp hRaw
  have hR := R.adjoint.contDiff.comp hY
  have hB := hb.comp ((contDiff_fst.prodMk hX).prodMk hR)
  exact C.toContinuousLinearMap.contDiff.comp (hX.prodMk (hY.add (R.contDiff.comp (hB.sub hR))))

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem intrinsic_eq_timeRow (Q R : X→L[ℝ] E) (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ X)
    (hR : R.adjoint.comp R = ContinuousLinearMap.id ℝ X) (B : (ℝ×X)×X→X)
    (t : ℝ) (e : X→X≃X) (he : ∀ x y, e x y = B ((t,x),y)) (z : Joint X×Complement Q) :
    intrinsicRow Q R hQ hR e z = timeRow Q R hQ B (t,z) := by
  change (coordinates Q hQ) (replaceRow R (fun x => e x) ((coordinates Q hQ).symm z)) = _
  unfold timeRow replaceRow
  dsimp only
  rw [he]
end
end ColdStartV13.VisitMovingFullArray

