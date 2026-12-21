import ColdStartV13.VisitTerminalComplementLift

namespace ColdStartV13.VisitTerminalFirstProjectionReference
open MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace WithLp
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitTerminalComplementLift ColdStartV13.VisitTerminalPhysicalFrame
open ColdStartV13.VisitTerminalRankLift
noncomputable section

variable {Y X E : Type*} [MeasurableSpace Y]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Keep the original spatial read and two normalized chosen row
reads, and place the orthogonal complement in its nonsingular native
Hilbert space. No ambient density is put on the discarded subspace. -/
def read (Q : WithLp 2 (X×X)→L[ℝ]E)
    (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ (WithLp 2 (X×X))) :
    Y×E≃ᵐ (Y×(X×X))×Complement Q :=
  let T := (readCompIsometry Q hQ).toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 _).symm
  let S := MeasurableEquiv.prodCongr (MeasurableEquiv.toLp 2 (X×X)).symm
    (MeasurableEquiv.refl (Complement Q))
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Y) (T.trans S)).trans
    MeasurableEquiv.prodAssoc.symm

theorem read_apply (Q : WithLp 2 (X×X)→L[ℝ]E)
    (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ (WithLp 2 (X×X))) (z : Y×E) :
    read Q hQ z=((z.1,(Q.adjoint z.2).ofLp),remComp Q hQ z.2) := rfl

theorem pair_read (Q : WithLp 2 (X×X)→L[ℝ]E)
    (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ (WithLp 2 (X×X))) :
    (stdGaussian E).map (fun z=>((Q.adjoint z).ofLp,remComp Q hQ z)) =
      ((stdGaussian X).prod (stdGaussian X)).prod (stdGaussian (Complement Q)) := by
  let A := fun z : E=>(Q.adjoint z).ofLp
  let R := remComp Q hQ
  have hA : Measurable A := (WithLp.measurable_ofLp 2 _).comp Q.adjoint.continuous.measurable
  have hR : R ∘ remainder Q=R := funext (remComp_remainder Q hQ)
  have hI := (projection_indep_remainder Q hQ).comp (WithLp.measurable_ofLp 2 (X×X))
    R.continuous.measurable
  rw [hR] at hI
  change (stdGaussian E).map (fun z=>(A z,R z))=_
  rw [hI.map_prod_eq_prod_map_map hA.aemeasurable R.continuous.measurable.aemeasurable,
    remComp_stdGaussian Q hQ]
  have hRead : (stdGaussian E).map A=(stdGaussian X).prod (stdGaussian X) := by
    change (stdGaussian E).map ((WithLp.ofLp (p:=2)) ∘ ⇑Q.adjoint)=_
    rw [←Measure.map_map (WithLp.measurable_ofLp 2 _) Q.adjoint.continuous.measurable,
      projection_stdGaussian Q hQ,←stdGaussian_product_toL2,
      Measure.map_map (WithLp.measurable_ofLp 2 _) (WithLp.measurable_toLp 2 _)]
    simp only [Function.comp_def,Measure.map_id']
  rw [hRead]

/-- Exact D₁ reference on (Y,N,O₁/ₚ) and the discarded native
Gaussian. The retained Y measure is the original spatial reference. -/
theorem actual (ν : Measure Y) [IsProbabilityMeasure ν]
    (Q : WithLp 2 (X×X)→L[ℝ]E)
    (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ (WithLp 2 (X×X))) :
    (ν.prod (stdGaussian E)).map (read Q hQ) =
      (ν.prod ((stdGaussian X).prod (stdGaussian X))).prod (stdGaussian (Complement Q)) := by
  let T : E→(X×X)×Complement Q := fun z=>((Q.adjoint z).ofLp,remComp Q hQ z)
  let F : (Y×(X×X))×Complement Q ≃ᵐ Y×((X×X)×Complement Q) := MeasurableEquiv.prodAssoc
  have hT : Measurable T := ((WithLp.measurable_ofLp 2 _).comp Q.adjoint.continuous.measurable).prodMk
    (remComp Q hQ).continuous.measurable
  let B := (stdGaussian X).prod (stdGaussian X)
  let D := stdGaussian (Complement Q)
  have hF : ((ν.prod B).prod D).map F=ν.prod (B.prod D) :=
    (measurePreserving_prodAssoc ν B D).map_eq
  change (ν.prod (stdGaussian E)).map (⇑F.symm ∘ Prod.map id T)=_
  rw [←Measure.map_map F.symm.measurable (measurable_id.prodMap hT),
    ←Measure.map_prod_map _ _ measurable_id hT,Measure.map_id,pair_read Q hQ,
    ←hF,Measure.map_map F.symm.measurable F.measurable,
    show (F.symm : Y×((X×X)×Complement Q)→(Y×(X×X))×Complement Q) ∘ F = id
      from funext F.symm_apply_apply,Measure.map_id]

end
end ColdStartV13.VisitTerminalFirstProjectionReference
#print axioms ColdStartV13.VisitTerminalFirstProjectionReference.actual
