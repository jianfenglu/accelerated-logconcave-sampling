import ColdStartV13.VisitStackTriangularDet
import ColdStartV13.VisitStackScaledObservedRead
import ColdStartV13.VisitTraceExtension
import ColdStartV13.VisitStackActualReferenceProduct

namespace ColdStartV13.VisitStackConjugateDet
open ContinuousLinearMap
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackScaledObservedRead
noncomputable section
variable {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Passing from the chronological tape to the original radius
coordinates changes neither the physical determinant nor its sign. -/
theorem inverse_conjugate (D : S≃L[ℝ]T) (c : S≃S) (y : T)
    (h : DifferentiableAt ℝ c.symm (D.symm y)) :
    let e := (D.symm.toEquiv.trans c).trans D.toEquiv
    (fderiv ℝ e.symm y).det=(fderiv ℝ c.symm (D.symm y)).det := by
  intro e
  let L := fderiv ℝ c.symm (D.symm y)
  have hE : HasFDerivAt e.symm
      ((D.toContinuousLinearMap.comp L).comp D.symm.toContinuousLinearMap) y := by
    have h₀ := h.hasFDerivAt.comp y D.symm.toContinuousLinearMap.hasFDerivAt
    have h₁ := D.toContinuousLinearMap.hasFDerivAt.comp y h₀
    exact h₁.congr_fderiv (by ext v; rfl)
  rw [hE.fderiv]
  exact LinearMap.det_conj L.toLinearMap D.toLinearEquiv

end
end ColdStartV13.VisitStackConjugateDet
#print axioms ColdStartV13.VisitStackConjugateDet.inverse_conjugate

namespace ColdStartV13.VisitStackParallelDet
open ContinuousLinearMap
open ColdStartV13.VisitTraceExtension ColdStartV13.VisitStackConjugateDet
noncomputable section
variable {S T : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

private abbrev KerS (P : S→L[ℝ]T) := LinearMap.ker P.toLinearMap

private def complement (P : S→L[ℝ]T) (I : T→L[ℝ]S) (h : P.comp I=ContinuousLinearMap.id ℝ T) :
    S→L[ℝ](KerS P) :=
  (ContinuousLinearMap.id ℝ S-I.comp P).codRestrict (KerS P) fun z=>by
    change P (z-I (P z))=0
    rw [map_sub,show P (I (P z))=P z from DFunLike.congr_fun h (P z),sub_self]

private def merge (P : S→L[ℝ]T) (I : T→L[ℝ]S) : (T×KerS P)→L[ℝ]S :=
  I.comp (ContinuousLinearMap.fst ℝ T (KerS P))+
    (KerS P).subtypeL.comp (ContinuousLinearMap.snd ℝ T (KerS P))

/-- Topological split into the exact selected labels and its full
unobserved complement. No unit-Jacobian or orthogonality assumption. -/
def split (P : S→L[ℝ]T) (I : T→L[ℝ]S) (h : P.comp I=ContinuousLinearMap.id ℝ T) :
    S≃L[ℝ](T×KerS P) where
  toFun := P.prod (complement P I h)
  invFun := merge P I
  left_inv := fun z=>by
    change I (P z)+(z-I (P z))=z
    abel
  right_inv := fun z=>by
    have h' : P (I z.1)=z.1 := DFunLike.congr_fun h z.1
    have hK : P (z.2:S)=0 := z.2.property
    apply Prod.ext
    · change P (I z.1+(z.2:S))=z.1
      rw [map_add,h',hK,add_zero]
    · apply Subtype.ext
      change I z.1+(z.2:S)-I (P (I z.1+(z.2:S)))=(z.2:S)
      rw [map_add,h',hK,add_zero]
      abel
  map_add' := (P.prod (complement P I h)).map_add
  map_smul' := (P.prod (complement P I h)).map_smul
  continuous_toFun := (P.prod (complement P I h)).continuous
  continuous_invFun := (merge P I).continuous

omit [FiniteDimensional ℝ S] [FiniteDimensional ℝ T] in
/-- The exact full tagged inverse is the selected native inverse
times identity on the complement, in the physical split coordinates. -/
theorem conjugate (P : S→L[ℝ]T) (I : T→L[ℝ]S) (h : P.comp I=ContinuousLinearMap.id ℝ T)
    (e : T≃T) :
    let D := split P I h
    parallelChart P I h e=(D.toEquiv.trans (e.prodCongr (Equiv.refl (KerS P)))).trans D.symm.toEquiv := by
  intro D
  apply Equiv.ext
  intro z
  change z+I (e (P z)-P z)=I (e (P z))+(z-I (P z))
  rw [map_sub]
  abel

/-- No new log Jacobian from unused physical coordinates, including
the standardized spare. The determinant is the native selected one. -/
theorem inverse_det (P : S→L[ℝ]T) (I : T→L[ℝ]S) (h : P.comp I=ContinuousLinearMap.id ℝ T)
    (e : T≃T) (y : S) (he : DifferentiableAt ℝ e.symm (P y)) :
    (fderiv ℝ (parallelChart P I h e).symm y).det=(fderiv ℝ e.symm (P y)).det := by
  let D := split P I h
  let R := e.prodCongr (Equiv.refl (KerS P))
  let z := D y
  have hD : HasFDerivAt R.symm (((fderiv ℝ e.symm (P y)).comp
      (ContinuousLinearMap.fst ℝ T (KerS P))).prod (ContinuousLinearMap.snd ℝ T (KerS P))) z := by
    exact (he.hasFDerivAt.comp z (hasFDerivAt_fst (p:=z))).prodMk (hasFDerivAt_snd (p:=z))
  have hConj : (fderiv ℝ (((D.toEquiv.trans R).trans D.symm.toEquiv).symm : S→S) y).det =
      (fderiv ℝ R.symm z).det := by
    simpa only [ContinuousLinearEquiv.symm_symm] using
      inverse_conjugate D.symm R y hD.differentiableAt
  calc
    _ = (fderiv ℝ (((D.toEquiv.trans R).trans D.symm.toEquiv).symm : S→S) y).det :=
      congrArg (fun C : S≃S=>(fderiv ℝ C.symm y).det) (conjugate P I h e)
    _ = (fderiv ℝ R.symm z).det := hConj
    _ = _ := by
      rw [hD.fderiv]
      change LinearMap.det ((fderiv ℝ e.symm (P y)).toLinearMap.prodMap
        (LinearMap.id : KerS P→ₗ[ℝ]KerS P))=LinearMap.det (fderiv ℝ e.symm (P y)).toLinearMap
      rw [LinearMap.det_prodMap,LinearMap.det_id,mul_one]
end
end ColdStartV13.VisitStackParallelDet
#print axioms ColdStartV13.VisitStackParallelDet.conjugate
#print axioms ColdStartV13.VisitStackParallelDet.inverse_det

namespace ColdStartV13.VisitStackParallelReference
open Set MeasureTheory ProbabilityTheory Finset ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackNativeDetBook
open ColdStartV13.VisitStackActualReferenceProduct ColdStartV13.VisitStackParallelDet
open ColdStartV13.VisitTraceExtension
open scoped ContDiff BigOperators
noncomputable section
variable {d n : ℕ}
local notation "E" => Space d
local notation "T" => Tape E n
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

/-- The exact native reference product is unchanged upon reinserting
the unused tape. Its reference factor cancels once from the same
point of the complement, including the original standardized spare. -/
theorem actual {μ : Measure E} [IsProbabilityMeasure μ] {R : Radii n} {P : Program E n}
    {r : ℝ} {c : T≃T} {j : Fin (n+1)→T→ℝ}
    (B : Book μ R P r c j) (hc : Differentiable ℝ c.symm)
    (K : S→L[ℝ]T) (I : T→L[ℝ]S) (hK : K.comp I=ContinuousLinearMap.id ℝ T)
    (b : LinearMap.ker K.toLinearMap→ℝ) (y : S) :
    let D := split K I hK
    let C := parallelChart K I hK c
    let ref₀ := fun w=>rawRef μ (K w)*b (D w).2
    let ref₁ := fun w=>obsRef μ P r (K w)*b (D w).2
    |(fderiv ℝ C.symm y).det| * ref₀ (C.symm y)=ref₁ y*∏i,Real.exp (j i (K y)) := by
  intro D C ref₀ ref₁
  have hD : D (C.symm y)=(c.symm (K y),(D y).2) := by
    change D ((parallelChart K I hK c).symm y)=_
    rw [conjugate K I hK c]
    change D (D.symm (c.symm (K y),(D y).2))=_
    exact D.apply_symm_apply _
  have hP : K (C.symm y)=c.symm (K y) := congrArg Prod.fst hD
  have hB₀ := congrArg (fun z : T×LinearMap.ker K.toLinearMap=>z.2) hD
  have hB : (D (C.symm y)).2=(D y).2 := hB₀
  have hdet : (fderiv ℝ C.symm y).det=(fderiv ℝ c.symm (K y)).det :=
    VisitStackParallelDet.inverse_det K I hK c y (hc (K y))
  dsimp only [ref₀,ref₁]
  rw [hP,hB,hdet]
  calc
    _ = (|(fderiv ℝ c.symm (K y)).det| * rawRef μ (c.symm (K y)))*b ((D y).2) := by ring
    _ = _ := by rw [VisitStackActualReferenceProduct.actual B]; ring
end
end ColdStartV13.VisitStackParallelReference
#print axioms ColdStartV13.VisitStackParallelReference.actual
