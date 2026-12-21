import ColdStartV13.VisitTerminalFullArrayPack
import Mathlib.LinearAlgebra.Determinant

namespace ColdStartV13.VisitStackAuxiliaryBPNativeConjugateDet
open ContinuousLinearMap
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
end ColdStartV13.VisitStackAuxiliaryBPNativeConjugateDet
#print axioms ColdStartV13.VisitStackAuxiliaryBPNativeConjugateDet.inverse_conjugate

namespace ColdStartV13.VisitStackAuxiliaryBPNativeParallelDet
open ContinuousLinearMap
open ColdStartV13.VisitTraceExtension ColdStartV13.VisitStackAuxiliaryBPNativeConjugateDet
noncomputable section
variable {S T : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

private abbrev KerS (P : S→L[ℝ]T) := LinearMap.ker P.toLinearMap

/-- Exact continuous split of selected physical labels and their
unchanged native complement, via the existing right-inverse equivalence. -/
def split (P : S→L[ℝ]T) (I : T→L[ℝ]S) (h : P.comp I=ContinuousLinearMap.id ℝ T) :
    S≃L[ℝ](T×KerS P) :=
  ContinuousLinearEquiv.equivOfRightInverse P I (fun x=>DFunLike.congr_fun h x)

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
end ColdStartV13.VisitStackAuxiliaryBPNativeParallelDet
#print axioms ColdStartV13.VisitStackAuxiliaryBPNativeParallelDet.conjugate
#print axioms ColdStartV13.VisitStackAuxiliaryBPNativeParallelDet.inverse_det

namespace ColdStartV13.VisitStackAuxiliaryBPNativeTreeDet
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalFullArrayPack ColdStartV13.VisitTerminalAllNodeTape
noncomputable section
variable {p h d : ℕ}

/-- Exact determinant of the very native ambient chart in the terminal
density, including the spare and all no-op complementary tagged ports. -/
theorem actual (E : B p h d≃B p h d) (y : State d (M p h))
    (he : DifferentiableAt ℝ E.symm (pack p h d y)) :
    (fderiv ℝ (native E).symm y).det=(fderiv ℝ E.symm (pack p h d y)).det :=
  VisitStackAuxiliaryBPNativeParallelDet.inverse_det (pack p h d) (fill p h d) (right_inv p h d) E y he

end
end ColdStartV13.VisitStackAuxiliaryBPNativeTreeDet
#print axioms ColdStartV13.VisitStackAuxiliaryBPNativeTreeDet.actual
