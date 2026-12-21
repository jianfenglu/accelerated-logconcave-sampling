import ColdStartV13.VisitStackAuxiliaryFullLayerDeterminant
import ColdStartV13.VisitStackAuxiliaryRootBlockDet
import ColdStartV13.VisitStackAuxiliaryBPNativeTreeDet
import ColdStartV13.VisitStackAuxiliaryBPZeroPairRatio

namespace ColdStartV13.VisitStackAuxiliaryBPPreshearDeterminant
open ContinuousLinearMap Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLayers
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitTraceExtension ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackAuxiliaryFullLayerDeterminant (rowDet)
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000
variable {p h d : ℕ}
local notation "X" => Space d
local notation "Z" => X×X
local notation "T" => State d (M p h)
local notation "S" => B p h d
local notation "V" => (N p h→Z)

/-- Product with the untouched local rows contributes determinant
one; the nontrivial root map is retained verbatim. -/
theorem prod_root (g : Z→Z) (y : S) (hg : DifferentiableAt ℝ g y.1) :
    (fderiv ℝ (fun z : S=>(g z.1,z.2)) y).det=(fderiv ℝ g y.1).det := by
  have H : HasFDerivAt (fun z : S=>(g z.1,z.2))
      (((fderiv ℝ g y.1).comp (ContinuousLinearMap.fst ℝ Z V)).prod
        (ContinuousLinearMap.snd ℝ Z V)) y :=
    (hg.hasFDerivAt.comp y hasFDerivAt_fst).prodMk hasFDerivAt_snd
  rw [H.fderiv]
  change LinearMap.det ((fderiv ℝ g y.1).toLinearMap.prodMap
    (LinearMap.id : V→ₗ[ℝ]V))=_
  rw [LinearMap.det_prodMap,LinearMap.det_id,mul_one]

/-- Absolute determinant of the actual native preshear chart,
with a literal inverse root factor and every genuine zero-gain
local inverse factor on the same earlier raw centres. -/
theorem actual (c : N p h→S→X) (hc : ∀i,ContDiff ℝ 3 (c i))
    (θ₀ : X→X≃ᵐX) (θ : N p h→X→Z≃ᵐZ)
    (h₀ : ContDiff ℝ 3 (fun z : Z=>θ₀ z.1 z.2))
    (h₀I : ContDiff ℝ 3 (fun z : Z=>(θ₀ z.1).symm z.2))
    (hE : ∀i,ContDiff ℝ 3 (fun z : X×Z=>θ i z.1 z.2))
    (hI : ∀i,ContDiff ℝ 3 (fun z : X×Z=>(θ i z.1).symm z.2))
    (x : T) :
    let P := pack p h d x
    let L := full level c (fun i z=>(θ i z).toEquiv) h
    let R := extend (Equiv.refl X) (id : X→X) (fun z=>(θ₀ z).toEquiv)
    let E := L.trans (Equiv.prodCongr R (Equiv.refl V))
    let y := native E x
    |(fderiv ℝ (native E).symm y).det|=
      |(fderiv ℝ (θ₀ P.1.1).symm (θ₀ P.1.1 P.1.2)).det| * 
        ∏i,|(fderiv ℝ (θ i (c i (earlier level (level i) P))).symm
          (θ i (c i (earlier level (level i) P)) (P.2 i))).det| := by
  intro P L R E y
  let Rb := Equiv.prodCongr R (Equiv.refl V)
  have hR := extend_jets (Equiv.refl X) id (fun z=>(θ₀ z).toEquiv)
    contDiff_id contDiff_id contDiff_id h₀ h₀I
  have hRbI : ContDiff ℝ 3 Rb.symm := (hR.2.comp contDiff_fst).prodMk contDiff_snd
  have hL := jets level c hc (fun i z=>(θ i z).toEquiv) hE hI h
  have heI : ContDiff ℝ 3 E.symm := hL.2.comp hRbI
  have hP : pack p h d y=E P := read_replace _ _ (right_inv p h d) E x
  rw [VisitStackAuxiliaryBPNativeTreeDet.actual E y (heI.differentiable (by decide) _),hP]
  have hRb : Rb.symm (E P)=L P := Rb.symm_apply_apply (L P)
  have hC := fderiv_comp (E P) (hL.2.differentiable (by decide) (Rb.symm (E P)))
    (hRbI.differentiable (by decide) (E P))
  rw [hRb] at hC
  have hDet : (fderiv ℝ E.symm (E P)).det=
      (fderiv ℝ L.symm (L P)).det*(fderiv ℝ Rb.symm (E P)).det := by
    change (fderiv ℝ ((⇑L.symm) ∘ (⇑Rb.symm)) (E P)).det=_
    rw [hC]
    exact LinearMap.det_comp _ _
  rw [hDet,abs_mul,mul_comm]
  congr 1
  · have hRoot : (E P).1=(P.1.1,θ₀ P.1.1 P.1.2) := by
      change ((L P).1.1,θ₀ (L P).1.1 (L P).1.2)=_
      rw [unchanged level c (fun i z=>(θ i z).toEquiv) h P]
    have hE₀I : DifferentiableAt ℝ R.symm (E P).1 := hR.2.differentiable (by decide) _
    have hx : (fderiv ℝ Rb.symm (E P)).det=(fderiv ℝ R.symm (E P).1).det :=
      prod_root R.symm (E P) hE₀I
    rw [hx,hRoot]
    let z₀ : Z := (P.1.1,θ₀ P.1.1 P.1.2)
    let invRow : Z→X := fun z=>(θ₀ z.1).symm z.2
    have hd := VisitStackAuxiliaryRootBlockDet.actual invRow z₀
      (h₀I.differentiable (by decide) z₀)
    change (fderiv ℝ R.symm z₀).det =
      (fderiv ℝ (θ₀ P.1.1).symm (θ₀ P.1.1 P.1.2)).det at hd
    exact congrArg abs hd
  · have ht := VisitStackAuxiliaryFullLayerDeterminant.inverse level c (fun i z=>(θ i z).toEquiv)
      hc hE hI h P
    simp only [show ∀i : N p h,level i<h from fun i=>i.property.1,ite_true] at ht
    have hg : (fderiv ℝ L.symm (L P)).det=
        (∏i,rowDet level c (fun i z=>(θ i z).toEquiv) P i)⁻¹ :=
      (inv_eq_of_mul_eq_one_left ht).symm
    rw [hg,abs_inv,Finset.abs_prod,←Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro i _
    let a := c i (earlier level (level i) P)
    let z := P.2 i
    have hp : DifferentiableAt ℝ (θ i a) z :=
      ((hE i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide) z
    have hi : DifferentiableAt ℝ (θ i a).symm (θ i a z) :=
      ((hI i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide) _
    obtain ⟨_,hd⟩ := VisitStackAuxiliaryBPZeroPairRatio.inverse_det (θ i a) z hp hi
    change |(fderiv ℝ (θ i a) z).det|⁻¹=|(fderiv ℝ (θ i a).symm (θ i a z)).det|
    rw [hd,abs_inv]

end
end ColdStartV13.VisitStackAuxiliaryBPPreshearDeterminant
#print axioms ColdStartV13.VisitStackAuxiliaryBPPreshearDeterminant.actual
