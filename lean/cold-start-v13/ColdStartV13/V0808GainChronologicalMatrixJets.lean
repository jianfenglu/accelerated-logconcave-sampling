import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalMixedMarks
import ColdStartV13.V0808GainNativeHighCostSplit
import ColdStartV13.VisitTerminalAllNodeFiniteJets
import ColdStartV13.VisitHardPolynomialInputs
import ColdStartV13.VisitStackAllLogJacobian
import ColdStartV13.V0808GainSideAnalytic
import ColdStartV13.V0808PolynomialSpatial

/-! Finite jets of the truly held matrix fields in the two chronological
marks; only the physical offset requires non-matrix (heat/Jacobian) data. -/
namespace ColdStartV13.V0808GainChronologicalMatrixJets
open ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllNodeFiniteJets (FiniteJet clm chain plus)
open ColdStartV13.VisitHardPolynomialInputs (C1Poly poly_add c1poly_linear c1poly_bilinear)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.V0808PaidGainHessian (prior)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitNativeArrayBilinear (G)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.V0808GainUpperSideThinLog (sidePotential)
open ColdStartV13.VisitActualAngularMixed (arrayJac)
open ColdStartV13.VisitNativeArrayAffineScore (pull offset logJac ref_array)
open ColdStartV13.V0808GainNormalizedAngularMarks (hMatrix wMatrix)
open ColdStartV13.V0808GainNativeWindowB2Charge (physicalW)
open ColdStartV13.V0808GainNativeHighCostSplit (fixedMultiplier)
open ColdStartV13.VisitNativeAugmentedTest (intoN)
open ColdStartV13.V0808GainChronologicalMixedMarks (affineOne affineTwo offsetOne offsetTwo)
open scoped ContDiff NNReal
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n

private theorem constJet {Dom Cod : Type*} [NormedAddCommGroup Dom] [NormedSpace ℝ Dom]
    [NormedAddCommGroup Cod] [NormedSpace ℝ Cod] (k : ℕ) (y : Cod) :
    FiniteJet k (fun _ : Dom=>y) := by
  refine ⟨contDiff_const,1,le_rfl,?_⟩
  intro i hi _ x
  rw [iteratedFDeriv_const_of_ne (by omega : i≠0)]
  simp

private theorem post {Dom Mid Cod : Type*}
    [NormedAddCommGroup Dom] [NormedSpace ℝ Dom] [NormedAddCommGroup Mid] [NormedSpace ℝ Mid]
    [NormedAddCommGroup Cod] [NormedSpace ℝ Cod]
    {k : ℕ} {f : Dom→Mid} (L : Mid→L[ℝ]Cod) (hf : FiniteJet k f) :
    FiniteJet k (fun x=>L (f x)) :=
  chain (f:=f) (g:=L) hf (clm k L)

private theorem coeffPoly {Dom Cod : Type*} [NormedAddCommGroup Dom] [NormedSpace ℝ Dom]
    [NormedAddCommGroup Cod] [NormedSpace ℝ Cod] {f : Dom→Cod} (hf : FiniteJet 2 f) :
    ContDiff ℝ 2 f ∧ C1Poly f := by
  obtain ⟨C,hC,h⟩ := hf.2
  let K : NNReal := ⟨C,zero_le_one.trans hC⟩
  have hd (x : Dom) : ‖fderiv ℝ f x‖≤C := by
    rw [←norm_iteratedFDeriv_one]
    exact h 1 (by norm_num) (by norm_num) x
  have hl : LipschitzWith K f := lipschitzWith_of_nnnorm_fderiv_le
    (hf.1.differentiable (by simp)) (fun x=>NNReal.coe_le_coe.mp (hd x))
  refine ⟨hf.1.of_le (by simp),hf.1.of_le (by simp),V0808PolynomialSpatial.lip hl,?_⟩
  exact ⟨C,zero_le_one.trans hC,0,fun x=>by simpa only [pow_zero,mul_one] using hd x⟩

private abbrev slice : (S→L[ℝ]S)→L[ℝ](A→L[ℝ]A) :=
  ((compL ℝ A S A) (ContinuousLinearMap.snd ℝ X A)).comp
    ((compL ℝ A S S).flip (ContinuousLinearMap.inr ℝ X A))

private theorem jacJet {k : ℕ} {f : S→S} (hf : FiniteJet (k+1) f) :
    FiniteJet k (fun y=>slice (fderiv ℝ f y)) :=
  post slice ⟨hf.1.fderiv_right (m:=ω) (by simp),VisitStackFiniteJetEnvelope.fderiv hf.2⟩

private theorem slicePoint (a : A) (k : ℕ) :
    FiniteJet k (fun x : X=>(x,a)) := by
  simpa only [id_apply] using (VisitTerminalAllNodeFiniteJets.prod
    (clm k (ContinuousLinearMap.id ℝ X)) (constJet (Dom:=X) k a))

private theorem matrix (E : S≃S) (hE : ∀k,FiniteJet k (E : S→S))
    (hI : ∀k,FiniteJet k (E.symm : S→S)) (η : Fin n→ℝ) (k : ℕ) :
    FiniteJet k (hMatrix E η) ∧ FiniteJet k (wMatrix E η) := by
  let F := (compL ℝ X A A).flip (lift η)
  let adj : (A→L[ℝ]A)→L[ℝ](A→L[ℝ]A) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  let c : A→L[ℝ]A := -ContinuousLinearMap.id ℝ A
  have hH := plus (post adj (jacJet (hI (k+1)))) (constJet (Dom:=S) k c)
  have hW := plus (chain (hI k) (jacJet (hE (k+1)))) (constJet (Dom:=S) k c)
  constructor
  · have he : (fun y : S=>F (adj (slice (fderiv ℝ E.symm y))+c))=hMatrix E η := by
      funext y
      change ((pull E y).adjoint + -(ContinuousLinearMap.id ℝ A)).comp (lift η)=_
      rw [hMatrix,sub_eq_add_neg]
    rw [←he]
    exact post F hH
  · have he : (fun y : S=>F (slice (fderiv ℝ E (E.symm y))+c))=wMatrix E η := by
      funext y
      change (arrayJac E (E.symm y) + -(ContinuousLinearMap.id ℝ A)).comp (lift η)=_
      rw [wMatrix,sub_eq_add_neg]
    rw [←he]
    exact post F hW

/-- Matrix, multiplier and inverse radius are composed in their literal
order before restriction to the fixed original side. -/
theorem actual (E : S≃S) (hE : ∀k,FiniteJet k (E : S→S))
    (hI : ∀k,FiniteJet k (E.symm : S→S))
    (R I : A→L[ℝ]A) (η η' : Fin n→ℝ) (a : A) :
    (ContDiff ℝ 2 (fun x : X=>affineOne E η η' (x,a)) ∧
      C1Poly (fun x : X=>affineOne E η η' (x,a))) ∧
    (ContDiff ℝ 2 (fun x : X=>affineTwo E I η (x,a)) ∧
      C1Poly (fun x : X=>affineTwo E I η (x,a))) ∧
    (ContDiff ℝ 2 (intoN (fixedMultiplier E R a η')) ∧
      C1Poly (intoN (fixedMultiplier E R a η'))) := by
  have H := chain (slicePoint a 2) (matrix E hE hI η 2).1
  have W := chain (slicePoint a 2) (matrix E hE hI η' 2).2
  have hA := plus (post ((compL ℝ X A X) (lift η).adjoint) W)
    (post ((compL ℝ X A X) (lift η').adjoint) H)
  have hB := post ((compL ℝ X A A) I) H
  let adj : (X→L[ℝ]A)→L[ℝ](A→L[ℝ]X) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have hN := post adj (post ((compL ℝ X A A) R) W)
  exact ⟨coeffPoly hA,coeffPoly hB,coeffPoly hN⟩

/-- The held coefficient maps, unlike the offset, have uniformly bounded
values. This discharges the domination hypothesis of the actual
projected-affine conditional expectation on every side. -/
theorem coefficient_bounds (E : S≃S) (hE : FiniteJet 1 (E : S→S))
    (hI : FiniteJet 1 (E.symm : S→S)) (I : A→L[ℝ]A)
    (η η' : Fin n→ℝ) :
    (∃B : ℝ,∀y : S,‖affineOne E η η' y‖≤B) ∧
      (∃B : ℝ,∀y : S,‖affineTwo E I η y‖≤B) := by
  obtain ⟨C,hC,hFE⟩ := hE.2
  obtain ⟨D,hD,hFI⟩ := hI.2
  have hEC (y : S) : ‖fderiv ℝ E y‖≤C := by
    rw [←norm_iteratedFDeriv_one]
    exact hFE 1 le_rfl le_rfl y
  have hID (y : S) : ‖fderiv ℝ E.symm y‖≤D := by
    rw [←norm_iteratedFDeriv_one]
    exact hFI 1 le_rfl le_rfl y
  let H := (‖(slice (d:=d) (n:=n))‖*D+‖ContinuousLinearMap.id ℝ A‖)*‖lift (d:=d) η‖
  let W := (‖(slice (d:=d) (n:=n))‖*C+‖ContinuousLinearMap.id ℝ A‖)*‖lift (d:=d) η'‖
  have hH (v : Fin n→ℝ) (y : S) : ‖hMatrix E v y‖≤
      (‖(slice (d:=d) (n:=n))‖*D+‖ContinuousLinearMap.id ℝ A‖)*‖lift (d:=d) v‖ := by
    unfold hMatrix
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add ?_ le_rfl)) (norm_nonneg _))
    rw [LinearIsometryEquiv.norm_map]
    change ‖slice (fderiv ℝ E.symm y)‖≤‖(slice (d:=d) (n:=n))‖*D
    exact (slice.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hID y) (norm_nonneg _))
  have hW (y : S) : ‖wMatrix E η' y‖≤W := by
    unfold wMatrix W
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add ?_ le_rfl)) (norm_nonneg _))
    change ‖slice (fderiv ℝ E (E.symm y))‖≤‖(slice (d:=d) (n:=n))‖*C
    exact (slice.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hEC (E.symm y)) (norm_nonneg _))
  refine ⟨⟨‖(lift (d:=d) η).adjoint‖*W+‖(lift (d:=d) η').adjoint‖*H,fun y=>?_⟩,
    ⟨‖I‖*H,fun y=>?_⟩⟩
  · unfold affineOne
    exact (norm_add_le _ _).trans (add_le_add
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (hW y) (norm_nonneg _)))
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (hH η y) (norm_nonneg _))))
  · unfold affineTwo
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (hH η y) (norm_nonneg _))

private def Good {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (f : X→B) : Prop :=
  ContDiff ℝ 2 f ∧ C1Poly f

private theorem addGood {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f g : X→B} (hf : Good f) (hg : Good g) : Good (fun x=>f x+g x) := by
  refine ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,poly_add hf.2.2.1 hg.2.2.1,?_⟩
  have he : fderiv ℝ (fun x=>f x+g x)=fun x=>fderiv ℝ f x+fderiv ℝ g x :=
    funext (fun x=>((hf.2.1.differentiable_one x).hasFDerivAt.add
      (hg.2.1.differentiable_one x).hasFDerivAt).fderiv)
  rw [he]
  exact poly_add hf.2.2.2 hg.2.2.2

private theorem postGood {B Z : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : X→B} (L : B→L[ℝ]Z)
    (hf : Good f) : Good (fun x=>L (f x)) :=
  ⟨L.contDiff.comp hf.1,c1poly_linear L hf.2⟩

private theorem negGood {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : X→B} (hf : Good f) : Good (fun x=> -f x) :=
  postGood (-(ContinuousLinearMap.id ℝ B)) hf

/-- The true thermal-reference and Jacobian offset is C² with C¹
polynomial growth on the exact held array. The radius here is the
physical posterior standard deviation; the reference variance is r². -/
theorem offset_actual (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (E : S≃S) (hE : ∀k,FiniteJet k (E : S→S))
    (hI : ∀k,FiniteJet k (E.symm : S→S))
    (hPE : Priced E) (hPI : Priced E.symm)
    (D : A→L[ℝ]X) (I : A→L[ℝ]A) (η : Fin n→ℝ) (a : A) :
    let P := prior C
    (ContDiff ℝ 2 (fun x : X=>offsetOne P (r^2) D E η (x,a)) ∧
      C1Poly (fun x : X=>offsetOne P (r^2) D E η (x,a))) ∧
    (ContDiff ℝ 2 (fun x : X=>offsetTwo P (r^2) D E I (x,a)) ∧
      C1Poly (fun x : X=>offsetTwo P (r^2) D E I (x,a))) := by
  intro P
  obtain ⟨L₀,_,hP₀⟩ := hPE
  obtain ⟨L₁,_,hP₁⟩ := hPI
  obtain ⟨hF,hFJ⟩ := VisitStackAllLogJacobian.native_log_jacobian E (hE 1).1 (hI 4).1
    hP₀.lip hP₁.lip (n:=3) (hI 4).2
  have hL : FiniteJet 2 (fderiv ℝ (logJac E)) :=
    ⟨hF.fderiv_right (m:=ω) (by simp),VisitStackFiniteJetEnvelope.fderiv hFJ⟩
  let B : (S→L[ℝ]ℝ)→L[ℝ]A :=
    (toDual ℝ A).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((compL ℝ A S ℝ).flip (ContinuousLinearMap.inr ℝ X A))
  have hJacFull : FiniteJet 2 (fun y : S=>B (fderiv ℝ (logJac E) y)) := post B hL
  have hJacHeld : FiniteJet 2 (fun x : X=>B (fderiv ℝ (logJac E) (x,a))) :=
    chain (f:=fun x : X=>(x,a)) (g:=fun y : S=>B (fderiv ℝ (logJac E) y)) (slicePoint a 2) hJacFull
  have hJac : Good (fun x : X=>G (logJac E) (x,a)) :=
    coeffPoly (f:=fun x : X=>B (fderiv ℝ (logJac E) (x,a))) hJacHeld
  let adj : (A→L[ℝ]A)→L[ℝ](A→L[ℝ]A) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have hPull : Good (fun x : X=>(pull E (x,a)).adjoint) :=
    coeffPoly (post adj (chain (slicePoint a 2) (jacJet (hI 3))))
  have hInv : Good (fun x : X=>(E.symm (x,a)).2) :=
    coeffPoly (post (ContinuousLinearMap.snd ℝ X A) (chain (slicePoint a 2) (hI 2)))
  let ev : (A→L[ℝ]A)→L[ℝ]A→L[ℝ]A := (ContinuousLinearMap.apply ℝ A).flip
  have hInverse : Good (fun x : X=>(pull E (x,a)).adjoint (E.symm (x,a)).2) :=
    ⟨hPull.1.clm_apply hInv.1,c1poly_bilinear ev hPull.2 hInv.2⟩
  let J := sidePotential P (r^2) D a
  have hJ := V0808GainSideAnalytic.reference C hr hr₁ D a
  let T : (X→L[ℝ]ℝ)→L[ℝ]A :=
    D.adjoint.comp (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hGrad : Good (fun x : X=>T (fderiv ℝ J x)) := postGood T
    ⟨hJ.1.fderiv_right (m:=2) (by norm_num),hJ.2.2.1⟩
  have hRef (x : X) :
      G (Real.log ∘ ref P (r^2) D) (x,a) = -(T (fderiv ℝ J x))-a := by
    rw [ref_array P (sq_pos_of_pos hr) D]
    let p := FisherHeatPointwise.logDensity P (r^2)
    have hDJ : fderiv ℝ J x = -fderiv ℝ p (x+D a) := by
      change fderiv ℝ (-(fun x=>p (x+D a))) x=_
      rw [fderiv_neg,fderiv_comp_add_right]
    change D.adjoint ((toDual ℝ X).symm (fderiv ℝ p (x+D a)))-a=_
    calc
      _ = D.adjoint ((toDual ℝ X).symm (-fderiv ℝ J x))-a := by rw [hDJ,neg_neg]
      _ = _ := by
        change T (-fderiv ℝ J x)-a=-(T (fderiv ℝ J x))-a
        rw [map_neg]
  have hOff : Good (fun x : X=>offset P (r^2) D E (x,a)) := by
    have he : (fun x : X=>offset P (r^2) D E (x,a))=
        (fun x=>G (logJac E) (x,a)+(-((pull E (x,a)).adjoint (E.symm (x,a)).2))+
          (T (fderiv ℝ J x)+a)) := by
      funext x
      unfold offset
      rw [hRef]
      abel
    rw [he]
    exact addGood (addGood hJac (negGood hInverse)) (addGood hGrad (coeffPoly (constJet 2 a)))
  exact ⟨postGood (lift η).adjoint hOff,postGood I hOff⟩

end
end ColdStartV13.V0808GainChronologicalMatrixJets
#assert_standard_axioms ColdStartV13.V0808GainChronologicalMatrixJets.actual

#assert_standard_axioms ColdStartV13.V0808GainChronologicalMatrixJets.offset_actual

#assert_standard_axioms ColdStartV13.V0808GainChronologicalMatrixJets.coefficient_bounds
