import ColdStartV13.VisitCoefficientScoreSmooth
import ColdStartV13.ClockActualAxisReadout
import ColdStartV13.ClockActualJointSkew
/-! Use one canonical scalar time solution simultaneously at all centers.
The W-inverse times x-Jacobian is analytic jointly; substituting a frozen
center changes none of the required restricted directions. -/
namespace ColdStartV13.VisitCoefficientOrbitMatrix
open Set Filter MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ClockFittedAllSlots
open ColdStartV13.ClockActualJointSkew ColdStartV13.ClockActualAxisReadout
open scoped ContDiff
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "W" => V (Option Bool×I)
local notation "Op" => X→L[ℝ]X
def dW (A : X×X→X) (z : X×X) : Op := (fderiv ℝ A z).comp (ContinuousLinearMap.inr ℝ X X)
def dX (A : X×X→X) (z : X×X) : Op := (fderiv ℝ A z).comp (ContinuousLinearMap.inl ℝ X X)
def mat (A : X×X→X) (z : X×X) : Op := -((Ring.inverse (dW A z)).comp (dX A z))
omit [DecidableEq I] in
theorem coordinate (A : X×X→X) (hA : ContDiff ℝ ω A) (x w : X) :
    dW A (x,w)=fderiv ℝ (fun z=>A (x,z)) w ∧ dX A (x,w)=centerJac A x w := by
  let iW := ContinuousLinearMap.inr ℝ X X
  let iX := ContinuousLinearMap.inl ℝ X X
  have hw : HasFDerivAt (fun b : X=>(x,b)) iW w := by
    have hh := (iW.hasFDerivAt (x:=w)).add_const (x,0)
    simpa [iW,ContinuousLinearMap.inr_apply] using hh
  have hx : HasFDerivAt (fun b : X=>(b,w)) iX x := by
    have hh := (iX.hasFDerivAt (x:=x)).add_const (0,w)
    simpa [iX,ContinuousLinearMap.inl_apply] using hh
  have hd := (hA.differentiable (by simp) (x,w)).hasFDerivAt
  exact ⟨(hd.comp w hw).fderiv.symm,(hd.comp x hx).fderiv.symm⟩

omit [DecidableEq I] in
theorem inverse (A : X×X→X) (hA : ContDiff ℝ ω A) (z : X×X) (φ : X≃X) (hφ : ∀ w,φ w=A (z.1,w))
    (hs : Differentiable ℝ φ) (hsi : Differentiable ℝ φ.symm) :
    IsUnit (dW A z) ∧ Ring.inverse (dW A z)=fderiv ℝ φ.symm (φ z.2) := by
  have h₁ : dW A z=fderiv ℝ φ z.2 := by rw [funext hφ];exact (coordinate A hA z.1 z.2).1
  let J := dW A z
  let R := fderiv ℝ φ.symm (φ z.2)
  have h₃ : (⇑φ.symm ∘ ⇑φ)=id := funext φ.symm_apply_apply
  have h₄ : (⇑φ ∘ ⇑φ.symm)=id := funext φ.apply_symm_apply
  have h₅ := ((hsi (φ z.2)).hasFDerivAt.comp z.2 (hs z.2).hasFDerivAt).fderiv
  rw [h₃,fderiv_id,←h₁] at h₅
  have hr : HasFDerivAt (⇑φ) J (φ.symm (φ z.2)) := by
    rw [φ.symm_apply_apply];change HasFDerivAt (⇑φ) (dW A z) z.2;rw [h₁];exact (hs z.2).hasFDerivAt
  have h₆ := (hr.comp (φ z.2) (hsi (φ z.2)).hasFDerivAt).fderiv
  rw [h₄,fderiv_id] at h₆
  let U : Opˣ := ⟨J,R,h₆.symm,h₅.symm⟩
  exact ⟨⟨U,rfl⟩,Ring.inverse_unit U⟩

omit [DecidableEq I] in
theorem mat_formula (A : X×X→X) (hA : ContDiff ℝ ω A) (x w : X) (φ : X≃X) (hφ : ∀ v,φ v=A (x,v))
    (hs : Differentiable ℝ φ) (hsi : Differentiable ℝ φ.symm) :
    mat A (x,w) = -((fderiv ℝ φ.symm (φ w)).comp (centerJac A x w)) := by
  rw [mat,(inverse A hA (x,w) φ hφ hs hsi).2,(coordinate A hA x w).2]

omit [DecidableEq I] in
theorem mat_smooth (A : X×X→X) (hA : ContDiff ℝ ω A)
    (hphi : ∀ x,∃ φ : X≃X,(∀ v,φ v=A (x,v)) ∧ Differentiable ℝ φ ∧ Differentiable ℝ φ.symm) :
    ContDiff ℝ ω (mat A) := by
  have hu (z : X×X) : IsUnit (dW A z) := by
    obtain ⟨φ,he,hs,hsi⟩ := hphi z.1
    exact (inverse A hA z φ he hs hsi).1
  have hW : ContDiff ℝ ω (dW A) := (hA.fderiv_right (by simp)).clm_comp contDiff_const
  have hX : ContDiff ℝ ω (dX A) := (hA.fderiv_right (by simp)).clm_comp contDiff_const
  have hJ : ContDiff ℝ ω (fun z=>Ring.inverse (dW A z)) := by
    apply contDiff_iff_contDiffAt.mpr;intro z
    obtain ⟨u,hu⟩ := hu z
    have hh : ContDiffAt ℝ ω Ring.inverse (dW A z) := hu ▸ contDiffAt_ringInverse ℝ u
    exact hh.comp z hW.contDiffAt
  exact (hJ.clm_comp hX).neg

def nativeSkew (A : X×X→X) (r : ℝ) (z : W) : W→L[ℝ]W :=
  jointSkew (fun w=>mat A (r • projectBlock none z,w)) z

omit [DecidableEq I] in
theorem skew_smooth (A : X×X→X) (hM : ContDiff ℝ ω (mat A)) (r : ℝ) :
    ContDiff ℝ ω (nativeSkew A r) := by
  let J := fun z : W=>mat A (r • projectBlock none z,projectBlock (some false) z)
  have hJ : ContDiff ℝ ω J := hM.comp (((projectBlock (ι:=I) (none : Option Bool)).contDiff.const_smul r).prodMk
    (projectBlock (ι:=I) (some false)).contDiff)
  exact ((blockCLM (I:=I) (some false) (some true)).contDiff.comp hJ).sub
    ((blockCLM (I:=I) (some true) (some false)).contDiff.comp (realAdj.contDiff.comp hJ))

def corrected (δ : ℝ) (P : W→W) (K : W→W→L[ℝ]W) (z : W) :=
  δ • ((fderiv ℝ (fun x=>x+P x) z).comp (K z))

omit [DecidableEq I] in
theorem corrected_smooth (δ : ℝ) (P : W→W) (K : W→W→L[ℝ]W) (hP : ContDiff ℝ ω P)
    (hK : ContDiff ℝ ω K) : ContDiff ℝ ω (corrected δ P K) :=
  (((contDiff_id.add hP).fderiv_right (by simp)).clm_comp hK).const_smul δ

omit [DecidableEq I] in
theorem frozen (δ r : ℝ) (P : W→W) (A : X×X→X) (x : X) (z : W) (h : r • projectBlock none z=x) :
    corrected δ P (nativeSkew A r) z=corrected δ P (jointSkew (fun w=>mat A (x,w))) z := by
  simp only [corrected,nativeSkew,h]
end
end ColdStartV13.VisitCoefficientOrbitMatrix
#print axioms ColdStartV13.VisitCoefficientOrbitMatrix.mat_smooth
#print axioms ColdStartV13.VisitCoefficientOrbitMatrix.skew_smooth
