import ColdStartV13.VisitCoefficientInitialZeroFibre
import ColdStartV13.VisitFreshScheduledLag
import ColdStartV13.VisitFreshPhysicalSplit
namespace ColdStartV13.VisitCoefficientInitialPiolaLift
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitCoefficientZeroAdjoint ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitFreshPhysicalSplit ColdStartV13.VisitFreshPiola
open ColdStartV13.VisitScheduledPhysicalScore ColdStartV13.VisitScoreBlockCoordinates
open ColdStartV13.VisitInverseScoreBanks
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Bool×Fin d)
local notation "Y" => X×X

def split (a : W) : Y := (projectBlock false a, projectBlock true a)
theorem rejoin (a : W) : twoBlock (split a)=a := by
  ext ⟨b,k⟩
  cases b <;> simp [twoBlock,split]

theorem phi_eq (P : W→W) (k : Bool×Fin d) (y : W) :
    phi (physicalN false 1 P) k y=E₀ (fderiv ℝ P) y (basisDir k) := by
  simp [phi,physicalN,C_one]

theorem inverse_effect (P : W→W) (hP : Differentiable ℝ P) (e : W ≃ₜ W)
    (he : ∀ y,e y=y+P y) (hd : Differentiable ℝ e) (hd' : Differentiable ℝ e.symm)
    (ψ : Y→X) (hψ : Differentiable ℝ ψ) (hj : ∀y,(jac ψ y).det≠0)
    (hchart : ∀y,e (twoBlock y)=twoBlock (y.1,ψ y))
    (y : Y) (h : W) :
    let v := split h
    E₀ (fderiv ℝ P) (twoBlock y) h=twoBlock (lift ψ y v)-h := by
  intro v
  let T := twoBlock y
  let D := fderiv ℝ e T
  let J := fderiv ℝ e.symm (e T)
  have h1 : J.comp D=ContinuousLinearMap.id ℝ W := by
    have hc := ((hd' (e T)).hasFDerivAt.comp T (hd T).hasFDerivAt).fderiv
    rw [show (⇑e.symm ∘ ⇑e)=id from funext e.symm_apply_apply, fderiv_id] at hc
    exact hc.symm
  have h2 : D.comp J=ContinuousLinearMap.id ℝ W := by
    have hc := ((hd (e.symm (e T))).hasFDerivAt.comp (e T) (hd' (e T)).hasFDerivAt).fderiv
    rw [show (⇑e ∘ ⇑e.symm)=id from funext e.apply_symm_apply, fderiv_id, e.symm_apply_apply] at hc
    exact hc.symm
  have hDe : A (fderiv ℝ P) T=D := by
    have hc := ((hasFDerivAt_id T).add (hP T).hasFDerivAt).fderiv
    rw [show (id+P)=(⇑e) from funext (fun y=>(he y).symm)] at hc
    exact hc.symm
  let e' : (W→L[ℝ]W)ˣ := ⟨D,J,h2,h1⟩
  have hi : Ring.inverse D=J := Ring.inverse_unit e'
  let g := fun z : Y=>(z.1,ψ z)
  let G := (ContinuousLinearMap.fst ℝ X X).prod (fderiv ℝ ψ y)
  have hG : HasFDerivAt g G y := (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.prodMk (hψ y).hasFDerivAt
  have HH : D.comp twoBlock=twoBlock.comp G := by
    have hH := ((hd T).hasFDerivAt.comp y twoBlock.hasFDerivAt).fderiv
    rw [show (⇑e ∘ ⇑(twoBlock (ι:=Fin d)))=twoBlock ∘ g from funext hchart,(twoBlock.hasFDerivAt.comp y hG).fderiv] at hH
    exact hH.symm
  have hg : G (lift ψ y v)=v := Prod.ext rfl (lift_right ψ y v (hj y))
  have hraw := congrArg (fun A : Y→L[ℝ]W => A (lift ψ y v)) HH
  simp only [ContinuousLinearMap.comp_apply,hg] at hraw
  have hin := congrArg J hraw
  change J (D (twoBlock (lift ψ y v)))=J (twoBlock v) at hin
  rw [←ContinuousLinearMap.comp_apply,h1,ContinuousLinearMap.id_apply,show twoBlock v=h from rejoin h] at hin
  change (Ring.inverse (A (fderiv ℝ P) T)) h-h=_
  rw [hDe,hi,hin]

end
end ColdStartV13.VisitCoefficientInitialPiolaLift
#print axioms ColdStartV13.VisitCoefficientInitialPiolaLift.inverse_effect

