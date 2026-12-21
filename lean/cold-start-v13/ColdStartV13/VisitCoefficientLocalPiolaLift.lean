import ColdStartV13.VisitCoefficientPairPiola
import ColdStartV13.VisitCoefficientInitialPiolaLift
namespace ColdStartV13.VisitCoefficientLocalPiolaLift
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.VisitCoefficientZeroAdjoint ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitFreshPhysicalTriple ColdStartV13.VisitFreshPiola
open ColdStartV13.VisitScheduledPhysicalScore ColdStartV13.VisitScoreBlockCoordinates
open ColdStartV13.VisitCoefficientPairPiola ColdStartV13.VisitInverseScoreBanks
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Option Bool×Fin d)
local notation "Y" => X×(X×X)

def scaled (r : ℝ) : Y→L[ℝ]W :=
  threeBlock.comp ((r⁻¹ • ContinuousLinearMap.fst ℝ X (X×X)).prod (ContinuousLinearMap.snd ℝ X (X×X)))
def direction (r : ℝ) (h : W) : Y := (projectBlock none h,r⁻¹ • R d h)

theorem scaled_dir (r : ℝ) (h : W) : scaled r (direction r h)=r⁻¹ • h := by
  ext ⟨b,k⟩
  rcases b with _|b
  · simp [scaled,threeBlock,direction,R]
  · cases b <;> simp [scaled,threeBlock,direction,R]

theorem R_scaled (r : ℝ) (y : Y) : R d (scaled r y)=y.2 := by
  apply Prod.ext <;> simp [scaled,R]

theorem R_C (r : ℝ) (h : W) : R d (C none r h)=R d h := by
  apply Prod.ext <;> ext i <;> simp [R,projectBlock,C_apply]

theorem phiR (P : W→W) (k : Option Bool×Fin d) {r : ℝ} (hr : 0<r) (z : W) :
    R d (phi (physicalN none r P) k z)=R d (E₀ (fderiv ℝ P) z (r⁻¹ • basisDir k)) := by
  unfold phi physicalN
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
      map_smulₛₗ, starRingEnd_apply, star_trivial, C_adjoint]
  change R d (C none r (E₀ (fderiv ℝ P) z (C none r⁻¹ (r⁻¹ • C none r (basisDir k)))))=_
  have hcancel : C none r⁻¹ (C none r (basisDir k))=basisDir k := by
    rw [←ContinuousLinearMap.comp_apply,C_comp_C,inv_mul_cancel₀ hr.ne',C_one,ContinuousLinearMap.id_apply]
  rw [map_smul,hcancel,R_C]

/-- Exact normalized two-noise Piola lift: x is physical, not the scaled center coordinate. -/
theorem actual (P : W→W) (hP : Differentiable ℝ P) (e : W≃ₜW)
    (he : ∀ z,e z=z+P z) (hd : Differentiable ℝ e) (hd' : Differentiable ℝ e.symm)
    (ψ : Y→X×X) (hψ : Differentiable ℝ ψ) (hj : ∀y,(jac ψ y).det≠0)
    {r : ℝ} (hr : 0<r) (hchart : ∀y,e (scaled r y)=scaled r (y.1,ψ y)) (y : Y) (k : Option Bool×Fin d) :
    R d (phi (physicalN none r P) k (scaled r y))=
     (lift ψ y (direction r (basisDir k))).2-(direction r (basisDir k)).2 := by
  let h : W := r⁻¹ • basisDir k
  let v := direction r (basisDir k)
  let T := scaled r y
  let D := fderiv ℝ e T
  let J := fderiv ℝ e.symm (e T)
  have h1 : J.comp D=ContinuousLinearMap.id ℝ W := by
    have hc := ((hd' (e T)).hasFDerivAt.comp T (hd T).hasFDerivAt).fderiv
    rw [show (⇑e.symm ∘ ⇑e)=id from funext e.symm_apply_apply, fderiv_id] at hc
    exact hc.symm
  have h2 : D.comp J=ContinuousLinearMap.id ℝ W := by
    have hc := ((hd (e.symm (e T))).hasFDerivAt.comp (e T) (hd' (e T)).hasFDerivAt).fderiv
    rw [show (⇑e ∘ ⇑e.symm)=id from funext e.apply_symm_apply,fderiv_id,e.symm_apply_apply] at hc
    exact hc.symm
  have hDe : A (fderiv ℝ P) T=D := by
    have hc := ((hasFDerivAt_id T).add (hP T).hasFDerivAt).fderiv
    rw [show (id+P)=(⇑e) from funext (fun z=>(he z).symm)] at hc
    exact hc.symm
  let e' : (W→L[ℝ]W)ˣ := ⟨D,J,h2,h1⟩
  have hi : Ring.inverse D=J := Ring.inverse_unit e'
  let g := fun z : Y=>(z.1,ψ z)
  let G := (ContinuousLinearMap.fst ℝ X (X×X)).prod (fderiv ℝ ψ y)
  have hG : HasFDerivAt g G y := (ContinuousLinearMap.fst ℝ X (X×X)).hasFDerivAt.prodMk (hψ y).hasFDerivAt
  have HH : D.comp (scaled r)=(scaled r).comp G := by
    have hH := ((hd T).hasFDerivAt.comp y (scaled r).hasFDerivAt).fderiv
    rw [show (⇑e ∘ ⇑(scaled (d:=d) r))=scaled r ∘ g from funext hchart,((scaled r).hasFDerivAt.comp y hG).fderiv] at hH
    exact hH.symm
  have hg : G (lift ψ y v)=v := Prod.ext rfl (lift_right ψ y v (hj y))
  have hraw := congrArg (fun A : Y→L[ℝ]W => A (lift ψ y v)) HH
  simp only [ContinuousLinearMap.comp_apply,hg] at hraw
  have hin := congrArg J hraw
  change J (D (scaled r (lift ψ y v)))=J (scaled r v) at hin
  rw [←ContinuousLinearMap.comp_apply,h1,ContinuousLinearMap.id_apply,show scaled r v=h from scaled_dir r _] at hin
  rw [phiR P k hr]
  change R d (Ring.inverse (A (fderiv ℝ P) T) h-h)=_
  rw [hDe,hi,←hin,map_sub,R_scaled,show h=scaled r v from (scaled_dir r _).symm,R_scaled]
end
end ColdStartV13.VisitCoefficientLocalPiolaLift
#print axioms ColdStartV13.VisitCoefficientLocalPiolaLift.actual

