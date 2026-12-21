import ColdStartV13.VisitScheduledInverseScore
namespace ColdStartV13.VisitScoreBlockCoordinates
open Set ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitInverseScoreBanks
open scoped ContDiff
noncomputable section
variable {B ι : Type} [Fintype B] [Fintype ι] [DecidableEq B]
local notation "W" => V (B×ι)
local notation "Op" => W→L[ℝ]W
def Q (b : B) : Op := (includeBlock b).comp (projectBlock b)
def C (b : B) (s : ℝ) : Op := ContinuousLinearMap.id ℝ W+(s-1) • Q b

theorem Q_apply (b : B) (v : W) (i : B×ι) : (Q b v) i=if i.1=b then v i else 0 := by
  rcases i with ⟨j,k⟩
  by_cases h : j=b
  · subst j
    simp [Q]
  · simp [Q,h]

theorem C_apply (b : B) (s : ℝ) (v : W) (i : B×ι) : (C b s v) i=(if i.1=b then s else 1)*v i := by
  change v i+(s-1)*(Q b v) i=_
  rw [Q_apply]
  split <;> ring

theorem C_comp_C (b : B) (s t : ℝ) : (C (ι:=ι) b s).comp (C b t)=C b (s*t) := by
  ext v i
  simp only [comp_apply,C_apply]
  split <;> ring

theorem C_one (b : B) : C (ι:=ι) b 1=ContinuousLinearMap.id ℝ W := by
  ext v i
  simp [C_apply]

theorem C_adjoint (b : B) (s : ℝ) : (C (ι:=ι) b s).adjoint=C b s := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro x y
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [C_apply]
  ring

/-- Coordinate normalization does not spend any factor on the centre row,
because the fitted correction has identically zero centre output. -/
theorem zero_center_inverse (P : W→W) (hP : ContDiff ℝ ω P)
    (hsmall : ∀ z,‖fderiv ℝ P z‖≤1/2) (b : B) (zeroP : ∀ z,Q b (P z)=0) (z : W) :
    (Q b).comp (E₀ (fderiv ℝ P) z)=0 := by
  let K := fderiv ℝ P
  have hK : ContDiff ℝ 2 K := hP.fderiv_right (by simp)
  have hQK : (Q b).comp (K z)=0 := by
    have ht := ((Q (ι:=ι) b).hasFDerivAt.comp z ((hP.differentiable (by simp)) z).hasFDerivAt).fderiv
    have e : Q b ∘ P=fun _=>0 := funext zeroP
    rw [e] at ht
    have hc := (hasFDerivAt_const (𝕜:=ℝ) (0:W) z).fderiv
    rw [hc] at ht
    exact ht.symm
  have hj := (inverse_facts K hK hsmall).2.2.1 z
  have ht : (Q b).comp (A K z)=Q b := by simp [A,comp_add,hQK]
  have hqj : (Q b).comp (J K z)=Q b := by
    calc
      _=((Q b).comp (A K z)).comp (J K z) := by rw [ht]
      _=(Q b).comp ((A K z).comp (J K z)) := rfl
      _=_ := by rw [hj,comp_id]
  simp [E₀,comp_sub,hqj,K]

/-- Nonzero columns of the adjoint lie in the Gaussian blocks only, and
the physical pair (h_x,h_A/r) is exactly the normalized adjoint used above. -/
theorem normalized_physical (D : Op) (b : B) {r : ℝ} (hr : 0<r) (hD : (Q b).comp D=0) :
    let physicalDeviation := ((C b r).comp D).comp (C b r⁻¹)
    let normalizeOutput := r⁻¹ • C (ι:=ι) b r
    normalizeOutput.comp physicalDeviation.adjoint=r⁻¹ • D.adjoint := by
  intro phy L
  have e : (C b r).comp D=D := by
    rw [C,add_comp,smul_comp,hD,id_comp]
    ext v i
    simp
  have e₁ : (C (ι:=ι) b r).comp (C b r⁻¹)=ContinuousLinearMap.id ℝ W := by
    rw [C_comp_C,mul_inv_cancel₀ hr.ne',C_one]
  change (r⁻¹ • C b r).comp (((C b r).comp D).comp (C b r⁻¹)).adjoint=_
  rw [e,adjoint_comp,C_adjoint,smul_comp,←comp_assoc,e₁,id_comp]

end
end ColdStartV13.VisitScoreBlockCoordinates
#print axioms ColdStartV13.VisitScoreBlockCoordinates.normalized_physical
#print axioms ColdStartV13.VisitScoreBlockCoordinates.zero_center_inverse
