import ColdStartV13.VisitStackFiniteJetEnvelope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

namespace ColdStartV13.VisitStackCompactInverseJets
open Set ContinuousLinearMap
open scoped ContDiff
noncomputable section
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
local notation "Op" => S→L[ℝ]S

theorem isUnit_in_ball {D : Op} (hd : ‖D-(1:Op)‖<1) : IsUnit D := by
  have h₀ : ‖(1:Op)-D‖<1 := by simpa only [norm_sub_rev] using hd
  have h := isUnit_one_sub_of_norm_lt_one h₀
  have he : (1:Op)-(1-D)=D := by abel
  rwa [he] at h

theorem inverse_contDiff_ball :
    ContDiffOn ℝ ω (Ring.inverse : Op→Op) (Metric.ball (1:Op) (3/4)) := by
  intro D hD
  have h₀ : ‖D-(1:Op)‖<1 := by
    rw [←dist_eq_norm]
    exact (show dist D 1<3/4 from hD).trans (by norm_num)
  obtain ⟨u,e⟩ := isUnit_in_ball h₀
  exact (e ▸ contDiffAt_ringInverse ℝ u).contDiffWithinAt

/-- Arbitrarily many derivatives of the true operator inverse are
uniformly bounded on the closed near-identity ball: the ball is
compact in the actual finite physical array, and strictly inside
the invertible region. This is a qualitative bound only. -/
theorem bounded_inverse_jet [FiniteDimensional ℝ S] (n : ℕ) :
    ∃ C : ℝ, 1≤C ∧ ∀ D∈Metric.closedBall (1:Op) (1/2),
      ‖iteratedFDeriv ℝ n (Ring.inverse : Op→Op) D‖≤C := by
  let K := Metric.closedBall (1:Op) (1/2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hC : ContinuousOn (fun D : Op=>‖iteratedFDeriv ℝ n (Ring.inverse : Op→Op) D‖) K := by
    apply ContinuousOn.norm
    intro D hD
    have h₀ : ‖D-(1:Op)‖<1 := by
      have hh : dist D 1≤1/2 := hD
      rw [dist_eq_norm] at hh
      exact hh.trans_lt (by norm_num)
    obtain ⟨u,e⟩ := isUnit_in_ball h₀
    have hA : ContDiffAt ℝ ω (Ring.inverse : Op→Op) D := e ▸ contDiffAt_ringInverse ℝ u
    exact (hA.continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨C,hB⟩ := (hK.image_of_continuousOn hC).bddAbove
  exact ⟨max 1 C,le_max_left _ _,fun D hD=>
    (hB ⟨D,hD,rfl⟩).trans (le_max_right _ _)⟩

/-- The differential of the exact near-id inverse really is the
ordinary operator inverse at the corresponding original point. -/
theorem actual_inverse_fderiv (e : S≃S) (P : S→S)
    (he : ∀ x,e x=x+P x) (hd : Differentiable ℝ P) (hi : Differentiable ℝ e.symm)
    (hsmall : ∀ x,‖fderiv ℝ P x‖≤1/2) (y : S) :
    fderiv ℝ e.symm y=Ring.inverse (ContinuousLinearMap.id ℝ S+fderiv ℝ P (e.symm y)) := by
  let x := e.symm y
  let A := ContinuousLinearMap.id ℝ S+fderiv ℝ P x
  let B := fderiv ℝ e.symm y
  have hA : fderiv ℝ e x=A := by
    have e₀ : (e:S→S)=(fun x=>x+P x) := funext he
    rw [e₀]
    exact ((hasFDerivAt_id x).add (hd x).hasFDerivAt).fderiv
  have hd' : DifferentiableAt ℝ (e:S→S) x := by
    rw [show (e:S→S)=(fun x=>x+P x) from funext he]
    exact differentiableAt_id.add (hd x)
  have h := fderiv_comp y hd' (hi y)
  have hfun : ((e:S→S) ∘ e.symm)=id := funext e.apply_symm_apply
  change fderiv ℝ ((e:S→S) ∘ (e.symm:S→S)) y = (fderiv ℝ (e:S→S) x).comp B at h
  rw [hfun,fderiv_id,hA] at h
  have hu : IsUnit A := by
    apply isUnit_in_ball
    change ‖(ContinuousLinearMap.id ℝ S+fderiv ℝ P x)-ContinuousLinearMap.id ℝ S‖<1
    rw [add_sub_cancel_left]
    exact (hsmall x).trans_lt (by norm_num)
  have hInv : Ring.inverse A*A=1 := Ring.inverse_mul_cancel _ hu
  change B=Ring.inverse A
  have hAB : A*B=1 := h.symm
  calc
    B = (Ring.inverse A*A)*B := by rw [hInv,one_mul]
    _ = Ring.inverse A*(A*B) := mul_assoc ..
    _ = Ring.inverse A := by rw [hAB,mul_one]

#print axioms bounded_inverse_jet
#print axioms actual_inverse_fderiv
end
end ColdStartV13.VisitStackCompactInverseJets
