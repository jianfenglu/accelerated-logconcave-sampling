import ColdStartV13.VisitImpulseNativeLagBill

namespace ColdStartV13.VisitImpulseJointLagContinuity
open ContinuousLinearMap ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitImpulseNativeLagBill ColdStartV13.VisitImpulseNativeClockEnvelope
open ColdStartV13.LocalZeroGainLag ColdStartV13.LocalZeroGainBlock
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitImpulseFibreInverse
open scoped ContDiff NNReal
noncomputable section

section Partial
variable {A B E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fderiv_right (F : A×B→E) (hF : Differentiable ℝ F) (x : A) (z : B) :
    fderiv ℝ (fun y=>F (x,y)) z=(fderiv ℝ F (x,z)).comp (ContinuousLinearMap.inr ℝ A B) := by
  have hi : HasFDerivAt (fun a : B=>(x,a)) (ContinuousLinearMap.inr ℝ A B) z :=
    (hasFDerivAt_const (x:=z) x).prodMk (hasFDerivAt_id _)
  exact ((hF (x,z)).hasFDerivAt.comp z hi).fderiv
end Partial

variable {d : ℕ} {S : Type*} [TopologicalSpace S]
local notation "X" => Space d
local notation "B" => (X×X)
local notation "Op" => (B→L[ℝ]B)

theorem unit_fibre (A : B≃L[ℝ]B) : IsUnit A.toContinuousLinearMap := by
  have h₁ : A.toContinuousLinearMap*A.symm.toContinuousLinearMap=1 :=
    ContinuousLinearMap.ext A.apply_symm_apply
  have h₂ : A.symm.toContinuousLinearMap*A.toContinuousLinearMap=1 :=
    ContinuousLinearMap.ext A.symm_apply_apply
  exact ⟨⟨A,A.symm,h₁,h₂⟩,rfl⟩

theorem ref_continuous : Continuous (referenceCovector (E:=X)) := by
  unfold referenceCovector
  exact (((innerSL ℝ).continuous.comp continuous_fst).clm_comp continuous_const).add
    (((innerSL ℝ).continuous.comp continuous_snd).clm_comp continuous_const)

/-- Joint continuity of the exact clock covector when its genuine
fibre Jacobian is invertible. No distribution, integrability, score
moment, or numerical bound occurs. -/
theorem hhat_continuous (Φ : X×B→B) (hΦ : ContDiff ℝ 2 Φ)
    (hU : ∀ y : X×B,IsUnit (fderiv ℝ (fun z=>Φ (y.1,z)) y.2))
    (R : S→X×B) (hR : Continuous R) (pA : S→B→L[ℝ]ℝ) (hA : Continuous pA) :
    Continuous (fun a=>hhatCLM (fun z=>Φ ((R a).1,z)) (pA a) (R a).2) := by
  let J := fun y : X×B=>(fderiv ℝ Φ y).comp (ContinuousLinearMap.inr ℝ X B)
  let N := fun y : X×B=>Ring.inverse (J y)-1
  have hΦ' : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  have hJ : ContDiff ℝ 1 J :=
    (hΦ.fderiv_right (show (1:ℕ∞ω)+1≤2 by norm_num)).clm_comp contDiff_const
  have hN : ContDiff ℝ 1 N := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    have hu : IsUnit (J y) := by rw [show J y=fderiv ℝ (fun z=>Φ (y.1,z)) y.2 from
      (fderiv_right Φ hΦ' y.1 y.2).symm]; exact hU y
    obtain ⟨v,hv⟩ := hu
    have hi := contDiffAt_ringInverse (R:=Op) (n:=1) ℝ v
    rw [hv] at hi
    exact (hi.comp y hJ.contDiffAt).sub contDiffAt_const
  have hN' : Differentiable ℝ N := hN.differentiable one_ne_zero
  let D := fun y : X×B=>((fderiv ℝ N y).comp (ContinuousLinearMap.inr ℝ X B)).flip
  have hD : Continuous D :=
    (ContinuousLinearMap.flipₗᵢ ℝ B B B).continuous.comp
      ((hN.continuous_fderiv (by norm_num)).clm_comp continuous_const)
  let out := fun a : S=>referenceCovector (Φ (R a))-referenceCovector (R a).2-
    (referenceCovector (R a).2-pA a).comp (N (R a))+(traceCLM (E:=B)).comp (D (R a))
  have hRef := ref_continuous (d:=d)
  have hOut : Continuous out :=
    (((hRef.comp (hΦ.continuous.comp hR)).sub (hRef.comp (continuous_snd.comp hR))).sub
      (((hRef.comp (continuous_snd.comp hR)).sub hA).clm_comp (hN.continuous.comp hR))).add
      (continuous_const.clm_comp (hD.comp hR))
  have hEq : (fun a=>hhatCLM (fun z=>Φ ((R a).1,z)) (pA a) (R a).2)=out := by
    funext a
    have he : (fun z=>Ring.inverse (fderiv ℝ (fun v=>Φ ((R a).1,v)) z)-1)=
        (fun z=>N ((R a).1,z)) := by
      funext z
      exact congrArg (fun A : Op=>Ring.inverse A-1) (fderiv_right Φ hΦ' (R a).1 z)
    unfold hhatCLM
    rw [he]
    dsimp only
    rw [fderiv_right N hN' (R a).1 (R a).2]
  exact hEq.symm ▸ hOut

/-- Continuity base on the original zero-gain clock, using the
already checked native fibre inverse at every evaluation point. -/
theorem native_hhat_continuous {p : ℕ} {q L r : ℝ} (F : Frame p q L X)
    (hr : 0<r) (hr₁ : r≤1) (u : ℝ) {k : NNReal} (hk : k<1)
    (hLip : LipschitzWith k (correction F hr hr₁ u))
    (hF : ∀ t : ℝ,0<t→t≤1→ContDiff ℝ 2 (F.force t))
    (R : S→X×B) (hR : Continuous R) (pA : S→B→L[ℝ]ℝ) (hA : Continuous pA) :
    Continuous (fun a=>hhatCLM (fun z=>phi0 F hr hr₁ u ((R a).1,z)) (pA a) (R a).2) := by
  have hΦ : ContDiff ℝ 2 (phi0 F hr hr₁ u) :=
    contDiff_snd.sub (correction_contDiff F hr hr₁ u hF (by norm_num))
  have hU (y : X×B) : IsUnit (fderiv ℝ (fun z=>phi0 F hr hr₁ u (y.1,z)) y.2) := by
    obtain ⟨_,A,hA,_,_⟩ := native_local F hr hr₁ u hLip hk hF y.1 y.2
    exact hA ▸ unit_fibre A
  exact hhat_continuous (phi0 F hr hr₁ u) hΦ hU R hR pA hA

end
end ColdStartV13.VisitImpulseJointLagContinuity
#print axioms ColdStartV13.VisitImpulseJointLagContinuity.hhat_continuous
#print axioms ColdStartV13.VisitImpulseJointLagContinuity.native_hhat_continuous

