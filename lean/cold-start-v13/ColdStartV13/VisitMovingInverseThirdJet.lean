import ColdStartV13.GainActualForwardClock
import ColdStartV13.VisitContinuousReadoutGrowth
namespace ColdStartV13.VisitMovingInverse
open Set Filter ContinuousLinearMap
open scoped Topology
noncomputable section
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- At a moving chart, reconstruct the full inverse space/time jet from
the exact invertible fibre. No time regularity of the inverse is assumed. -/
theorem moving_inverse_third_jet (B : P×E → E) (hB : ContDiff ℝ 3 B)
    (p : P) (z : E) (e : E ≃ E) (he : ∀ y, e y = B (p,y))
    (hI : DifferentiableAt ℝ e.symm (e z)) :
    ∃ I : P×E → E, I (p,B (p,z)) = z ∧
      (∀ᶠ y in 𝓝 (p,B (p,z)), B (y.1,I y) = y.2) ∧
      ContDiffAt ℝ 3 I (p,B (p,z)) ∧
      ∀ (dp : P) (db : E), fderiv ℝ I (p,B (p,z)) (dp,db) =
        fderiv ℝ e.symm (e z) (db-fderiv ℝ B (p,z) (dp,0)) := by
  let D := fderiv ℝ B (p,z)
  let Z := D.comp (inr ℝ P E)
  let T := D.comp (inl ℝ P E)
  let S := fderiv ℝ e.symm (e z)
  have hD : HasFDerivAt B D (p,z) := (hB.differentiable (by norm_num) _).hasFDerivAt
  have hP : HasFDerivAt (fun y : E => (p,y)) (inr ℝ P E) z := (hasFDerivAt_const p z).prodMk (hasFDerivAt_id z)
  have hZ : HasFDerivAt e Z z := (hD.comp z hP).congr_of_eventuallyEq (Eventually.of_forall he)
  have hS : HasFDerivAt e.symm S (e z) := hI.hasFDerivAt
  have hLS : S.comp Z = ContinuousLinearMap.id ℝ E := by
    have h := hS.comp z hZ
    have hh : HasFDerivAt (fun a : E => a) (S.comp Z) z :=
      h.congr_of_eventuallyEq (Eventually.of_forall (fun a => (e.symm_apply_apply a).symm))
    exact hh.unique (hasFDerivAt_id z)
  have hRS : Z.comp S = ContinuousLinearMap.id ℝ E := by
    have hZ' : HasFDerivAt e Z (e.symm (e z)) := by simpa using hZ
    have h := hZ'.comp (e z) hS
    have hh : HasFDerivAt (fun a : E => a) (Z.comp S) (e z) :=
      h.congr_of_eventuallyEq (Eventually.of_forall (fun a => (e.apply_symm_apply a).symm))
    exact hh.unique (hasFDerivAt_id (e z))
  let J : E ≃L[ℝ] E := {
    toLinearEquiv := {
      toLinearMap := Z.toLinearMap
      invFun := S
      left_inv := fun x => congrArg (fun L : E →L[ℝ] E => L x) hLS
      right_inv := fun y => congrArg (fun L : E →L[ℝ] E => L y) hRS }
    continuous_toFun := Z.continuous
    continuous_invFun := S.continuous }
  let K := (ContinuousLinearEquiv.refl ℝ P).skewProd J T
  let F := fun u : P×E => (u.1,B u)
  have hF : ContDiff ℝ 3 F := contDiff_fst.prodMk hB
  have hK : HasFDerivAt F K.toContinuousLinearMap (p,z) := by
    have hh := hasFDerivAt_fst.prodMk hD
    apply hh.congr_fderiv
    apply ContinuousLinearMap.ext
    intro y
    change (y.1,D y) = (y.1,Z y.2+T y.1)
    congr 1
    change D y = D (0,y.2)+D (y.1,0)
    rw [← map_add]
    simp
  have hK' := hF.contDiffAt.hasStrictFDerivAt' hK (by norm_num)
  let G := hF.contDiffAt.localInverse hK (by norm_num)
  let I := fun y : P×E => (G y).2
  have hG : ContDiffAt ℝ 3 G (F (p,z)) := hF.contDiffAt.to_localInverse hK (by norm_num)
  have hGI : HasFDerivAt G K.symm.toContinuousLinearMap (F (p,z)) := hK'.to_localInverse.hasFDerivAt
  have hG₀ : G (F (p,z)) = (p,z) := hK'.localInverse_apply_image
  have hG' : ∀ᶠ y in 𝓝 (F (p,z)), F (G y) = y := hK'.eventually_right_inverse
  refine ⟨I,congrArg Prod.snd hG₀,?_, contDiffAt_snd.comp _ hG,?_⟩
  · filter_upwards [hG'] with y hy
    have h₁ : (G y).1 = y.1 := (congrArg Prod.fst hy : (F (G y)).1 = y.1)
    have h₂ : B (G y) = y.2 := congrArg Prod.snd hy
    rw [← h₁]
    exact h₂
  · intro dp db
    have hI' : HasFDerivAt I ((snd ℝ P E).comp K.symm.toContinuousLinearMap) (p,B (p,z)) :=
      hasFDerivAt_snd.comp _ hGI
    rw [hI'.fderiv]
    rfl
end
end ColdStartV13.VisitMovingInverse
#print axioms ColdStartV13.VisitMovingInverse.moving_inverse_third_jet

