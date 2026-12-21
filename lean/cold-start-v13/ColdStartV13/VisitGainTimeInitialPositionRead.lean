import ColdStartV13.VisitGainTimeInitialPositionLag

/-! The native false-row lift is the ordinary tested position
covector on the original array, with the same physical Gaussian
position-lag vector already priced in the initial score budget. -/
namespace ColdStartV13.VisitGainTimeInitialPositionRead
open Finset ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitCoefficientInitialPiolaLift (split)
open ColdStartV13.VisitCoefficientInitialPiola (tape)
open ColdStartV13.VisitCoefficientInitialNativeLag (Matches logChart)
open ColdStartV13.VisitCoefficientInitialZeroFibre (gaussianScore)
open ColdStartV13.VisitFreshOutputEnergy (liftMap liftMap_apply)
open ColdStartV13.ImplicitRowBlockLift (projectBlock projectBlock_basis)
open ColdStartV13.VisitGainTimeInitialPositionLag (position)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem actual (C : Data d) {t : ℝ} (ht : t∈Set.Icc 0 (1/2))
    (θ : X→X≃ᵐX) (hθ : Matches C t θ) (x z₀ zβ v : X) (s : ℝ) :
    let K := liftMap (fun q : X×X=>θ q.1 q.2) (x,z₀)
    let M := fderiv ℝ (logChart C t θ) (x,z₀)
    M (K (v,0))+s*inner ℝ zβ (K (v,0)).2=inner ℝ (position C t x s z₀ zβ) v := by
  intro K M
  let I := inl ℝ X X
  let S := snd ℝ X X
  let L : X→L[ℝ]ℝ := (M.comp K).comp I+s • (innerSL ℝ zβ).comp ((S.comp K).comp I)
  have hL (w : X) : L w=M (K (w,0))+s*inner ℝ zβ (K (w,0)).2 := rfl
  have hV (i : Fin d) : split (basisDir (false,i))=(basisDir i,0) := by
    change (projectBlock false (basisDir (false,i)),projectBlock true (basisDir (false,i)))=_
    simp [projectBlock_basis]
  have hRow (i : Fin d) : L (basisDir i)=position C t x s z₀ zβ i := by
    have hR : M (K (split (basisDir (false,i))))=gaussianScore C t x z₀ (false,i) :=
      (VisitCoefficientInitialNativeLag.row C ht hθ (false,i) x z₀).symm
    have hT : (K (split (basisDir (false,i)))).2-(split (basisDir (false,i))).2=
        tape (VisitCoefficientConcreteInitial.matrix C t) (false,i) x z₀ := by
      change (liftMap (fun q : X×X=>θ q.1 q.2) (x,z₀) (split (basisDir (false,i)))).2-_=_
      rw [liftMap_apply]
      exact (VisitCoefficientInitialNativeLag.tape_eq C ht hθ (false,i) x z₀).symm
    rw [hV] at hR hT
    change (K (basisDir i,0)).2 - 0 = _ at hT
    rw [sub_zero] at hT
    calc
      _ = gaussianScore C t x z₀ (false,i)+
          s*inner ℝ zβ (tape (VisitCoefficientConcreteInitial.matrix C t) (false,i) x z₀) := by
        rw [hL,hR,hT]
      _ = _ := rfl
  have hX : ∑ j : Fin d,v j • basisDir j=v := by
    simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,basisDir]
      using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  rw [←hL,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  calc
    L v=L (∑ j : Fin d,v j • basisDir j) := congrArg L hX.symm
    _=∑ j : Fin d,v j*position C t x s z₀ zβ j := by rw [map_sum]; simp only [map_smul,hRow,smul_eq_mul]
    _=_:=by simp only [Pi.star_apply,star_trivial]

#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialPositionRead

