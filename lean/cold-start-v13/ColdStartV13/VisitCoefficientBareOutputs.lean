import ColdStartV13.VisitCoefficientLocalBareSmooth
import ColdStartV13.VisitCoefficientLocalBareDirection

namespace ColdStartV13.VisitCoefficientBareOutputs
open ContinuousLinearMap Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitLocalMomentumTableEnergy ColdStartV13.VisitLocalLagTableEnergy
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Option Bool×Fin d)

def lagPack (d : ℕ) : LagSpace (Space d)→L[ℝ]V (Option Bool×Fin d) :=
  let O := (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Marks (Space d))).toContinuousLinearMap
  let Q := (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).toContinuousLinearMap
  let A := (ContinuousLinearMap.fst ℝ (Space d) (Marks (Space d))).comp O
  let B := Q.comp ((ContinuousLinearMap.snd ℝ (Space d) (Marks (Space d))).comp O)
  (includeBlock none).comp A+(includeBlock (some false)).comp
    ((ContinuousLinearMap.fst ℝ (Space d) (Space d)).comp B)+(includeBlock (some true)).comp
    ((ContinuousLinearMap.snd ℝ (Space d) (Space d)).comp B)

def marksPack (d : ℕ) : Marks (Space d)→L[ℝ]V (Option Bool×Fin d) :=
  let Q := (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).toContinuousLinearMap
  (includeBlock (some false)).comp ((ContinuousLinearMap.fst ℝ (Space d) (Space d)).comp Q)+
    (includeBlock (some true)).comp ((ContinuousLinearMap.snd ℝ (Space d) (Space d)).comp Q)

theorem lagPack_coordinate (u : LagSpace X) (k : Fin d) :
    lagPack d u (none,k)=u.fst k ∧ lagPack d u (some false,k)=u.snd.fst k ∧
      lagPack d u (some true,k)=u.snd.snd k := by
  constructor
  · change ((includeBlock none u.fst+includeBlock (some false) u.snd.fst+
      includeBlock (some true) u.snd.snd : W) (none,k))=_
    simp [includeBlock_apply]
  constructor
  · change ((includeBlock none u.fst+includeBlock (some false) u.snd.fst+
      includeBlock (some true) u.snd.snd : W) (some false,k))=_
    simp [includeBlock_apply]
  · change ((includeBlock none u.fst+includeBlock (some false) u.snd.fst+
      includeBlock (some true) u.snd.snd : W) (some true,k))=_
    simp [includeBlock_apply]

theorem marksPack_coordinate (u : Marks X) (k : Fin d) :
    marksPack d u (none,k)=0 ∧ marksPack d u (some false,k)=u.fst k ∧
      marksPack d u (some true,k)=u.snd k := by
  constructor
  · change ((includeBlock (some false) u.fst+includeBlock (some true) u.snd : W) (none,k))=_
    simp [includeBlock_apply]
  constructor
  · change ((includeBlock (some false) u.fst+includeBlock (some true) u.snd : W) (some false,k))=_
    simp [includeBlock_apply]
  · change ((includeBlock (some false) u.fst+includeBlock (some true) u.snd : W) (some true,k))=_
    simp [includeBlock_apply]

theorem lagPack_energy (u : LagSpace X) :
    (∑ k : Option Bool×Fin d,(lagPack d u k)^2)=‖u‖^2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool]
  simp_rw [(lagPack_coordinate u _).1,(lagPack_coordinate u _).2.1,(lagPack_coordinate u _).2.2]
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change _=‖u.fst‖^2+‖u.snd‖^2
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [EuclideanSpace.real_norm_sq_eq,add_comm]

theorem marksPack_energy (u : Marks X) :
    (∑ k : Option Bool×Fin d,(marksPack d u k)^2)=‖u‖^2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool,WithLp.prod_norm_sq_eq_of_L2]
  simp_rw [(marksPack_coordinate u _).1,(marksPack_coordinate u _).2.1,(marksPack_coordinate u _).2.2]
  simp [EuclideanSpace.real_norm_sq_eq, zero_pow,add_comm]

#print axioms lagPack_energy
#print axioms marksPack_energy
end
end ColdStartV13.VisitCoefficientBareOutputs
