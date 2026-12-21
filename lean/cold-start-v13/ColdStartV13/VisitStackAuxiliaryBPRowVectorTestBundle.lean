import ColdStartV13.VisitStackAuxiliaryCompactCoefficientLag
import ColdStartV13.VisitStackAuxiliaryCompactCoefficientRoot
import ColdStartV13.VisitStackAuxiliaryBPPaidRieszFlat

namespace ColdStartV13.VisitStackAuxiliaryBPRowVectorTest
open ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.ImplicitRowBlockLift (projectBlock)
open ColdStartV13.VisitFreshOutputEnergy (liftMap)
open ColdStartV13.VisitCoefficientLocalPiolaLift (direction scaled R_scaled)
open ColdStartV13.VisitCoefficientPairPiola (R)
open ColdStartV13.VisitStackAuxiliaryBPPaidRieszFlat (riesz)
open ColdStartV13.VisitCoefficientLocalNativeLag (logChart)
open ColdStartV13.VisitStackAuxiliaryCompactCoefficientLag (rowVec rowScalar)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitFreshPhysicalTriple (threeBlock threeBlock_norm threeBlock_none)
open scoped RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "Y" => X×B
local notation "W" => V (Option Bool×Fin d)

def actualMark (ψ : Y→B) (j : Y→ℝ) (a : Y) (Q : B→L[ℝ]ℝ) : Y→L[ℝ]ℝ :=
  (fderiv ℝ j a).comp (liftMap ψ a)+
    Q.comp ((ContinuousLinearMap.snd ℝ X B).comp (liftMap ψ a-ContinuousLinearMap.id ℝ Y))

def paidInput (r : ℝ) : Y→L[ℝ]W := r • scaled r

def dir (r : ℝ) : W→L[ℝ]Y :=
  (projectBlock none).prod (r⁻¹ • R d)

theorem dir_paid {r : ℝ} (hr : r≠0) (v : Y) :
    dir r (paidInput r v)=v := by
  have h₀ : projectBlock none (scaled r v)=r⁻¹ • v.1 :=
    threeBlock_none (r⁻¹ • v.1,v.2)
  apply Prod.ext
  · change projectBlock none (r • scaled r v)=v.1
    rw [map_smul,h₀,smul_smul,mul_inv_cancel₀ hr,one_smul]
  · change r⁻¹ • R d (r • scaled r v)=v.2
    rw [map_smul,R_scaled,smul_smul,inv_mul_cancel₀ hr,one_smul]

theorem paid_norm {r : ℝ} (hr : r≠0) (v : Y) :
    ‖paidInput r v‖≤3*‖(v.1,r • v.2)‖ := by
  have h : paidInput r v=threeBlock (v.1,r • v.2) := by
    change r • threeBlock (r⁻¹ • v.1,v.2)=_
    rw [←map_smul]
    congr 1
    change (r • (r⁻¹ • v.1),r • v.2)=(v.1,r • v.2)
    rw [smul_smul,mul_inv_cancel₀ hr,one_smul]
  rw [h]
  have hOp : ‖(threeBlock (ι:=Fin d))‖≤3 := threeBlock_norm
  have hTest := (threeBlock (ι:=Fin d)).le_opNorm ((v.1,r • v.2):Y)
  exact hTest.trans (mul_le_mul_of_nonneg_right hOp (norm_nonneg ((v.1,r • v.2):Y)))

/-- The exact Euclidean local vector used in the native cost
receiver evaluates the pointwise mark on the truly radius-paid
observation direction, without any conversion of the measure. -/
theorem actual (C : Data d) {r : ℝ} (hr : r≠0) (term : Bool)
    (θ : X→B≃ᵐB) (a v : Y) (Q : B→L[ℝ]ℝ) :
    let ψ := fun z : Y=>θ z.1 z.2
    let j := logChart C r term θ
    inner ℝ (rowVec C r term θ a Q) (paidInput r v)=actualMark ψ j a Q v := by
  intro ψ j
  let K := (actualMark ψ j a Q).comp (dir r)
  have hm : rowVec C r term θ a Q=WithLp.toLp 2 (fun i=>K (basisDir i)) := rfl
  rw [hm,riesz,toDual_symm_apply]
  change actualMark ψ j a Q (dir r (paidInput r v))=_
  rw [dir_paid hr]

end
end ColdStartV13.VisitStackAuxiliaryBPRowVectorTest
#print axioms ColdStartV13.VisitStackAuxiliaryBPRowVectorTest.paid_norm
#print axioms ColdStartV13.VisitStackAuxiliaryBPRowVectorTest.actual

namespace ColdStartV13.VisitStackAuxiliaryBPRootVectorTest
open ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.ImplicitRowBlockLift (projectBlock)
open ColdStartV13.VisitFreshOutputEnergy (liftMap)
open ColdStartV13.VisitFreshPhysicalSplit (twoBlock twoBlock_norm twoBlock_fst twoBlock_snd)
open ColdStartV13.VisitCoefficientInitialNativeLag (logChart)
open ColdStartV13.VisitStackAuxiliaryCompactCoefficientRoot (rootVec)
open ColdStartV13.VisitStackAuxiliaryBPPaidRieszFlat (riesz)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open scoped RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "W" => V (Bool×Fin d)

def actualMark (ψ : Y→X) (j : Y→ℝ) (a : Y) (Q : X→L[ℝ]ℝ) : Y→L[ℝ]ℝ :=
  (fderiv ℝ j a).comp (liftMap ψ a)+
    Q.comp ((ContinuousLinearMap.snd ℝ X X).comp (liftMap ψ a-ContinuousLinearMap.id ℝ Y))

def dir : W→L[ℝ]Y := (projectBlock false).prod (projectBlock true)

theorem dir_paid (v : Y) : dir (twoBlock v)=v :=
  Prod.ext (twoBlock_fst v) (twoBlock_snd v)

/-- The actual root norm and pairing use its own two physical
components, with no extra padding for the local second noise. -/
theorem actual (C : Data d) (t : ℝ)
    (θ : X→X≃ᵐX) (a v : Y) (Q : X→L[ℝ]ℝ) :
    let ψ := fun z : Y=>θ z.1 z.2
    let j := logChart C t θ
    inner ℝ (rootVec C t θ a Q) (twoBlock v)=actualMark ψ j a Q v := by
  intro ψ j
  let K := (actualMark ψ j a Q).comp dir
  have hm : rootVec C t θ a Q=WithLp.toLp 2 (fun i=>K (basisDir i)) := rfl
  rw [hm,riesz,toDual_symm_apply]
  change actualMark ψ j a Q (dir (twoBlock v))=_
  rw [dir_paid]

theorem paid_norm (v : Y) : ‖twoBlock v‖≤2*‖v‖ :=
  ((twoBlock (ι:=Fin d)).le_opNorm v).trans (mul_le_mul_of_nonneg_right twoBlock_norm (norm_nonneg _))

end
end ColdStartV13.VisitStackAuxiliaryBPRootVectorTest
#print axioms ColdStartV13.VisitStackAuxiliaryBPRootVectorTest.actual
#print axioms ColdStartV13.VisitStackAuxiliaryBPRootVectorTest.paid_norm
