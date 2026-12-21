import ColdStartV13.VisitNativeChronologicalBridge
import ColdStartV13.VisitStackAuxiliaryBPRootLocalEnergy
import ColdStartV13.VisitStackAuxiliaryBPRowVectorTestBundle
import ColdStartV13.VisitStackAuxiliaryBPTrueRowDifferentialBundle


namespace ColdStartV13.VisitStackOriginalWholeWeightedCovector
open ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitPhysicalDiagonalMark (scale undo_adjoint)
open scoped RealInnerProductSpace
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m
local notation "H" => WithLp 2 S

/-- The native spatial component of the very same covector as the
array part; these are definitional Riesz projections, not selections. -/
def dx (p : S→L[ℝ]ℝ) : X :=
  (toDual ℝ X).symm (p.comp (ContinuousLinearMap.inl ℝ X A))

def dA (p : S→L[ℝ]ℝ) : A :=
  (toDual ℝ A).symm (p.comp (ContinuousLinearMap.inr ℝ X A))

private theorem split_test (p : S→L[ℝ]ℝ) (w : S) :
    p w=inner ℝ (dx p) w.1+inner ℝ (dA p) w.2 := by
  unfold dx dA
  rw [toDual_symm_apply,toDual_symm_apply]
  change p w=p (w.1,0)+p (0,w.2)
  rw [←map_add]
  exact congrArg p (Prod.ext (add_zero _).symm (zero_add _).symm)

def undo (r : Fin m→ℝ) (hr : ∀j,r j≠0) : H≃L[ℝ]S :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X A).trans
    ((ContinuousLinearEquiv.refl ℝ X).prodCongr (scale r hr).symm)

/-- The full product Riesz vector, with exact one inverse-array
diagonal; this is neither the scalar e-projection nor an unweighted
ambient velocity. -/
theorem test (r : Fin m→ℝ) (hr : ∀j,r j≠0)
    (K : S→L[ℝ]ℝ) (v : H) :
    inner ℝ (WithLp.toLp 2 (dx K,(scale r hr).symm (dA K)) : H) v=K (undo r hr v) := by
  rw [split_test K (undo r hr v),WithLp.prod_inner_apply]
  change inner ℝ (dx K) v.fst+inner ℝ ((scale r hr).symm (dA K)) v.snd =
    inner ℝ (dx K) v.fst+inner ℝ (dA K) ((scale r hr).symm v.snd)
  have hi := (scale r hr).symm.toContinuousLinearMap.adjoint_inner_left (dA K) v.snd
  rw [undo_adjoint r hr] at hi
  have hEq : inner ℝ ((scale r hr).symm (dA K)) v.snd=
      inner ℝ (dA K) ((scale r hr).symm v.snd) := calc
    _=inner ℝ v.snd ((scale r hr).symm (dA K)) := real_inner_comm _ _
    _=inner ℝ ((scale r hr).symm v.snd) (dA K) := hi.symm
    _=_ := real_inner_comm _ _
  rw [hEq]

variable {I B₀ B : Type*} [Fintype I]
  [NormedAddCommGroup B₀] [InnerProductSpace ℝ B₀] [CompleteSpace B₀]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

/-- Full original radius-paid spatial and array score. Each row
already uses its physical units inside A₀/A, so the single global
inverse input diagonal does not doubly charge any coordinate. -/
theorem actual (r : Fin m→ℝ) (hr : ∀j,r j≠0)
    (K : S→L[ℝ]ℝ) (A₀ : S→L[ℝ]B₀) (rowOp : I→S→L[ℝ]B)
    (m₀ : B₀) (m : I→B) (P : ℝ)
    (hMark : ∀v,K v=inner ℝ m₀ (A₀ v)+∑i,inner ℝ (m i) (rowOp i v))
    (hPrice : ‖A₀.comp (undo r hr).toContinuousLinearMap‖^2+
          ∑i,‖(rowOp i).comp (undo r hr).toContinuousLinearMap‖^2≤P) :
    ‖dx K‖^2+‖(scale r hr).symm (dA K)‖^2≤P*(‖m₀‖^2+∑i,‖m i‖^2) := by
  let J : H→L[ℝ]S := (undo (d:=d) r hr).toContinuousLinearMap
  let x : H := WithLp.toLp 2 (dx K,(scale r hr).symm (dA K))
  have h (v : H) : inner ℝ x v=inner ℝ m₀ ((A₀.comp J) v)+
      ∑i,inner ℝ (m i) (((rowOp i).comp J) v) :=
    (test r hr K v).trans (hMark (undo r hr v))
  have hc := VisitStackAuxiliaryBPRootLocalEnergy.actual
    (A₀.comp J) (fun i=>(rowOp i).comp J) m₀ m x h
  have hNon : 0≤‖m₀‖^2+∑i,‖m i‖^2 :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  have hx : ‖x‖^2=‖dx K‖^2+‖(scale r hr).symm (dA K)‖^2 := WithLp.prod_norm_sq_eq_of_L2 _
  exact hx.symm.le.trans (hc.trans (mul_le_mul_of_nonneg_right hPrice hNon))

end
end ColdStartV13.VisitStackOriginalWholeWeightedCovector
#print axioms ColdStartV13.VisitStackOriginalWholeWeightedCovector.test
#print axioms ColdStartV13.VisitStackOriginalWholeWeightedCovector.actual

namespace ColdStartV13.VisitStackOriginalWholePaidOps
open ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitNativeChronologicalBridge (full_energy scaled_read)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitStackOriginalWholeWeightedCovector (undo)
open ColdStartV13.VisitStackAuxiliaryBPTrueRowPull (observed)
open ColdStartV13.VisitStackAuxiliaryBPRowVectorTest (paidInput)
open ColdStartV13.VisitFreshPhysicalTriple (threeBlock threeBlock_norm)
open scoped NNReal
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m
local notation "H" => WithLp 2 S
local notation "P" => X×(X×X)
local notation "Y" => V (Option Bool×Fin d)

def row (k : Fin m) : S→L[ℝ]X :=
  (readBlock k).comp (ContinuousLinearMap.snd ℝ X A)

theorem row_norm (k : Fin m) : ‖row (d:=d) k‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  rw [one_mul]
  change ‖readBlock k y.2‖≤‖y‖
  have hy : ‖readBlock k y.2‖≤‖y.2‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [full_energy]
    exact Finset.single_le_sum (fun j _=>sq_nonneg ‖readBlock j y.2‖) (Finset.mem_univ k)
  exact hy.trans (norm_snd_le y)

theorem unpack_norm : ‖(WithLp.prodContinuousLinearEquiv 2 ℝ X A).toContinuousLinearMap‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro (y : H)
  rw [one_mul]
  change ‖(y.fst,y.snd)‖≤‖y‖
  rw [Prod.norm_def]
  exact max_le (WithLp.norm_fst_le X y) (WithLp.norm_snd_le X y)

/-- Bounding the actual paid output derivative on the entire Hilbert
direction, including every momentum slot, not one selected probe. -/
theorem local_bound (C : S≃S) (c : S→X) (k₁ k₂ : Fin m)
    (r : Fin m→ℝ) (hr : ∀j,r j≠0) (h₂ : r k₂=r k₁)
    {T : NNReal}
    (hCenter : let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) r hr)
      LipschitzWith T (fun y : S=>c (C.symm (L.symm y))))
    (y : S) (hI : DifferentiableAt ℝ C.symm y) (hc : DifferentiableAt ℝ c (C.symm y)) :
    let read := (row (d:=d) k₁).prod (row k₂)
    let J := (undo r hr).toContinuousLinearMap
    ‖((paidInput (r k₁)).comp (fderiv ℝ (observed C c read) y)).comp J‖≤3*max (T:ℝ) 1 := by
  intro read J
  let U : H≃L[ℝ]S := WithLp.prodContinuousLinearEquiv 2 ℝ X A
  let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) r hr)
  let F : H→Y := fun v=>paidInput (r k₁) (observed C c read (J v))
  let G : S→P := fun v=>(c (C.symm (L.symm v)),(row k₁ v,row k₂ v))
  have hEq : F=threeBlock ∘ G ∘ U := by
    funext v
    let z := U v
    have h₁ : r k₁ • readBlock k₁ ((scale r hr).symm z.2)=readBlock k₁ z.2 := by
      have e := scaled_read r hr ((scale r hr).symm z.2) k₁
      rw [ContinuousLinearEquiv.apply_symm_apply] at e
      exact e.symm
    have h₂' : r k₁ • readBlock k₂ ((scale r hr).symm z.2)=readBlock k₂ z.2 := by
      have e := scaled_read r hr ((scale r hr).symm z.2) k₂
      rw [ContinuousLinearEquiv.apply_symm_apply,h₂] at e
      exact e.symm
    change paidInput (r k₁) (c (C.symm (L.symm z)),
      (readBlock k₁ ((scale r hr).symm z.2),readBlock k₂ ((scale r hr).symm z.2)))=_
    change r k₁ • threeBlock ((r k₁)⁻¹ • c (C.symm (L.symm z)),
      (readBlock k₁ ((scale r hr).symm z.2),readBlock k₂ ((scale r hr).symm z.2))) =
        threeBlock (c (C.symm (L.symm z)),(readBlock k₁ z.2,readBlock k₂ z.2))
    rw [←map_smul]
    congr 1
    apply Prod.ext
    · exact smul_inv_smul₀ (hr k₁) _
    · exact Prod.ext h₁ h₂'
  have hUp : LipschitzWith 1 U := U.toContinuousLinearMap.lipschitzWith.weaken
    (NNReal.coe_le_coe.mp unpack_norm)
  have hRow (k : Fin m) : LipschitzWith 1 (row (d:=d) k) := by
    have hn : ‖row (d:=d) k‖₊≤(1:NNReal) := NNReal.coe_le_coe.mp (row_norm (d:=d) k)
    exact (row (d:=d) k).lipschitzWith.weaken hn
  have hG : LipschitzWith (max T 1) G := by
    simpa only [max_self] using hCenter.prodMk ((hRow k₁).prodMk (hRow k₂))
  have hTri : LipschitzWith 3 (threeBlock (ι:=Fin d)) := (threeBlock (ι:=Fin d)).lipschitzWith.weaken
    (NNReal.coe_le_coe.mp threeBlock_norm)
  have hF : LipschitzWith (3*max T 1) F := by
    rw [hEq]
    simpa only [mul_one] using hTri.comp (hG.comp hUp)
  let x : H := (undo r hr).symm y
  have hx : J x=y := (undo r hr).apply_symm_apply _
  have hO : DifferentiableAt ℝ (observed C c read) y :=
    (hc.comp y hI).prodMk read.differentiableAt
  have hOJ : HasFDerivAt (observed C c read) (fderiv ℝ (observed C c read) y) (J x) := by
    rw [hx]
    exact hO.hasFDerivAt
  have hF' : HasFDerivAt F (((paidInput (r k₁)).comp (fderiv ℝ (observed C c read) y)).comp J) x := by
    rw [ContinuousLinearMap.comp_assoc]
    exact (paidInput (r k₁)).hasFDerivAt.comp x (hOJ.comp x J.hasFDerivAt)
  simpa only [NNReal.coe_mul,NNReal.coe_max,NNReal.coe_one,NNReal.coe_ofNat] using
    (hF'.le_of_lipschitz hF)

end
end ColdStartV13.VisitStackOriginalWholePaidOps
#print axioms ColdStartV13.VisitStackOriginalWholePaidOps.local_bound

namespace ColdStartV13.VisitStackOriginalWholeRootPaidOp
open ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitNativeChronologicalBridge (scaled_read)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitStackOriginalWholeWeightedCovector (undo)
open ColdStartV13.VisitStackOriginalWholePaidOps (row row_norm unpack_norm)
open ColdStartV13.VisitStackAuxiliaryBPTrueRowPull (observed)
open ColdStartV13.VisitFreshPhysicalSplit (twoBlock twoBlock_norm)
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m
local notation "H" => WithLp 2 S

/-- The initial read is charged on the full Hilbert tangent, with
unit radius and unchanged original position through the preshear. -/
theorem actual (C : S≃S) (hC : ∀ y,(C y).1=y.1)
    (k : Fin m) (r : Fin m→ℝ) (hr : ∀j,r j≠0) (hk : r k=1)
    (y : S) (hI : DifferentiableAt ℝ C.symm y) :
    let J := (undo r hr).toContinuousLinearMap
    ‖((twoBlock (ι:=Fin d)).comp (fderiv ℝ (observed C Prod.fst (row k)) y)).comp J‖≤2 := by
  intro J
  let U : H≃L[ℝ]S := WithLp.prodContinuousLinearEquiv 2 ℝ X A
  let Q : S→L[ℝ]X×X := (ContinuousLinearMap.fst ℝ X A).prod (row k)
  let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) r hr)
  let F : H→V (Bool×Fin d) := fun v=>twoBlock (observed C Prod.fst (row k) (J v))
  have hPos (w : S) : (C.symm w).1=w.1 := (hC _).symm.trans
    (congrArg (fun a : S=>a.1) (C.apply_symm_apply w))
  have hEq : F=fun v=>((twoBlock (ι:=Fin d)).comp (Q.comp U.toContinuousLinearMap)) v := by
    funext v
    change twoBlock ((C.symm (L.symm (U v))).1,readBlock k ((scale r hr).symm (U v).2))=
      twoBlock ((U v).1,readBlock k (U v).2)
    have h := scaled_read r hr ((scale r hr).symm (U v).2) k
    rw [ContinuousLinearEquiv.apply_symm_apply,hk,one_smul] at h
    rw [hPos]
    exact congrArg (twoBlock (ι:=Fin d)) (Prod.ext rfl h.symm)
  have hN : ‖Q‖≤1 := by
    change ‖(ContinuousLinearMap.fst ℝ X A).prod (row k)‖≤1
    rw [ContinuousLinearMap.opNorm_prod]
    exact max_le (ContinuousLinearMap.norm_fst_le ℝ X A) (row_norm k)
  have hOp : ‖Q.comp U.toContinuousLinearMap‖≤1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hN unpack_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  let v : H := (undo r hr).symm y
  have hv : J v=y := (undo r hr).apply_symm_apply _
  have hO : DifferentiableAt ℝ (observed C Prod.fst (row k)) y :=
    (differentiableAt_fst.comp y hI).prodMk (row k).differentiableAt
  have hOJ : HasFDerivAt (observed C Prod.fst (row k))
      (fderiv ℝ (observed C Prod.fst (row k)) y) (J v) := by
    rw [hv]
    exact hO.hasFDerivAt
  have hf : HasFDerivAt F (((twoBlock (ι:=Fin d)).comp
      (fderiv ℝ (observed C Prod.fst (row k)) y)).comp J) v := by
    rw [ContinuousLinearMap.comp_assoc]
    exact (twoBlock (ι:=Fin d)).hasFDerivAt.comp v (hOJ.comp v J.hasFDerivAt)
  rw [←hf.fderiv,hEq,ContinuousLinearMap.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul twoBlock_norm hOp (norm_nonneg _) (by norm_num)).trans_eq (mul_one _))

end
end ColdStartV13.VisitStackOriginalWholeRootPaidOp
#print axioms ColdStartV13.VisitStackOriginalWholeRootPaidOp.actual
