import ColdStartV13.V13SignedAngularMatrixJetJoin
import ColdStartV13.ImplicitRowTaylor
import ColdStartV13.ImplicitRowPhysicalScale
open Set Filter Finset
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowStars ColdStartV13.ImplicitRowPhysicalScale ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.SignedAngularMatrixJetJoin
namespace ColdStartV13.SignedAngularMatrixJetCurry
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "W"=>V ι

/-- Place the contracted matrix input after all other derivative
slots, which is exactly Mathlib's right-curried Fréchet derivative. -/
def slots (n:ℕ):(OpenSlots n⊕PUnit.{1}) ≃ PUnit.{1}⊕Fin (n+1) :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique PUnit.{1} (Fin 1))).trans finSumFinEquiv))

theorem slots_out (n:ℕ):
    slots n (.inl (.inl PUnit.unit))=.inl PUnit.unit:=rfl

theorem slots_dir (n:ℕ)(i:Fin n):
    slots n (.inl (.inr i))=.inr (Fin.castSucc i):=rfl

theorem slots_edge (n:ℕ):
    slots n (.inr PUnit.unit)=.inr (Fin.last n):=by
  change Sum.inr (finSumFinEquiv (.inr (Equiv.ofUnique PUnit.{1} (Fin 1) PUnit.unit)))=_
  have he : Equiv.ofUnique PUnit.{1} (Fin 1) PUnit.unit=0:=Subsingleton.elim _ _
  rw [he]
  exact congrArg Sum.inr (finSumFinEquiv.eq_symm_apply.mp finSumFinEquiv_symm_last.symm)

set_option maxHeartbeats 250000 in
/-- A true spatial B=DQ jet is the literal Q jet after currying and
one factorial normalization. This transports *all* tested splits,
not only the output-versus-input operator norm. -/
theorem b_tensor_rename (Q:W→W) (x:W) (n:ℕ) :
    leftTensor (jet (fderiv ℝ Q) x n)=
      fun w=>((n+1:ℕ):ℝ)*rename (slots n).symm (coeffTensor (jet Q x (n+1))) w:=by
  funext w
  let v:Fin (n+1)→W:=fun i=>basisDir (w ((slots n).symm (.inr i)))
  have hv:Fin.init v=(fun i=>basisDir (w (.inl (.inr i)))):=by
    funext i
    change basisDir (w ((slots n).symm (.inr (Fin.castSucc i))))=_
    rw [←slots_dir,(slots n).symm_apply_apply]
  have hv₁:v (Fin.last n)=basisDir (w (.inr PUnit.unit)):=by
    change basisDir (w ((slots n).symm (.inr (Fin.last n))))=_
    rw [←slots_edge,(slots n).symm_apply_apply]
  have ho:(slots n).symm (.inl PUnit.unit)=.inl (.inl PUnit.unit):=by
    rw [←slots_out,(slots n).symm_apply_apply]
  have hD:=iteratedFDeriv_succ_apply_right (𝕜:=ℝ) (f:=Q) (x:=x) v
  rw [hv,hv₁] at hD
  unfold leftTensor rename
  change (jet (fderiv ℝ Q) x n) (fun i=>basisDir (w (.inl (.inr i))))
      (basisDir (w (.inr PUnit.unit))) (w (.inl (.inl PUnit.unit))) =
    ((n+1:ℕ):ℝ)*(jet Q x (n+1)) v (w ((slots n).symm (.inl PUnit.unit)))
  rw [ho]
  simp only [jet,_root_.smul_apply,PiLp.smul_apply,smul_eq_mul,
    hD,Nat.factorial_succ,Nat.cast_mul,mul_inv]
  have hn:((n+1:ℕ):ℝ)≠0:=by positivity
  field_simp [hn]

theorem b_all_splits (Q:W→W) (x:W) (n:ℕ) {c:ℝ}
    (h:allSplits (coeffTensor (jet Q x (n+1))) c ∧
      allTests (coeffTensor (jet Q x (n+1))) (fun _ w=>Real.sqrt (energy w)) c):
    allSplits (leftTensor (jet (fderiv ℝ Q) x n)) (((n+1:ℕ):ℝ)*c) ∧
      allTests (leftTensor (jet (fderiv ℝ Q) x n)) (fun _ w=>Real.sqrt (energy w)) (((n+1:ℕ):ℝ)*c):=by
  rw [b_tensor_rename]
  have hs:=allSplits_rename (slots n).symm h.1
  have ht:=allTests_rename (slots n).symm h.2
  exact scaled_controls hs ht (by positivity)
end
end ColdStartV13.SignedAngularMatrixJetCurry
#print axioms ColdStartV13.SignedAngularMatrixJetCurry.b_tensor_rename
#print axioms ColdStartV13.SignedAngularMatrixJetCurry.b_all_splits

