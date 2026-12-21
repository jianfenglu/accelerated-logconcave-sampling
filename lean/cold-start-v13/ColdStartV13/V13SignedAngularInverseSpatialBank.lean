import ColdStartV13.VisitGaussianInverseBound
import ColdStartV13.ClockAxisEndpoint
import ColdStartV13.ClockFittedAllSlots
import ColdStartV13.V13SignedAngularMatrixJetCurry
import ColdStartV13.V13SignedAngularInverseBase
import ColdStartV13.V13SignedAngularTestFromSplit
import ColdStartV13.V13SignedAngularAffineInverse
open Set Finset
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowStars
open ColdStartV13.ImplicitRowTensorSums ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ClockMatrixInverse ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.VisitGaussianInverseBound ColdStartV13.VisitGaussianInverseSlots
open ColdStartV13.SignedAngularMatrixJetCurry ColdStartV13.SignedAngularMatrixJetJoin
open ColdStartV13.SignedAngularSkewReinsert (one_vector)
open ColdStartV13.SignedAngularInverseBase ColdStartV13.SignedAngularTestFromSplit ColdStartV13.SignedAngularAffineInverse
namespace ColdStartV13.SignedAngularInverseSpatialBank
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "W"=>V ι
local notation "R"=>W→L[ℝ]W

def entries (M:W→R):Mat ι:=fun i j y=>M y (basisDir j) i

theorem entry_smooth {M:W→R} (h:ContDiff ℝ ω M):Smooth (entries M):=by
  intro i j
  exact ((EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp
    (h.clm_apply (contDiff_const (c:=basisDir j)))).of_le (by simp)

def reorder (n:ℕ):(OpenSlots n⊕PUnit.{1}) ≃ Slots (Fin n):=
  Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)

theorem matrix_jet_tensor (ρ:ℝ) (x:W) (M:W→R) (hM:ContDiff ℝ ω M) (n:ℕ):
    matrixTensor (jetMatrix ρ x (entries M) n)=
      fun w=>(ρ^n*(n.factorial:ℝ))*rename (reorder n) (leftTensor (jet M x n)) w:=by
  funext w
  let d:Fin n→ι:=fun l=>w (.inl (.inl l))
  let i:=w (.inl (.inr PUnit.unit))
  let j:=w (.inr PUnit.unit)
  change ColdStartV13.ClockProductRows.jet ρ d (entries M i j) x =
    (ρ^n*(n.factorial:ℝ))*(jet M x n) (fun l=>basisDir (d l)) (basisDir j) i
  have hs:ContDiff ℝ ω (entries M i j):=
    (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp (hM.clm_apply (contDiff_const (c:=basisDir j)))
  rw [ColdStartV13.ClockAxisEndpoint.jet_eq_scaled_fderiv ρ n d _ hs x]
  have hEntry:=ColdStartV13.ClockFittedAllSlots.rawBank_eq_entry_derivative M x n (hM.of_le (by simp)) d i j
  change _=iteratedFDeriv ℝ n (entries M i j) x (fun l=>basisDir (d l)) at hEntry
  rw [←hEntry]
  change ρ^n* (iteratedFDeriv ℝ n M x (fun l=>basisDir (d l))) (basisDir j) i=_
  simp only [jet,smul_apply,PiLp.smul_apply,smul_eq_mul]
  have hne:(n.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

omit [DecidableEq ι] in
theorem split_scale {S:Type} [Fintype S] (T:Tensor S ι) {c:ℝ}
    (hT:allSplits T c) (s:ℝ):
    allSplits (fun w=>s*T w) (|s| * c):=by
  have H:=allSplits_linearCombination (fun _:PUnit.{1}=>s) (fun _=>c) (fun _=>T) (fun _=>hT)
  have he:linearCombination (fun _:PUnit.{1}=>s) (fun _=>T)=fun w=>s*T w:=by
    funext w
    simp [linearCombination]
  simpa only [he,Fintype.sum_unique] using H

theorem matrix_jet_price (ρ:ℝ) (hρ:0≤ρ) (x:W) (M:W→R) (hM:ContDiff ℝ ω M) (n:ℕ)
    {c:ℝ} (h:allSplits (leftTensor (jet M x n)) c):
    Split (jetMatrix ρ x (entries M) n) ((ρ^n*(n.factorial:ℝ))*c):=by
  unfold Split
  rw [matrix_jet_tensor ρ x M hM n]
  have H:=split_scale _ (allSplits_rename (reorder n) h) (ρ^n*(n.factorial:ℝ))
  simpa only [abs_of_nonneg (by positivity : 0≤ρ^n*(n.factorial:ℝ))] using H

theorem matrix_jet_price_zero (ρ:ℝ) (hρ:0≤ρ) (x:W) (J:W→R) (hJ:ContDiff ℝ ω J):
    Split (jetMatrix ρ x (entries J) 0) ‖J x‖:=by
  have h0: leftTensor (jet J x 0)=leftTensor ((ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0=>W) (J x))) := by
    funext w
    simp [leftTensor,jet,iteratedFDeriv_zero_apply]
  have H:=const_inverse_factor (J x)
  have hh:allSplits (leftTensor (jet J x 0)) ‖J x‖:=by
    rw [h0]
    convert H.1 using 1
    rfl
  simpa only [pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,one_mul] using matrix_jet_price ρ hρ x J hJ 0 hh

theorem entries_comp (A J:W→R):
    matProduct (entries A) (entries J)=entries (fun w=>(A w).comp (J w)):=by
  funext i j w
  change (∑ k:ι, A w (basisDir k) i * J w (basisDir j) k)= A w (J w (basisDir j)) i
  let L:W→L[ℝ]ℝ:=(EuclideanSpace.proj i).comp (A w)
  change _=L (J w (basisDir j))
  conv_rhs=>rw [←one_vector (J w (basisDir j)),map_sum]
  apply sum_congr rfl
  intro k _
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

theorem entries_id: entries (fun _ : W=>ContinuousLinearMap.id ℝ W)=ColdStartV13.ClockMatrixInverse.Id:=by
  funext i j w
  change basisDir j i=if i=j then 1 else 0
  by_cases h:i=j <;> simp [basisDir,h] 

/-- Fully input-dependent spatial inverse bank for an actual smooth invertible
chart differential. Ordinary split propagation is reused; testing is recovered
from the precise single-test split, without a dimension factor. -/
theorem inverse_bank (ρ:ℝ) (hρ:0≤ρ) (x:W) (A J:W→R)
    (hA:ContDiff ℝ ω A) (hJ:ContDiff ℝ ω J)
    (hAJ:∀ w,(A w).comp (J w)=ContinuousLinearMap.id ℝ W)
    (hJA:∀ w,(J w).comp (A w)=ContinuousLinearMap.id ℝ W)
    (N:ℕ) {M G u:ℝ} (hM:0≤M) (hG:‖J x‖≤G) (hu:0<u)
    (hRows:∀ n:ℕ,0<n→n≤N→
      allSplits (leftTensor (jet A x n)) (M*u^n /(ρ^n*(n.factorial:ℝ))))
    (hρ₀:0<ρ):
    ∀ n≤N,let T:=matrixTensor (jetMatrix ρ x (entries J) n)
      let price:=G*(2*u*((N:ℝ)+1)*(1+G*M))^n
      allSplits T price ∧ allTests T (fun _ w=>Real.sqrt (energy w)) price:=by
  have hnG:0≤G:=(norm_nonneg (J x)).trans hG
  have h0:Split (jetMatrix ρ x (entries J) 0) G:=by
    intro p hp hpm a b
    exact ((matrix_jet_price_zero ρ hρ x J hJ) p hp hpm a b).trans (by gcongr)
  have ha:∀ n:ℕ,0<n→n≤N→Split (jetMatrix ρ x (entries A) n) (M*u^n):=by
    intro n hn hn'
    have H:=matrix_jet_price ρ hρ x A hA n (hRows n hn hn')
    have he:(ρ^n*(n.factorial:ℝ))*(M*u^n/(ρ^n*(n.factorial:ℝ)))=M*u^n:=by field_simp
    rwa [he] at H
  have hab:matProduct (entries A) (entries J)=ColdStartV13.ClockMatrixInverse.Id:=by
    rw [entries_comp,funext hAJ,entries_id]
  have hba:matProduct (entries J) (entries A)=ColdStartV13.ClockMatrixInverse.Id:=by
    rw [entries_comp,funext hJA,entries_id]
  intro n hn
  let T:=matrixTensor (jetMatrix ρ x (entries J) n)
  let P:=G*(2*u*((N:ℝ)+1)*(1+G*M))^n
  have h:allSplits T P:=inverse_all_splits ρ x (entries A) (entries J)
    (entry_smooth hA) (entry_smooth hJ) hab hba N hM hnG hu h0 ha n hn
  have hN:Nontrivial (Slots (Fin n)):=⟨⟨.inl (.inr PUnit.unit),.inr PUnit.unit,Sum.inl_ne_inr⟩⟩
  exact ⟨h,tests_from_splits T (show 0≤P by dsimp [P]; positivity) h⟩
end
end ColdStartV13.SignedAngularInverseSpatialBank
#print axioms ColdStartV13.SignedAngularInverseSpatialBank.inverse_bank
