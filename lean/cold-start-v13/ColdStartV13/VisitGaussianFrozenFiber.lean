import ColdStartV13.VisitGaussianTensorJoin
import ColdStartV13.VisitGaussianPhysicalAxisJets
namespace ColdStartV13.VisitGaussianFrozenFiber
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.VisitGaussianCutAction ColdStartV13.VisitGaussianMultiplier ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.VisitGaussianOperator ColdStartV13.VisitGaussianOperatorAlgebra
open ColdStartV13.VisitGaussianCarriedOperator ColdStartV13.VisitGaussianTensorSplits
open private ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth from ColdStartV13.GaussianSobolevGrowth
open scoped ContDiff
noncomputable section
variable {ι κ α β:Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype α] [Fintype β]
local notation "W"=>V ι
local notation "J"=>V κ

/-- Freeze arbitrary coordinates at a genuine given centre; each remaining Gaussian
coordinate embeds in one original coordinate. This never integrates over the centre. -/
theorem restrict_sd (e:ι↪κ) (L:W→L[ℝ]J) (hL:∀ i,L (basisDir i)=basisDir (e i)) (x:J) (ρ:ℝ)
    (f:J→ℝ) (hf:ContDiff ℝ ∞ f) (I:List ι):
    scaledDerivatives ρ I (fun z=>f (x+L z))=fun z=>scaledDerivatives ρ (I.map e) f (x+L z):=by
  induction I with
  | nil=>rfl
  | cons i I ih=>
    funext z
    let g:=scaledDerivatives ρ (I.map e) f
    have hG:Differentiable ℝ g:=(ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth ρ _ hf).differentiable (by simp)
    have hA:HasFDerivAt (fun y=>x+L y) L z:=L.hasFDerivAt.const_add x
    change ρ*partialD i (scaledDerivatives ρ I _) z=_
    rw [ih]
    change ρ*fderiv ℝ (fun y=>g (x+L y)) z (basisDir i)=ρ*fderiv ℝ g (x+L z) (basisDir (e i))
    have hd:HasFDerivAt (fun y=>g (x+L y)) ((fderiv ℝ g (x+L z)).comp L) z:=(hG (x+L z)).hasFDerivAt.comp z hA
    rw [hd.fderiv,ContinuousLinearMap.comp_apply,hL]

theorem restrict_kernel (e:ι↪κ) (L:W→L[ℝ]J) (hL:∀ i,L (basisDir i)=basisDir (e i)) (x:J) (ρ:ℝ)
    (A:α→β→J→ℝ) (hA:∀ i j,ContDiff ℝ ∞ (A i j)) (p:ℕ) (z:W) {C:ℝ}
    (H:KernelBound ρ A p (x+L z) C):
    KernelBound ρ (fun i j y=>A i j (x+L y)) p z C:=by
  classical
  intro m
  let emb:(Fin p→ι)↪(Fin p→κ):=⟨fun u=>e ∘ u,fun _ _ h=>funext (fun i=>e.injective (congrFun h i))⟩
  let F:=fun u:Fin p→κ=>∑ j:β,(∑ i,scaledDerivatives ρ (List.ofFn u) (A i j) (x+L z)*m i)^2
  have he (u:Fin p→ι) (i:α) (j:β):
      scaledDerivatives ρ (List.ofFn u) (fun y=>A i j (x+L y)) z=scaledDerivatives ρ (List.ofFn (emb u)) (A i j) (x+L z):=by
    rw [restrict_sd e L hL x ρ (A i j) (hA i j),List.map_ofFn];rfl
  simp_rw [he]
  change (∑ u:Fin p→ι,F (emb u))≤_
  calc _ = ∑ u ∈ univ.map emb,F u:=by simp
       _ ≤ ∑ u,F u:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>sum_nonneg (fun _ _=>sq_nonneg _))
       _ ≤ _:=H m

/-- An ambient pointwise tensor-bank bound acts on tests over the smaller actual
Gaussian tape, including arbitrary carried identities, with EXACTLY the same
Sobolev cost as in ambient coordinates. No smoothness/growth is required of the
test beyond the standard Gaussian operator domain. -/
theorem fibre_complete (e:ι↪κ) (E:W→L[ℝ]J) (hE:∀ i,E (basisDir i)=basisDir (e i)) (x:J)
    {ρ C D Λ:ℝ} (hC:0<C) (hD:0<D) (hΛ:0<Λ) (A:α→β→J→ℝ) (hA:∀ i j,ContDiff ℝ ∞ (A i j))
    (s:ℕ) (hs:2*(s:ℝ)*D≤Λ) (H:∀ p≤s,∀ z,KernelBound ρ A p z (C*D^p)):
    Complete ρ Λ s 0 (2*C) (fun i j z=>A i j (x+E z)):=by
  intro τ _ _
  let B:=fun i j (z:W)=>A i j (x+E z)
  have hB (i:α) (j:β):ContDiff ℝ ∞ (B i j):=(hA i j).comp (contDiff_const.add E.contDiff)
  have hLift (i:α×τ) (j:β×τ):ContDiff ℝ ∞ (lift τ B i j):=by unfold lift;split <;> first | exact hB _ _ | exact contDiff_const
  have hK (p:ℕ) (hp:p≤s) (z:W):KernelBound ρ (lift τ B) p z (C*D^p):=
    lift_kernel ρ B p z (restrict_kernel e E hE x ρ A hA p z (H p hp _))
  intro V hV M hM HB n hn
  have h:=base_multiplier hC hD hΛ hM (lift τ B) V hLift (fun i=>(hV i).smooth) s hs hK (fun _ _ w i=>((hV i).scaleDer ρ _).memSq) HB n hn
  exact h.2.trans_eq (by ring)
end
end ColdStartV13.VisitGaussianFrozenFiber
#print axioms ColdStartV13.VisitGaussianFrozenFiber.fibre_complete
