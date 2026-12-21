import ColdStartV13.V13SignedAngularPackedObservation
import ColdStartV13.ImplicitRowTensorSums
import ColdStartV13.ImplicitRowAffinePush
open Set Filter Finset MeasureTheory
open scoped Topology ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowVolterraJet
open ColdStartV13.ImplicitRowKernelBlocks ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorSums ColdStartV13.ImplicitRowAffinePush
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.SignedAngularOrderedLift
open ColdStartV13.SignedAngularCenterColumn ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.SignedAngularPathSplitPrice ColdStartV13.SignedAngularPackedObservation
namespace ColdStartV13.SignedAngularPackedObservationPrice
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "D"=>V (Option Bool×ι)
local notation "Path"=>C(UnitInterval,E)

/-- For every order ≥2 the augmented observation jet is the actual
signed force jet on the two physical prefix integrals. Identity
contributes only at order one. -/
theorem packed_price (r t θ:ℝ) (hr:0≤r) (hd:t^2+θ^2<1)
    (Q:D→Path) (hQ:ContDiff ℝ ω Q) (u:UnitInterval) (x:D) (n:ℕ) (hn:1<n)
    {c:ℝ} (hc:0≤c)
    (hRow:∀(j:Bool)(s:UnitInterval),
      allSplits (coeffTensor (jet (fun y=>includeBlock (some j) (Q y s)) x n)) c ∧
      allTests (coeffTensor (jet (fun y=>includeBlock (some j) (Q y s)) x n))
        (fun _ w=>Real.sqrt (energy w)) c):
    let Φ:=fun p=>packL (lifted r t θ (Q ∘ packL) u (unpackL p))
    allSplits (coeffTensor (jet Φ x n)) (2*r*c) ∧
    allTests (coeffTensor (jet Φ x n)) (fun _ w=>Real.sqrt (energy w)) (2*r*c) :=by
  intro Φ
  let R:=fun (j:Bool) (y:D)=>prefixCLM (slope t θ j) (slope_integrable t θ j)
    (mapPath (includeBlock (some j)) (Q y)) u
  let Q₁:=fun (j:Bool) (y:D)=>mapPath (includeBlock (some j)) (Q y)
  have hQ₁(j:Bool):ContDiff ℝ ω (Q₁ j):=by
    let F:Path→L[ℝ]C(UnitInterval,D):=mapPath (includeBlock (ι:=ι) (some j))
    change ContDiff ℝ ω (F ∘ Q)
    exact F.contDiff.comp hQ
  have hR(j:Bool):ContDiff ℝ ω (R j):=by
    let P:C(UnitInterval,D)→L[ℝ]C(UnitInterval,D):=prefixCLM (slope t θ j) (slope_integrable t θ j)
    let E₀:C(UnitInterval,D)→L[ℝ]D:=ContinuousMap.evalCLM ℝ u
    change ContDiff ℝ ω (E₀ ∘ P ∘ Q₁ j)
    exact E₀.contDiff.comp (P.contDiff.comp (hQ₁ j))
  have hL(j:Bool):(∫s in Set.Icc (0:ℝ) (u:ℝ),|slope t θ j s|)≤1:=by
    calc
      _ ≤ ∫s in Set.Icc (0:ℝ) 1,|slope t θ j s|:=by
        exact setIntegral_mono_set (slope_integrable t θ j).abs (ae_of_all _ fun _=>abs_nonneg _)
          (ae_of_all _ fun _ h=>Set.Icc_subset_Icc_right u.2.2 h)
      _ = |if j then θ else t|:=slope_abs_mass t θ j
      _ ≤ 1:=by
        cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
          apply abs_le.mpr <;> constructor <;> nlinarith [sq_nonneg t,sq_nonneg θ]
  have hT(j:Bool):allSplits (coeffTensor (jet (R j) x n)) c ∧
      allTests (coeffTensor (jet (R j) x n)) (fun _ w=>Real.sqrt (energy w)) c:=by
    simpa only [mul_one] using actual_prefix_jet_price (slope t θ j) (slope_integrable t θ j)
      (Q₁ j) (hQ₁ j) x u n hc zero_le_one (hL j) (hRow j)
  have hΦ:Φ=(fun y=>y-r • (R false y+R true y)):=funext fun y=>packed_observation r t θ Q u y
  let S:D→D:=fun y=>r • (R false y+R true y)
  have hS:ContDiff ℝ ω S:=((hR false).add (hR true)).const_smul r
  have hID:jet (id:D→D) x n=0:=by
    have h:=affine_jet_higher_zero (ContinuousLinearMap.id ℝ D) 0 x n hn
    change jet (fun y:D=>y) x n=0
    exact (show jet (fun y:D=>y) x n=0 by simpa only [ContinuousLinearMap.id_apply,add_zero] using h)
  have hC:jet (fun y=>R false y+R true y) x n=jet (R false) x n+jet (R true) x n:=by
    change jet (R false+R true) x n=_
    unfold jet
    rw [iteratedFDeriv_add ((hR false).of_le (by simp)) ((hR true).of_le (by simp)),Pi.add_apply,smul_add]
  have hS':jet S x n=r • (jet (R false) x n+jet (R true) x n):=by
    let L:D→L[ℝ]D:=r • ContinuousLinearMap.id ℝ D
    have hh:ContDiff ℝ ω (fun y=>R false y+R true y):=(hR false).add (hR true)
    have he:S=L ∘ (fun y=>R false y+R true y):=rfl
    rw [he]
    ext1 v
    rw [jet_clm_apply L _ hh,hC]
    rfl
  have hAtt:jet Φ x n=-(r • (jet (R false) x n+jet (R true) x n)):=by
    rw [hΦ]
    change jet ((id:D→D)-S) x n=_
    have hs:jet ((id:D→D)-S) x n=jet (id:D→D) x n-jet S x n:=by
      unfold jet
      rw [iteratedFDeriv_sub contDiff_id (hS.of_le (by simp)),Pi.sub_apply,smul_sub]
    rw [hs,hID,hS',zero_sub]
  have he:coeffTensor (jet Φ x n)=
      linearCombination (fun _ : Bool=>-r) (fun j=>coeffTensor (jet (R j) x n)) :=by
    funext w
    rw [hAtt]
    simp only [coeffTensor,neg_apply,smul_apply,add_apply,PiLp.neg_apply,PiLp.smul_apply,
      PiLp.add_apply,smul_eq_mul,linearCombination,Fintype.sum_bool]
    ring
  rw [he]
  have hS₀:=allSplits_linearCombination (fun _ :Bool=>-r) (fun _=>c)
    (fun j=>coeffTensor (jet (R j) x n)) (fun j=>(hT j).1)
  have hT₀:=allTests_linearCombination (fun _ :Bool=>-r)
    (fun j=>coeffTensor (jet (R j) x n)) (fun _ _ v=>Real.sqrt (energy v)) (fun _=>c) (fun j=>(hT j).2)
  constructor
  · simpa only [Fintype.sum_bool,abs_neg,abs_of_nonneg hr,←two_mul,←mul_assoc] using hS₀
  · intro j v
    simpa only [Fintype.sum_bool,abs_neg,abs_of_nonneg hr,←two_mul,one_mul,←mul_assoc] using hT₀ j v
end
end ColdStartV13.SignedAngularPackedObservationPrice
#print axioms ColdStartV13.SignedAngularPackedObservationPrice.packed_price

