import ColdStartV13.V13SignedAngularForceReadoutPrice
open Set Filter Finset Polynomial
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowMajorant ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowTensorSums ColdStartV13.ImplicitRowIntegralRecurrence
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open private ColdStartV13.ImplicitRowMajorant.trunc_coeff_eq from ColdStartV13.ImplicitRowMajorant
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTaylor
namespace ColdStartV13.SignedAngularComposedReadoutBudget
noncomputable section

open ColdStartV13.ImplicitRowUniformLocal ColdStartV13.ImplicitRowLeastBudget
open ColdStartV13.ImplicitRowAffineStars ColdStartV13.ImplicitRowStars ColdStartV13.ImplicitRowGeometricStar
open ColdStartV13.ImplicitRowAffinePush ColdStartV13.ImplicitRowAffineExpansion
open ColdStartV13.ImplicitRowFinitePrimitive ColdStartV13.SignedAngularForceReadoutPrice

variable {ι J:Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι

/-- When the implicit proof certifies the normalized displacement
jets, the actual force readout jets satisfy a dimension-free
all-split/tested cap. No spatial moment of a raw mark is charged. -/
theorem uniform_readout_budget (f : J→E→E) (Y d : E→J→E)
    (hY : ∀ j, ContDiff ℝ ω (fun z=>Y z j)) (hd : ∀ j, ContDiff ℝ ω (fun z=>d z j))
    (x:E) {a:ℝ} (ha:0≤a) (j:J) (hf:∀j,ContDiff ℝ ω (f j))
    (hForce : ∀ j k, 0<k →
      allSplits (coeffTensor (fJet f Y x j k)) (a*(2:ℝ)^k) ∧
      allTests (coeffTensor (fJet f Y x j k)) (fun _ w=>Real.sqrt (energy w)) (a*(2:ℝ)^k))
    (hAffine : ∀ j, allSplits (coeffTensor (dJet d x j 1)) 1)
    (hdZero : ∀ j k, 1<k → dJet d x j k=0)
    (hPush : ∀ {k : ℕ} (γ : Composition k) (s : Fin γ.length)
      (e : Fin (γ.blocks.get s) ≃ PUnit.{1}) (j : J) (w : ι→ℝ),
      energy (affinePush e
        (childCoeff γ.blocks (fun p=>dJet d x j (γ.blocks.get p)) s) w)≤energy w)
    (c : ℕ→ℝ) {n : ℕ} (hn : 0<n)
    (hbud : ∀ l,0<l → l≤n →
      c l ∈ budgetSet (rowTensor Y d x l) (fun _ w=>Real.sqrt (energy w)))
    (hRate:∀ l,0<l→l≤n→c l≤(8:ℝ)^l) :
    allSplits (coeffTensor (jet (fun y=>f j (Y y j)) x n)) (a*64^n) ∧
    allTests (coeffTensor (jet (fun y=>f j (Y y j)) x n)) (fun _ v=>Real.sqrt (energy v)) (a*64^n) :=by
  have h := ordered_uniform_controls f Y d hY hd x ha hForce hAffine hdZero hPush c hn hbud
  obtain ⟨hS,hT⟩:=compose_readout f Y hY hf x j n (fun γ=>a*geomFactor c γ) (h.2 j)
  set T:=coeffTensor (jet (fun y=>f j (Y y j)) x n)
  have hsum : ∑γ:Composition n,a*geomFactor c γ≤a*64^n:=by
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (geom_sum_rate c n (fun l hl hln=>⟨(hbud l hl hln).1,hRate l hl hln⟩)) ha
  exact (budgetSet_mono (T:=fun _:Unit=>T) (H:=fun _ w=>Real.sqrt (energy w))
    (fun _ _=>Real.sqrt_nonneg _) (show (∑γ:Composition n,a*geomFactor c γ)∈
      budgetSet (fun _:Unit=>T) (fun _ w=>Real.sqrt (energy w)) from
      ⟨sum_nonneg fun γ _=>mul_nonneg ha (h.1 γ),fun _=>⟨hS,hT⟩⟩) hsum).2 ()

end
end ColdStartV13.SignedAngularComposedReadoutBudget
#print axioms ColdStartV13.SignedAngularComposedReadoutBudget.uniform_readout_budget

