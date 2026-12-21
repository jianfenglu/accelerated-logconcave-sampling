import ColdStartV13.VisitGaussianClockPowers
namespace ColdStartV13.VisitGaussianNoiseCut
open Finset Set MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.VisitAllGaussianEnergy
open ColdStartV13.VisitGaussianMultiplier ColdStartV13.VisitGaussianCutAction ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.VisitGaussianOperator ColdStartV13.VisitGaussianFrozenFiber ColdStartV13.VisitGaussianFixedCenter
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ClockMatrixInverse ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.VisitGaussianPhysicalInverse ColdStartV13.VisitGaussianPhysicalMultiplier ColdStartV13.VisitGaussianInverseSlots
open ColdStartV13.VisitGaussianPhysicalOutput ColdStartV13.ImplicitRowTensorSlots ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowStars ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.VisitGaussianPhysicalLeaves ColdStartV13.VisitGaussianFixedBudget
open private ColdStartV13.ForceCumulantPullback.zeroExtension ColdStartV13.ForceCumulantPullback.sum_extension_mul ColdStartV13.ForceCumulantPullback.zeroExtension_energy from ColdStartV13.ForceCumulantPullback
open private ColdStartV13.ImplicitRowTensorPadding.energy_restrict_le from ColdStartV13.ImplicitRowTensorPadding
open private ColdStartV13.ClockAllSlotMatrixProduct.transpose_tensor from ColdStartV13.ClockAllSlotMatrixProduct
open scoped ContDiff
noncomputable section
variable {ι α β κ:Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β] [Fintype κ]
local notation "E"=>V ι
local notation "W"=>V (Bool×ι)
local notation "J"=>V (Option Bool×ι)

theorem kernel_restrict (a:α↪κ) (b:β↪κ) (A:κ→κ→E→ℝ) (ρ C:ℝ) (p:ℕ) (z:E)
    (H:KernelBound ρ A p z C):KernelBound ρ (fun i j=>A (a i) (b j)) p z C:=by
  intro m
  let m':=ColdStartV13.ForceCumulantPullback.zeroExtension a m
  let F:=fun (w:Fin p→ι) (j:κ)=>∑ i,scaledDerivatives ρ (List.ofFn w) (A i j) z*m' i
  have h(w:Fin p→ι)(j:β): (∑ i,scaledDerivatives ρ (List.ofFn w) (A (a i) (b j)) z*m i)=F w (b j):=by
    simpa only [F,m',mul_comm] using (ColdStartV13.ForceCumulantPullback.sum_extension_mul a m (fun i=>scaledDerivatives ρ (List.ofFn w) (A i (b j)) z)).symm
  simp_rw [h]
  have hh:=sum_le_sum (s:=univ) (fun (w:Fin p→ι) _=>ColdStartV13.ImplicitRowTensorPadding.energy_restrict_le b (F w))
  have he:=ColdStartV13.ForceCumulantPullback.zeroExtension_energy a m
  exact hh.trans ((H m').trans_eq (congrArg (fun x=>C^2*x) he))

def restricted (A:Mat (Option Bool×ι)) (x:E) (a:α↪Option Bool×ι) (b:β↪Option Bool×ι) (i:α)(j:β)(z:W):ℝ:=
  A (a i) (b j) (includeBlock none x+twoBlocks z)

theorem noise_bank (A:Mat (Option Bool×ι)) (hA:Smooth A) (x:E) (a:α↪Option Bool×ι) (b:β↪Option Bool×ι)
    (ρ C:ℝ) (hc:0≤C) (p:ℕ) (H:∀ y,Split (jetMatrix ρ y A p) C) (z:W):
    KernelBound ρ (restricted A x a b) p z C:=by
  let AT:=fun i j=>A j i
  have HF (y:J):Split (jetMatrix ρ y AT p) C:=by
    change allSplits (matrixTensor (transpose (jetMatrix ρ y A p))) C
    rw [ColdStartV13.ClockAllSlotMatrixProduct.transpose_tensor]
    exact allSplits_rename _ (H y)
  apply restrict_kernel twoCoordinates twoBlocks twoBlocks_basis (includeBlock none x) ρ (fun i j=>A (a i) (b j)) (fun i j=>hA _ _) p z
  apply kernel_restrict a b A
  exact endpoint_kernel ρ AT p _ hc (HF _)

theorem noise_good (A:Mat (Option Bool×ι)) (hA:Smooth A) (x:E) (a:α↪Option Bool×ι) (b:β↪Option Bool×ι)
    {ρ:ℝ} (hρ:0<ρ) (C:ℕ→ℝ) (hc:∀n,0≤C n) (H:∀ n y,Split (jetMatrix ρ y A n) (C n)):
    ∀i j,Good (restricted A x a b i j):=by
  classical
  exact good_of_banks hρ _ (fun i j=>(hA (a i) (b j)).comp (contDiff_const.add (twoBlocks (ι:=ι)).contDiff)) C
    (fun p z=>noise_bank A hA x a b ρ _ (hc p) p (H p) z)

theorem noise_operator {ρ Λ C D:ℝ} (hΛ:0<Λ) (hC:0<C) (hD:0<D) (A:Mat (Option Bool×ι)) (hA:Smooth A)
    (x:E) (a:α↪Option Bool×ι) (b:β↪Option Bool×ι) (s:ℕ) (hs:2*(s:ℝ)*D≤Λ)
    (H:∀ p≤s,∀ y,Split (jetMatrix ρ y A p) (C*D^p)):Operator ρ Λ s 0 (2*C) (restricted A x a b):=by
  intro V hV M hM HB n hn
  have h:=base_multiplier hC hD hΛ hM (restricted A x a b) V
    (fun i j=>(hA (a i) (b j)).comp (contDiff_const.add (twoBlocks (ι:=ι)).contDiff)) (fun i=>(hV i).smooth) s hs
    (fun p hp z=>noise_bank A hA x a b ρ _ (by positivity) p (H p hp) z)
    (fun _ _ w i=>((hV i).scaleDer ρ _).memSq) HB n hn
  exact h.2.trans_eq (by ring)
end
end ColdStartV13.VisitGaussianNoiseCut
#print axioms ColdStartV13.VisitGaussianNoiseCut.noise_good
#print axioms ColdStartV13.VisitGaussianNoiseCut.noise_operator
