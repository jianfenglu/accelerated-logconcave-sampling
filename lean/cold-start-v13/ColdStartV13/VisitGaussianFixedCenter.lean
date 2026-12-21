import ColdStartV13.VisitGaussianFrozenFiber
import ColdStartV13.VisitGaussianClockKernel
namespace ColdStartV13.VisitGaussianFixedCenter
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.ClockMatrixInverse
open ColdStartV13.VisitGaussianCutAction ColdStartV13.VisitGaussianMultiplier ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.VisitGaussianOperator ColdStartV13.VisitGaussianCarriedOperator ColdStartV13.VisitGaussianTensorSplits
open ColdStartV13.VisitGaussianPhysicalAxisJets ColdStartV13.VisitGaussianFrozenFiber ColdStartV13.VisitGaussianInverseSlots
open ColdStartV13.VisitGaussianPhysicalInverse ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowStars ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ClockAllSlotMatrixProduct
open private ColdStartV13.VisitGaussianPhysicalAxisJets.bank_matrix from ColdStartV13.VisitGaussianPhysicalAxisJets
open private ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth from ColdStartV13.GaussianSobolevGrowth
open scoped ContDiff
noncomputable section
variable {ι L R:Type} [Fintype ι] [DecidableEq ι] [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] [Nonempty L] [Nonempty R]
local notation "E"=>V ι
local notation "W"=>V (Bool×ι)
local notation "J"=>V (Option Bool×ι)
def twoCoordinates: (Bool×ι)↪(Option Bool×ι):=⟨fun p=>(some p.1,p.2),by intro a b h;exact Prod.ext (Option.some.inj (congrArg (Prod.fst (α:=Option Bool) (β:=ι)) h)) (congrArg (Prod.snd (α:=Option Bool) (β:=ι)) h)⟩
def twoBlocks:W→L[ℝ]J:=(includeBlock (some false)).comp (projectBlock false)+(includeBlock (some true)).comp (projectBlock true)
theorem twoBlocks_basis (p:Bool×ι):twoBlocks (basisDir p)=basisDir (twoCoordinates p):=by
  change twoBlocks (basisDir p)=basisDir (some p.1,p.2)
  apply PiLp.ext;intro j
  rcases p with ⟨b,i⟩;rcases j with ⟨c,k⟩
  cases b <;> cases c with
  | none=>simp [twoBlocks,basisDir,EuclideanSpace.single]
  | some c=>cases c <;> simp [twoBlocks,basisDir,EuclideanSpace.single,Prod.ext_iff]

/-- Random-test form of an all-split physical Gaussian coefficient bank, on
the original two-block Gaussian with every center fixed. The extra j derivative
slots may be on either side, including center slots, and carried identity
indices are free. Tests are NOT weighted by an artificial Gaussian center. -/
theorem from_matrix_banks {ρ C B Λ:ℝ} (hC:0<C) (hB:0<B) (hΛ:0<Λ)
    (A:Mat (Option Bool×ι)) (hA:Smooth A) (x:E) (j s:ℕ) (e:(Fin j⊕Ends)≃R⊕L)
    (hs:2*(s:ℝ)*B≤Λ) (H:∀ p≤s,∀ w,Split (jetMatrix ρ w A (p+j)) (C*B^p)):
    let U:=cut e (bank ρ (matrixField A) j)
    Complete ρ Λ s 0 (2*C) (fun a b (z:W)=>U a b (includeBlock none x+twoBlocks z)):=by
  intro U
  have hU (i:L→Option Bool×ι) (k:R→Option Bool×ι):ContDiff ℝ ∞ (U i k):=
    ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth ρ _ (hA _ _)
  apply fibre_complete twoCoordinates twoBlocks twoBlocks_basis (includeBlock none x) hC hB hΛ U hU s hs
  intro p hp w
  apply bank_cut ρ (bank ρ (matrixField A) j) e p w (by positivity)
  rw [nested]
  apply allSplits_rename
  have hh:=H p hp w
  exact (congrArg (fun f=>allSplits f (C*B^p)) (ColdStartV13.VisitGaussianPhysicalAxisJets.bank_matrix ρ A (p+j) w)).mpr (allSplits_rename _ hh)

end
end ColdStartV13.VisitGaussianFixedCenter
#print axioms ColdStartV13.VisitGaussianFixedCenter.twoBlocks_basis
#print axioms ColdStartV13.VisitGaussianFixedCenter.from_matrix_banks
