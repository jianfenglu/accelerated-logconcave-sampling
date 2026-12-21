import ColdStartV13.VisitGaussianPhysicalB
namespace ColdStartV13.VisitGaussianFixedBudget
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.ClockMatrixInverse
open ColdStartV13.VisitGaussianCutAction ColdStartV13.VisitGaussianMultiplier ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.VisitGaussianOperator ColdStartV13.VisitGaussianCarriedOperator ColdStartV13.VisitGaussianTensorSplits
open ColdStartV13.VisitGaussianPhysicalAxisJets ColdStartV13.VisitGaussianFrozenFiber ColdStartV13.VisitGaussianInverseSlots
open ColdStartV13.VisitGaussianPhysicalInverse ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowStars ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ClockAllSlotMatrixProduct
open private ColdStartV13.VisitGaussianPhysicalAxisJets.bank_matrix from ColdStartV13.VisitGaussianPhysicalAxisJets
open private ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth from ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.ClockProductRows ColdStartV13.ClockFittedAllSlots ColdStartV13.VisitGaussianJointFrozen ColdStartV13.VisitGaussianFixedCenter
open private ColdStartV13.VisitGaussianJointFrozen.jet_fd from ColdStartV13.VisitGaussianJointFrozen
open scoped ContDiff
noncomputable section
variable {ι L R:Type} [Fintype ι] [DecidableEq ι] [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] [Nonempty L] [Nonempty R]
local notation "E"=>V ι
local notation "W"=>V (Bool×ι)
local notation "J"=>V (Option Bool×ι)

theorem shrink {ρ R C:ℝ} (hρ:0≤ρ) (hR:0<R) (hle:ρ≤R) (hc:0≤C)
    (A:Mat ι) (hA:Smooth A) (w:E)(n:ℕ) (H:Split (jetMatrix R w A n) C):
    Split (jetMatrix ρ w A n) C:=by
  let q:=ρ/R
  have hq:0≤q:=div_nonneg hρ hR.le
  have hq1:q≤1:=(div_le_one hR).mpr hle
  have e:jetMatrix ρ w A n=fun d i j=>q^n*jetMatrix R w A n d i j:=by
    funext d i j
    change jet ρ d (A i j) w=q^n*jet R d (A i j) w
    rw [ColdStartV13.VisitGaussianJointFrozen.jet_fd ρ n d _ (hA i j) w,
      ColdStartV13.VisitGaussianJointFrozen.jet_fd R n d _ (hA i j) w,←mul_assoc,←mul_pow]
    dsimp [q];rw [div_mul_cancel₀ _ hR.ne']
  rw [e]
  have H':=split_scalar (q^n) H
  have he:|q^n| * C≤C:=by rw [abs_of_nonneg (pow_nonneg hq _)];exact mul_le_of_le_one_left hc (pow_le_one₀ hq hq1)
  intro p p₁ p₂ u v
  exact (H' p p₁ p₂ u v).trans (by gcongr)

/-- Fixed-center Gaussian random-tensor estimate in the exact factorial
normalization of Appendix A, including all carried identity slots, at any
smaller frozen radius and all admissible (j,s), with no dimension loss. -/
theorem budget {ρ R₀ C B Λ:ℝ} (hρ:0≤ρ) (hR:0<R₀) (hle:ρ≤R₀) (hC:0<C) (hB:0<B) (hΛ:0<Λ)
    (A:Mat (Option Bool×ι)) (hA:Smooth A) (x:E) (j s N:ℕ) (e:(Fin j⊕Ends)≃R⊕L)
    (hs:2*(s:ℝ)*B≤Λ) (hb:B≤Λ) (hjs:j+s≤N)
    (H:∀ w n,n≤N→Split (jetMatrix R₀ w A n) (C*B^n)):
    let U:=cut e (bank ρ (matrixField A) j)
    Complete ρ Λ s 0 (2*(C*((j.factorial:ℝ)*Λ^j))) (fun a b (z:W)=>U a b (includeBlock none x+twoBlocks z)):=by
  intro U
  apply from_matrix_banks (C:=C*((j.factorial:ℝ)*Λ^j)) (by positivity) hB hΛ A hA x j s e hs
  intro p hp w
  have h₀:=shrink hρ hR hle (show 0≤C*B^(p+j) by positivity) A hA w (p+j) (H w _ (by omega))
  have hj:(1:ℝ)≤j.factorial:=by exact_mod_cast Nat.factorial_pos j
  have hj':B^j≤(j.factorial:ℝ)*Λ^j:=(pow_le_pow_left₀ hB.le hb j).trans (le_mul_of_one_le_left (by positivity) hj)
  have hcap:C*B^(p+j)≤C*((j.factorial:ℝ)*Λ^j)*B^p:=by
    rw [pow_add];calc
      _=C*B^j*B^p:=by ring
      _≤_:=by gcongr
  intro P p₁ p₂ u v
  exact (h₀ P p₁ p₂ u v).trans (by gcongr)
end
end ColdStartV13.VisitGaussianFixedBudget
#print axioms ColdStartV13.VisitGaussianFixedBudget.budget
