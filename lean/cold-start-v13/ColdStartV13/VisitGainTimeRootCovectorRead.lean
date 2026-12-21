import ColdStartV13.VisitGainTimeNativeRootCovector
import ColdStartV13.VisitGainTimeInitialRootFields

/-! Exact signed identification of the Eulerian root covector with
the θ-free physical h_Z vector that has its own Av square bill. -/
namespace ColdStartV13.VisitGainTimeRootCovectorRead
open Finset ContinuousLinearMap InnerProductSpace
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitCoefficientInitialPiolaLift
open ColdStartV13.VisitCoefficientInitialPiola
open ColdStartV13.VisitCoefficientInitialNativeLag
open ColdStartV13.VisitCoefficientInitialZeroFibre (gaussianScore)
open ColdStartV13.VisitFreshOutputEnergy
open ColdStartV13.VisitGainTimeNativeRootCovector (retainedCovector)
open ColdStartV13.VisitGainTimeInitialRootFields (lag)
open scoped RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem actual (C : Data d) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) (1/2))
    (θ : X→X≃ᵐX) (hθ : Matches C t θ) (x z₀ zβ v : X) (s : ℝ) :
    retainedCovector C t θ x z₀ zβ s v=inner ℝ (lag C t x s z₀ zβ) v := by
  let ψ := fun y : X×X=>θ y.1 y.2
  let Q := liftMap ψ (x,z₀)
  let M := fderiv ℝ (logChart C t θ) (x,z₀)
  let a := fun i : Fin d=>split (basisDir (true,i))
  have hd := VisitInitialEntropyDot.actual M Q zβ v s
  change retainedCovector C t θ x z₀ zβ s v=
    ∑ i : Fin d,(M (Q (a i))+s*inner ℝ zβ ((Q (a i)).2-(a i).2))*v i at hd
  have hR (i : Fin d) : M (Q (a i))=gaussianScore C t x z₀ (true,i) :=
    (VisitCoefficientInitialNativeLag.row C ht hθ (true,i) x z₀).symm
  have hT (i : Fin d) : (Q (a i)).2-(a i).2=
      tape (VisitCoefficientConcreteInitial.matrix C t) (true,i) x z₀ := by
    change (liftMap ψ (x,z₀) (a i)).2-(a i).2=_
    rw [liftMap_apply]
    exact (VisitCoefficientInitialNativeLag.tape_eq C ht hθ (true,i) x z₀).symm
  rw [hd,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [hR,hT,dotProduct,Pi.star_apply,star_trivial]
  apply Finset.sum_congr rfl
  intro i _
  change (gaussianScore C t x z₀ (true,i)+
    s*inner ℝ zβ (tape (VisitCoefficientConcreteInitial.matrix C t) (true,i) x z₀))*v i=
    v i*(gaussianScore C t x z₀ (true,i)+
      s*inner ℝ zβ (tape (VisitCoefficientConcreteInitial.matrix C t) (true,i) x z₀))
  exact mul_comm _ _

#print axioms actual
end
end ColdStartV13.VisitGainTimeRootCovectorRead
