import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectPhysicalRows
import ColdStartV13.V0808DirectPhysicalSquarePrice

/-! On the same sampled-length physical source ρ, the literal manuscript
lag square is paid by the true two-port score energy and the literal
velocity square is the actual delta energy exactly. No estimate for
the zero-length endpoint or Fejér fit is needed for these identities. -/
namespace ColdStartV13.V0808DirectPhysicalRowSquares
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitCoefficientReadJets (z normalizedRead)
open ColdStartV13.VisitCoefficientInitialNativePrice (bareScore bareDelta)
open ColdStartV13.VisitCoefficientInitialEndpoint (scoreN)
open ColdStartV13.VisitInitialLagMarkedEnergy (mark)
open ColdStartV13.VisitCoefficientMaterialAdjoint (residual)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.V0808DirectPhysicalRows (lag)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem energies (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (s : ℝ) (x : X) {p : ℝ} (hp : 10≤p) :
    let μ := Λ.condKernel x
    let b := gain p
    let e := full b (retained C.p C.H ζ s)
    let root := fun y : ArraySpace (Total C.p C.H+1) d=>readBlock ((0:Fin (Total C.p C.H)).castSucc) y
    let zβ := fun y=>z μ b (normalizedRead b e y)
    let ρ := (sourceRetainedJoint μ (axis b e) b).fst
    (∫⁻ y,ENNReal.ofReal (‖lag C t x s (root y) (zβ y)‖^2) ∂ρ)≤
      V0808DirectPhysicalSquarePrice.scoreEnergy C t Λ ζ s x p ∧
    (∫⁻ y,ENNReal.ofReal (‖mark C.frame t x (root y) .delta‖^2) ∂ρ)=
      V0808DirectPhysicalSquarePrice.deltaEnergy C t Λ ζ s x p := by
  intro μ b e root zβ ρ
  constructor
  · apply lintegral_mono
    intro y
    obtain ⟨hL,_⟩ := V0808DirectPhysicalRows.actual C ht μ x ζ s hp y
    apply ENNReal.ofReal_le_ofReal
    change ‖lag C t x s (root y) (zβ y)‖^2≤
      ∑ k : Bool×Fin d,(residual μ b e (bareScore C t x k) (scoreN C t x k) y)^2
    rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,Fintype.sum_bool]
    have he (i : Fin d) :
        lag C t x s (root y) (zβ y) i=
          residual μ b e (bareScore C t x (true,i)) (scoreN C t x (true,i)) y := (hL i).symm
    simp only [he]
    exact le_add_of_nonneg_right (by positivity)
  · apply lintegral_congr
    intro y
    obtain ⟨_,hD⟩ := V0808DirectPhysicalRows.actual C ht μ x ζ s hp y
    change ENNReal.ofReal (‖mark C.frame t x (root y) .delta‖^2)=
      ENNReal.ofReal (∑i : Fin d,(residual μ b e (bareDelta C t x i) (fun _=>0) y)^2)
    rw [EuclideanSpace.real_norm_sq_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun q : ℝ=>q^2) (hD i).symm

end
end ColdStartV13.V0808DirectPhysicalRowSquares

#assert_standard_axioms ColdStartV13.V0808DirectPhysicalRowSquares.energies
#print axioms ColdStartV13.V0808DirectPhysicalRowSquares.energies
