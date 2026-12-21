import ColdStartV13.VisitInitialEntropyJointAverage
import ColdStartV13.VisitGainTimeInitialAvEnergy

/-! Original literal h_Z and Delta vector rows on the same retained
array; this separates the score and velocity energies before the
Hessian in the initial time derivative is contracted. -/
namespace ColdStartV13.VisitGainTimeInitialRootFields
open Set Finset MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientInitialNativeLag ColdStartV13.VisitCoefficientInitialNativePrice
open ColdStartV13.VisitCoefficientInitialEndpoint ColdStartV13.VisitCoefficientInitialBareMotion
open ColdStartV13.VisitCoefficientInitialBareRows ColdStartV13.VisitCoefficientInitialPiolaLift
open ColdStartV13.VisitCoefficientInitialPiola ColdStartV13.VisitCoefficientInitialZeroFibre
open ColdStartV13.VisitFreshPhysicalSplit ColdStartV13.VisitFreshOutputEnergy
open ColdStartV13.VisitInitialLagMarkedEnergy
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientLieDivergence
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitTerminalCharts
open ColdStartV13.VisitImpulseCompactLagRead
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitRetainedArrayBayes
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {d : ℕ}
local notation "X" => Space d

def lag (C : Data d) (t : ℝ) (x : X) (s : ℝ) (z₀ zβ : X) : X :=
  WithLp.toLp 2 (fun i : Fin d=>gaussianScore C t x z₀ (true,i)+
    s*inner ℝ zβ (tape (VisitCoefficientConcreteInitial.matrix C t) (true,i) x z₀))

theorem rows (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (ζ : Reduction C.p C.H)
    (s : ℝ) {p : ℝ} (hp : 10≤p) (y : ArraySpace (Total C.p C.H+1) d) :
    let b := gain p
    let e := full b (retained C.p C.H ζ s)
    let z₀ := readBlock ((0:Fin (Total C.p C.H)).castSucc) y
    let zβ := z μ b (normalizedRead b e y)
    (∀i : Fin d,residual μ b e (bareScore C t x (true,i)) (scoreN C t x (true,i)) y=
      lag C t x s z₀ zβ i) ∧
    (∀i : Fin d,residual μ b e (bareDelta C t x i) (fun _=>0) y=
      mark C.frame t x z₀ .delta i) := by
  intro b e z₀ zβ
  obtain ⟨θ,hθ⟩ := VisitInitialEntropyJointAverage.matches_exists C ht
  let r := (0:Fin (Total C.p C.H)).castSucc
  constructor
  · intro i
    have h := VisitStackNativeInitialLagMark.row C ht μ x ζ (s:=s) hp y (true,i) θ hθ
    dsimp only at h
    change residual μ b e (bareScore C t x (true,i)) (scoreN C t x (true,i)) y=_ at h
    rw [h]
    let ψ := fun w : X×X=>θ w.1 w.2
    let v := split (basisDir (true,i))
    change ((fderiv ℝ (logChart C t θ) (x,z₀)).comp (liftMap ψ (x,z₀))) v+
      inner ℝ (lift e zβ) (VisitCoefficientFreshRefresh.port r ((liftMap ψ (x,z₀) v).2-v.2))=_
    have hRow := VisitCoefficientInitialNativeLag.row C ht hθ (true,i) x z₀
    have hTape := VisitCoefficientInitialNativeLag.tape_eq C ht hθ (true,i) x z₀
    dsimp only at hRow hTape
    change _=gaussianScore C t x z₀ (true,i)+
      s*inner ℝ zβ (tape (VisitCoefficientConcreteInitial.matrix C t) (true,i) x z₀)
    have he : e r=s := VisitInitialEntropyCompactColumn.length_root C.H ζ b s
    rw [←hRow,liftMap_apply,←hTape,pair_port,he]
  · intro i
    have hr : r=0 := Fin.ext rfl
    simp [bareDelta,elem,zslot,z₀,r,hr,VisitCoefficientMaterialAdjoint.residual,
      rowAdjoint,ClockWeightedDivergence.divergence]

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
      VisitCoefficientInitialOmega.scoreEnergy C t Λ ζ s x p ∧
    (∫⁻ y,ENNReal.ofReal (‖mark C.frame t x (root y) .delta‖^2) ∂ρ)=
      VisitCoefficientInitialOmega.deltaEnergy C t Λ ζ s x p := by
  intro μ b e root zβ ρ
  constructor
  · apply lintegral_mono
    intro y
    obtain ⟨hL,_⟩ := rows C ht μ x ζ s hp y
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
    obtain ⟨_,hD⟩ := rows C ht μ x ζ s hp y
    change ENNReal.ofReal (‖mark C.frame t x (root y) .delta‖^2)=
      ENNReal.ofReal (∑i : Fin d,(residual μ b e (bareDelta C t x i) (fun _=>0) y)^2)
    rw [EuclideanSpace.real_norm_sq_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun q : ℝ=>q^2) (hD i).symm

#print axioms rows
#print axioms energies
end
end ColdStartV13.VisitGainTimeInitialRootFields
