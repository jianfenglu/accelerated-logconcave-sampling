import ColdStartV13.VisitGainTimeInitialRootFields

/-! The position port of the same original initial log-lag
covector. Its true native square is already paid by the sum used
for h_Z and requires no fresh positional score estimate. -/
namespace ColdStartV13.VisitGainTimeInitialPositionLag
open Set Finset MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitCoefficientInitialNativeLag (logChart)
open ColdStartV13.VisitCoefficientInitialZeroFibre (gaussianScore)
open ColdStartV13.VisitCoefficientInitialPiola (tape)
open ColdStartV13.VisitCoefficientInitialNativePrice (bareScore)
open ColdStartV13.VisitCoefficientInitialEndpoint (scoreN)
open ColdStartV13.VisitCoefficientMaterialAdjoint (residual)
open ColdStartV13.VisitCoefficientFreshRefresh (port)
open ColdStartV13.VisitCoefficientInitialPiolaLift (split)
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitFreshOutputEnergy (liftMap liftMap_apply)
open ColdStartV13.VisitImpulseCompactLagRead (pair_port)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def position (C : Data d) (t : ℝ) (x : X) (s : ℝ) (z₀ zβ : X) : X :=
  WithLp.toLp 2 (fun i : Fin d=>gaussianScore C t x z₀ (false,i)+
    s*inner ℝ zβ (tape (VisitCoefficientConcreteInitial.matrix C t) (false,i) x z₀))

theorem row (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (ζ : Reduction C.p C.H)
    (s : ℝ) {p : ℝ} (hp : 10≤p) (y : ArraySpace (Total C.p C.H+1) d) (i : Fin d) :
    let b := gain p
    let e := full b (retained C.p C.H ζ s)
    let z₀ := readBlock ((0:Fin (Total C.p C.H)).castSucc) y
    let zβ := z μ b (normalizedRead b e y)
    residual μ b e (bareScore C t x (false,i)) (scoreN C t x (false,i)) y =
      position C t x s z₀ zβ i := by
  intro b e z₀ zβ
  obtain ⟨θ,hθ⟩ := VisitInitialEntropyJointAverage.matches_exists C ht
  let r := (0:Fin (Total C.p C.H)).castSucc
  have h := VisitStackNativeInitialLagMark.row C ht μ x ζ (s:=s) hp y (false,i) θ hθ
  dsimp only at h
  change residual μ b e (bareScore C t x (false,i)) (scoreN C t x (false,i)) y=_ at h
  rw [h]
  let ψ := fun w : X×X=>θ w.1 w.2
  let v := split (basisDir (false,i))
  change ((fderiv ℝ (logChart C t θ) (x,z₀)).comp (liftMap ψ (x,z₀))) v+
    inner ℝ (lift e zβ) (port r ((liftMap ψ (x,z₀) v).2-v.2))=_
  have hRow := VisitCoefficientInitialNativeLag.row C ht hθ (false,i) x z₀
  have hTape := VisitCoefficientInitialNativeLag.tape_eq C ht hθ (false,i) x z₀
  dsimp only at hRow hTape
  change _=gaussianScore C t x z₀ (false,i)+
    s*inner ℝ zβ (tape (VisitCoefficientConcreteInitial.matrix C t) (false,i) x z₀)
  have he : e r=s := VisitInitialEntropyCompactColumn.length_root C.H ζ b s
  rw [←hRow,liftMap_apply,←hTape,pair_port,he]

theorem energy (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (s : ℝ) (x : X) {p : ℝ} (hp : 10≤p) :
    let μ := Λ.condKernel x
    let b := gain p
    let e := full b (retained C.p C.H ζ s)
    let root := fun y : ArraySpace (Total C.p C.H+1) d=>readBlock ((0:Fin (Total C.p C.H)).castSucc) y
    let zβ := fun y=>z μ b (normalizedRead b e y)
    let ρ := (sourceRetainedJoint μ (axis b e) b).fst
    (∫⁻ y,ENNReal.ofReal (‖position C t x s (root y) (zβ y)‖^2) ∂ρ)≤
      VisitCoefficientInitialOmega.scoreEnergy C t Λ ζ s x p := by
  intro μ b e root zβ ρ
  apply lintegral_mono
  intro y
  apply ENNReal.ofReal_le_ofReal
  change ‖position C t x s (root y) (zβ y)‖^2≤
    ∑ k : Bool×Fin d,(residual μ b e (bareScore C t x k) (scoreN C t x k) y)^2
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,Fintype.sum_bool]
  have he (i : Fin d) : position C t x s (root y) (zβ y) i =
    residual μ b e (bareScore C t x (false,i)) (scoreN C t x (false,i)) y :=
    (row C ht μ x ζ s hp y i).symm
  simp only [he]
  exact le_add_of_nonneg_left (by positivity)

#print axioms row
#print axioms energy
end
end ColdStartV13.VisitGainTimeInitialPositionLag

