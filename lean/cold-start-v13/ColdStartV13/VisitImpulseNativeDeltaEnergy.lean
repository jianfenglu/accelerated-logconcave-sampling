import ColdStartV13.VisitImpulseNativeDeltaColumn

namespace ColdStartV13.VisitImpulseNativeDeltaEnergy
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientLocalEndpoint ColdStartV13.VisitCoefficientLocalNativePrice
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientLocalZeroFibre
open ColdStartV13.VisitCoefficientLocalZeroVelocity ColdStartV13.VisitFreshFittedClock
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitCoefficientInitialEndpoint ColdStartV13.VisitCoefficientOmegaResidual
open ColdStartV13.VisitImpulseNativeDeltaRow ColdStartV13.VisitImpulseNativeDeltaColumn
open ColdStartV13.VisitProjectionWeights ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitCoefficientSourceBochner
open InformationTheory
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- Native physical velocity Δ includes the nonzero input score in δK,
not just the Gaussian-origin current. Each vertex uses the common
original θ=1 law. The value is in the Hilbert, not max-norm, pair. -/
def portDelta (C : Data d) (u : C.ClockChoice) (μ : Measure X) (x : X)
    (i : Root C.p) (a : Prefix C.p C.H) (term : Bool)
    (ζ : Reduction C.p C.H) (s p : ℝ) (y : ArraySpace (Total C.p C.H+1) d) (b : Bool) : X :=
  let l := List.ofFn a.2
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let j := nodeSlot C i a
  let β := gain p
  let e := full β (retained C.p C.H ζ s)
  let α := center C.frame x i.val l y
  let w := (readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
  let v := (s*reduced C.p C.H ζ j) • z μ β (normalizedRead β e y)
  let h := skewScore C hr.1 hr.2 α w v
  Δ C u i a term b α w +
    fderiv ℝ (clock b term C.frame hr.1 hr.2 α (u i a)) w h

def delta (C : Data d) (u : C.ClockChoice) (μ : Measure X) (x : X)
    (i : Root C.p) (a : Prefix C.p C.H) (term : Bool)
    (ζ : Reduction C.p C.H) (s p : ℝ) (y : ArraySpace (Total C.p C.H+1) d) : WithLp 2 (X×X) :=
  let q := portDelta C u μ x i a term ζ s p y
  WithLp.toLp 2 (q false,q true)

set_option maxHeartbeats 800000 in
theorem literal_coordinate (C : Data d) (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (term : Bool)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hp : 10≤p) (y : ArraySpace (Total C.p C.H+1) d)
    (k : Option Bool×Fin d) :
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    residual μ β e (nativeBare C u i a term .vel x k) (localN C u x i a term .vel k) y =
      k.1.elim 0 (fun b=>portDelta C u μ x i a term ζ s p y b k.2) := by
  intro β e
  let l := List.ofFn a.2
  let r := radius C.q i.val l
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let j := nodeSlot C i a
  let α := center C.frame x i.val l y
  let w := (readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
  let v := (s*reduced C.p C.H ζ j) • z μ β (normalizedRead β e y)
  let R := fun b=>Δ C u i a term b α w +
    fderiv ℝ (clock b term C.frame hr.1 hr.2 α (u i a)) w (skewScore C hr.1 hr.2 α w v)
  have he : localRetained ζ j s 1=retained C.p C.H ζ s := by
    funext k
    simp [localRetained]
  have hT : localT C x i a y=Y0 r α w.1 w.2 := by
    change includeBlock none (r⁻¹ • α)+localP j y=_
    simp only [localP,add_apply,ContinuousLinearMap.comp_apply,w,slots,Y0]
  have hm : (s*reduced C.p C.H ζ j) • includeBlock (some true) (z μ β (normalizedRead β e y)) =
      includeBlock (some true) v := (map_smul (includeBlock (some true)) _ _).symm
  change _=k.1.elim 0 (fun b=>R b k.2)
  have H := corrected_row C u μ x i a term ζ (s:=s) hp y k
  dsimp only at H
  change residual μ β (full β (localRetained ζ j s 1)) _ _ y= k.1.elim 0 _+
    (mtx C u i a term .vel (localT C x i a y)
      ((s*reduced C.p C.H ζ j) • includeBlock (some true)
        (z μ β (normalizedRead β (full β (localRetained ζ j s 1)) y)))) k at H
  have Hc := native_column C u i a term α w v k
  dsimp only at Hc
  change (mtx C u i a term .vel (Y0 r α w.1 w.2) (includeBlock (some true) v)) k=
    k.1.elim 0 (fun b=>(fderiv ℝ (clock b term C.frame hr.1 hr.2 α (u i a)) w
      (skewScore C hr.1 hr.2 α w v)) k.2) at Hc
  rw [he,show full β (retained C.p C.H ζ s)=e from rfl,hm,hT,Hc] at H
  rcases k with ⟨_|b,k⟩
  · simpa only [Option.elim_none,zero_add] using H
  · simpa only [R,Option.elim_some,PiLp.add_apply] using H

private theorem sum_packed (R : Bool→X) :
    (∑ k : Option Bool×Fin d,(k.1.elim 0 (fun b=>R b k.2))^2)=
      ‖WithLp.toLp 2 (R false,R true)‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2,Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool]
  simp [EuclideanSpace.real_norm_sq_eq,add_comm]

/-- Simultaneous Hilbert sum for the actual W/G velocity residuals. -/
theorem literal_square (C : Data d) (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (term : Bool)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hp : 10≤p) (y : ArraySpace (Total C.p C.H+1) d) :
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    ∑ k,(residual μ β e (nativeBare C u i a term .vel x k) (localN C u x i a term .vel k) y)^2 =
      ‖delta C u μ x i a term ζ s p y‖^2 := by
  intro β e
  let R := portDelta C u μ x i a term ζ s p y
  calc
    _ = ∑ k : Option Bool×Fin d,(k.1.elim 0 (fun b=>R b k.2))^2 := by
      apply Finset.sum_congr rfl
      intro k _
      exact congrArg (fun t : ℝ=>t^2) (literal_coordinate C u μ x i a term ζ (s:=s) hp y k)
    _ = _ := sum_packed R

/-- On the literal common phase law, the original velocity bill is
precisely the expectation of the physical squared Δ. -/
theorem energy_eq (C : Data d) (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (term : Bool)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hp : 10≤p) :
    let μ := Λ.condKernel x
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let L := (sourceRetainedJoint μ (axis β e) β).fst
    (∫⁻ y,ENNReal.ofReal (‖delta C u μ x i a term ζ s p y‖^2) ∂L)=
      VisitCoefficientLocalEndpoint.energy C u i a term .vel Λ ζ 1 s x p := by
  intro μ β e L
  have he : localRetained ζ (nodeSlot C i a) s 1=retained C.p C.H ζ s := by
    funext k
    simp [localRetained]
  unfold VisitCoefficientLocalEndpoint.energy energyAt
  dsimp only
  rw [he]
  apply lintegral_congr
  intro y
  exact congrArg ENNReal.ofReal (literal_square C u μ x i a term ζ (s:=s) hp y).symm

end
end ColdStartV13.VisitImpulseNativeDeltaEnergy
#print axioms ColdStartV13.VisitImpulseNativeDeltaEnergy.literal_coordinate
#print axioms ColdStartV13.VisitImpulseNativeDeltaEnergy.literal_square
#print axioms ColdStartV13.VisitImpulseNativeDeltaEnergy.energy_eq
