import ColdStartV13.VisitImpulseNativeDeltaEnergy
import ColdStartV13.VisitImpulseNativeLagBill

namespace ColdStartV13.VisitImpulseNativeMixedBill
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientLocalEndpoint ColdStartV13.VisitCoefficientLocalNativePrice
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitCoefficientInitialEndpoint ColdStartV13.VisitCoefficientNativeTwoFields
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientBlockExtraction
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientActiveBudget ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitImpulseNativeLagBill ColdStartV13.VisitImpulseNativeDeltaEnergy
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainLag
open InformationTheory
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- Term to price in §6.5, on the genuine conditional W/G-containing
array. The hhat and Delta are evaluated on the very same draw, with no
replacement of the off-diagonal weighted current by its Gaussian one. -/
def cross (C : Data d) (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (s p : ℝ) : ℝ≥0∞ :=
  let l := List.ofFn a.2
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let j := nodeSlot C i a
  let β := gain p
  let e := full β (retained C.p C.H ζ s)
  let μ := Λ.condKernel x
  let L := (sourceRetainedJoint μ (axis β e) β).fst
  ∫⁻ y,(let α := center C.frame x i.val l y
        let w := (readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
        let Θ := fun z=>phi0 C.frame hr.1 hr.2 (u i a) (α,z)
        let h := hhatCLM Θ (VisitImpulseNativeNonzeroAdjoint.pA μ β e j y) w
        ENNReal.ofReal |h (WithLp.ofLp (delta C u μ x i a false ζ s p y))|) ∂L

/-- Actual per-fibre mixed test paid by only the original lag/velocity
rows. This bound concerns the absolute integrand itself, not an
independent draw or a pointwise conditional fourth bound. -/
theorem per_fibre (C : Data d) (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    {s p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16)) (hp : 10≤p) :
    cross C u Λ x i a ζ s p ≤ ENNReal.ofReal (1/2)*
      (energy C u i a false .lag Λ ζ 1 s x p+energy C u i a false .vel Λ ζ 1 s x p) := by
  let l := List.ofFn a.2
  let r := radius C.q i.val l
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let j := nodeSlot C i a
  let β := gain p
  let e := full β (retained C.p C.H ζ s)
  let μ := Λ.condKernel x
  let L := (sourceRetainedJoint μ (axis β e) β).fst
  let D := fun y=>delta C u μ x i a false ζ s p y
  let H := fun y=>
    let α := center C.frame x i.val l y
    let w := (readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
    let Θ := fun z=>phi0 C.frame hr.1 hr.2 (u i a) (α,z)
    (hhatCLM Θ (VisitImpulseNativeNonzeroAdjoint.pA μ β e j y) w).comp
      (prodContinuousLinearEquiv 2 ℝ X X).toContinuousLinearMap
  let H₂ := fun y=>ENNReal.ofReal (‖r⁻¹ • H y‖^2)
  let D₂ := fun y=>ENNReal.ofReal (‖D y‖^2)
  have he : localRetained ζ j s 1=retained C.p C.H ζ s := by
    funext k
    simp [localRetained]
  have hc : (∫⁻ y,H₂ y ∂L)≤energy C u i a false .lag Λ ζ 1 s x p := by
    have hh := VisitImpulseNativeLagBill.native_energy C u Λ x i a ζ (s:=s) hp
    dsimp only at hh
    have he' : localRetained ζ (nodeSlot C i a) s 1=retained C.p C.H ζ s := he
    simpa only [he'] using hh
  have hd : (∫⁻ y,D₂ y ∂L)=energy C u i a false .vel Λ ζ 1 s x p :=
    energy_eq C u Λ x i a false ζ (s:=s) hp
  have hm : Measurable D₂ := by
    let T := localT C x i a
    let P := localP (d:=d) j
    let B := nativeBare C u i a false .vel x
    let F := mtx C u i a false .vel
    have hB := (priced C (show (0:ℝ)∈Icc (0:ℝ) (1/2) by norm_num) u μ x i a ζ
      ⟨1,by simp⟩ hs hp false .vel).1
    obtain ⟨hT,_,_,_,_,_,_⟩ := VisitCoefficientNativeChartData.native C x r i.val l j
      (slot_at C i a) ζ β s 1
    have hR (k : Option Bool×Fin d) : ContDiff ℝ 1 (residual μ β e (B k) (Nrow T P F k)) :=
      VisitCoefficientResidualMotion.smooth μ (physical_gain hp).2.2 e (B k) (hB k) _
        ((rowMap P k).contDiff.comp ((regular C u i a false .vel).comp (hT.of_le (by simp))))
    have hD : D₂=fun y=>ENNReal.ofReal (∑ k,(residual μ β e (B k) (Nrow T P F k) y)^2) := by
      funext y
      exact congrArg ENNReal.ofReal (literal_square C u μ x i a false ζ (s:=s) hp y).symm
    rw [hD]
    exact (continuous_finsetSum _ (fun k _=>(hR k).continuous.pow 2)).measurable.ennreal_ofReal
  change (∫⁻ y,ENNReal.ofReal |H y (D y)| ∂L)≤_
  calc
    _ ≤ ∫⁻ y,ENNReal.ofReal (1/2)*(H₂ y+D₂ y) ∂L := by
      apply lintegral_mono
      intro y
      dsimp only [H₂,D₂]
      rw [←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),←ENNReal.ofReal_mul (by norm_num : 0≤(1/2:ℝ))]
      exact ENNReal.ofReal_le_ofReal ((VisitImpulseClockCross.radius_pair (H y) (D y) hr.1 hr.2).trans_eq (by ring))
    _ = ENNReal.ofReal (1/2)*((∫⁻ y,H₂ y ∂L)+∫⁻ y,D₂ y ∂L) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right _ hm]
    _ ≤ _ := mul_le_mul_right (add_le_add hc hd.le) _

end
end ColdStartV13.VisitImpulseNativeMixedBill
#print axioms ColdStartV13.VisitImpulseNativeMixedBill.per_fibre
