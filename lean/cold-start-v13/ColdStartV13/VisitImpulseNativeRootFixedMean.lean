import ColdStartV13.VisitImpulseNativeRootScalar
import ColdStartV13.VisitImpulseNativeScheduledRootLaw
import ColdStartV13.VisitImpulseNativePhaseMoment

namespace ColdStartV13.VisitImpulseNativeRootFixedMean
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitInitialEntropyMaterial ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitImpulseNativeRootAvLog ColdStartV13.VisitImpulseNativeRootScalar
open ColdStartV13.VisitImpulseNativePhaseSource ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitImpulseNativeStaticRootPack ColdStartV13.VisitImpulseScheduledFibrePrice
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSparePhysical
open ColdStartV13.GibbsCurvature ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.ExponentialSquareMoment
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

/-- The original initial clock mean is exactly the same real
conditional old-X/raw mean of its native root scalar. -/
theorem actual (C : Data d) (hh : h+1=C.H) (ξ : ℝ) (history : ℕ→ℝ×ℝ)
    (jstep time : ℕ) (g₁ g₂ w : ℝ) (hw : 10≤w) :
    let nw := Wn C.p h
    let n := (paddedRows C.p (h+1) nw g₁ g₂).length
    let ζ : Fin n→ℝ := fun _=>1
    let Λ := phaseLaw C.frame h ξ history (jstep+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (jstep+1)).1
    let μ := rawLaw C.frame h ξ history jstep (h+1) nw time g₁ g₂ (paths C.p h) ζ w
    let β := precisionGain w
    let s := sampleLength (1/16) g₁ g₂
    let v := full β (retained C.p C.H (fun _=>⟨1,by norm_num⟩) s)
    let J := lift (d:=d) (basis (0:Fin (n+1)))
    (∫ y,j (ref C) J (chartT C.frame C.p1 J) (1/2) y ∂μ)=
      ∫ x,∫ y,row C (x,y) ∂(sourceRetainedJoint (Λ.condKernel x) (axis β v) β).fst ∂Λ.fst := by
  intro nw n ζ Λ μ β s v J
  have hΛ := phaseLaw_hasMoment C.frame h ξ history (jstep+1)
  let : IsProbabilityMeasure Λ := hΛ.1
  let P := ref C
  let M := phase Λ β v
  let : IsProbabilityMeasure M := by unfold M phase; infer_instance
  let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))
  let J₀ := root C
  have hJ₀ : J₀.adjoint.comp J₀=ContinuousLinearMap.id ℝ X :=
    lift_isometry _ (basis_unit (0:Fin (Total C.p C.H+1)))
  have hA : 90≤C.A := by have := C.hA; omega
  have hF (u : ℝ) (hu : 0<u) (_ : u≤1) : ContDiff ℝ 1 (C.frame.force u) :=
    (scheduled (r:=1) hA C.k16 rfl C.cut C.hk one_pos le_rfl
      C.hU C.hsc C.hlip C.x₀ C.hmode).2.1 u hu
  have hSmall := root_small hA C.k16 rfl C.cut C.hk C.hU C.hsc C.hlip C.x₀ C.hmode
  have hm : HasMoment M := VisitImpulseNativePhaseMoment.actual Λ hΛ.2 β v
  obtain ⟨_,_,_,_,hI,_⟩ := VisitImpulseNativeStaticRootPack.actual C.frame C.p1 hSmall hF
    P J₀ hJ₀ M hm
  have hI' : Integrable (row C) M := hI
  let r : State d (n+1)→X×X := VisitImpulseNativeRootReadLaw.read 0
  let r₀ : X×ArraySpace (Total C.p C.H+1) d→X×X := VisitImpulseNativeRootReadLaw.read 0
  have hr : Measurable r := VisitImpulseNativeRootReadLaw.read_meas 0
  have hr₀ : Measurable r₀ := VisitImpulseNativeRootReadLaw.read_meas 0
  have hR : μ.map r=M.map r₀ :=
    VisitImpulseNativeScheduledRootLaw.actual C hh ξ history jstep time g₁ g₂ w hw
  have ht₀ (z : X×ArraySpace (Total C.p C.H+1) d) : test C (r₀ z)=row C z := by
    rw [identify]
    unfold r₀ VisitImpulseNativeRootReadLaw.read row rootDefect root
    rw [root_read]
  have hmT := VisitImpulseNativeRootScalar.measurable C
  calc
    _ = ∫ y,test C (r y) ∂μ :=
      integral_congr_ae (ae_of_all _ (VisitImpulseNativeRootScalar.padded C))
    _ = ∫ z,test C z ∂μ.map r :=
      (integral_map hr.aemeasurable hmT.aestronglyMeasurable).symm
    _ = ∫ z,test C z ∂M.map r₀ := by rw [hR]
    _ = ∫ z,test C (r₀ z) ∂M :=
      integral_map hr₀.aemeasurable hmT.aestronglyMeasurable
    _ = ∫ z,row C z ∂M := integral_congr_ae (ae_of_all _ ht₀)
    _ = _ := VisitImpulseNativePhaseSource.phase_integral Λ β v (row C) hI'

end
end ColdStartV13.VisitImpulseNativeRootFixedMean
#print axioms ColdStartV13.VisitImpulseNativeRootFixedMean.actual
