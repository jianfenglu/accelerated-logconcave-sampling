import ColdStartV13.VisitStackAuxiliaryRefreshRow
import ColdStartV13.VisitCoefficientResidualMotion

namespace ColdStartV13.VisitStackAuxiliaryRefreshEnergy
open Set Finset MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitProjectionWeights ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientQuietDirections
open ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientNativeChartData
open ColdStartV13.VisitStackAuxiliaryPreadjoint
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientLocalZeroFibre
open ColdStartV13.VisitCoefficientNativeTwoFields
open ColdStartV13.VisitCoefficientZeroLaw ColdStartV13.VisitCoefficientZeroAdjoint
open ColdStartV13.VisitCoefficientFreshRefresh ColdStartV13.VisitCoefficientLocalPiolaLift
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitScheduledPhysicalScore ColdStartV13.VisitStackAuxiliaryWeightedN
open ColdStartV13.VisitStackAuxiliaryNativeBare (gaussian_row)
open ColdStartV13.VisitStackAuxiliaryBareGeometry ColdStartV13.VisitStackAuxiliaryBareGridPoint
open ColdStartV13.VisitStackAuxiliaryGridOmega ColdStartV13.VisitStackAuxiliaryPaidCoordinates
open ColdStartV13.VisitStackPaidRiesz
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitCoefficientBlockExtraction
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "W" => V (Option Bool×Fin d)

open ColdStartV13.VisitStackAuxiliaryRefreshRow (zeroTime zeroSource)

/-- Fresh Gaussian anchor transport on the original retained law.
The premise is the fixed-centre bound for exactly this fitted chart score,
and is separately discharged by the actual same-bank postfit theorem. -/
theorem zero_le (C : Data d)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (x : X)
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    (s p : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (k : Option (Cube C.p)) (u : Icc (0:ℝ) 1) (K : ℝ≥0∞) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    ∀ (θ : X→B≃ᵐB)
      (_ : ∀ α b,θ α b=b+correction C.frame hr.1 hr.2 (pairTimes (zeroTime u) k) α b),
    (∀ α : X,
      (∫⁻ z : B, ENNReal.ofReal
        (∑ b : Option Bool,‖pairPaid r
          (zeroSource (gibbs (scaledPotential C.U C.a)) r
            (pairG₁ C.q k) (pairG₂ C.q C.L k) θ (α,z)) b‖^2)
        ∂((stdGaussian X).prod (stdGaussian X)))≤K) →
    energy C i a Λ ζ k (zeroTime u) θ 0 s x p≤K := by
  intro l r hr θ hθ hFresh
  let j := nodeSlot C i a
  let μ := Λ.condKernel x
  let β := gain p
  let e := full β (localRetained ζ j s 0)
  let law := (sourceRetainedJoint μ (axis β e) β).fst
  let g₁ := pairG₁ C.q k
  let g₂ := pairG₂ C.q C.L k
  let V₀ := pairTimes (zeroTime u) k
  let B₀ := Bsrc C x r g₁ g₂ i.val l j θ
  let P := localP (d:=d) j
  let T := chart C.frame r x i.val l j
  let F := physicalN none r (fittedRows C.frame hr.1 hr.2 0 (pairWeights C.p r C.q C.L V₀))
  let N := Nrow T P F
  let G := fun y=>ENNReal.ofReal (∑ k₀,(residual μ β e (B₀ k₀) (N k₀) y)^2)
  have h90 : 90≤C.A := by have := C.hA; omega
  obtain ⟨f,hf,hd,hiD⟩ := (physical_score h90 C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc
    C.hlip C.x₀ C.hmode (0:Space d) V₀ (0:V (Option Bool×Fin d))).1
  have hF : ContDiff ℝ 2 F :=
    (VisitCoefficientScoreSmooth.physical none r _ f hf hd hiD).of_le (by simp)
  have hT := (VisitCoefficientNativeChartData.native C x r i.val l j (slot_at C i a) ζ β s 0).1
  have hN (k₀) : ContDiff ℝ 2 (N k₀) :=
    (rowMap P k₀).contDiff.comp (hF.comp (hT.of_le (by simp)))
  have hB := VisitStackAuxiliaryBareGeometry.source C x hr.1 hr.2 (pair_disk C k) i.val l j V₀ θ hθ
  have hg : Measurable G := (Finset.measurable_sum _ (fun k₀ _=>
     ((VisitCoefficientResidualMotion.smooth μ (VisitCoefficientActiveBudget.physical_gain hp).2.2 e (B₀ k₀) (hB k₀) (N k₀) (hN k₀)).continuous.pow 2).measurable)).ennreal_ofReal
  change (∫⁻ y,G y ∂law)≤_
  rw [VisitCoefficientZeroLaw.local_zero C μ i a ζ hs hp G hg]
  apply le_trans _ (show (∫⁻ _ : ArraySpace (Total C.p C.H+1) d,K ∂law)≤K by simp)
  apply lintegral_mono
  intro y
  let α := center C.frame x i.val l y
  let Γ := (stdGaussian (Space d)).prod (stdGaussian (Space d))
  have hD : Measurable (fun z : Space d×Space d=>double j z.1 z.2 y) := by
    unfold double
    exact (refresh_meas (active j).castSucc).comp
      (((refresh_meas (noise j).castSucc).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  let f := fun z : X×X=>G (double j z.1 z.2 y)
  have hf' : Measurable f := hg.comp hD
  have hProd : (∫⁻ z,f z ∂Γ)=(∫⁻ w,∫⁻ g,G (double j w g y) ∂stdGaussian X ∂stdGaussian X) :=
    lintegral_prod f hf'.aemeasurable
  change (∫⁻ w,∫⁻ g,G (double j w g y) ∂stdGaussian X ∂stdGaussian X)≤K
  rw [←hProd]
  change (∫⁻ z,G (double j z.1 z.2 y) ∂Γ)≤K
  have he (z : Space d×Space d) :
      G (double j z.1 z.2 y)=ENNReal.ofReal
        (∑ b : Option Bool,‖pairPaid r (zeroSource (gibbs (scaledPotential C.U C.a)) r g₁ g₂ θ (α,z)) b‖^2) := by
    let M := pairPaid r (zeroSource (gibbs (scaledPotential C.U C.a)) r g₁ g₂ θ (α,z))
    have hRow (i₀ : Option Bool×Fin d) :
        residual μ β e (B₀ i₀) (N i₀) (double j z.1 z.2 y)=M i₀.1 i₀.2 :=
      VisitStackAuxiliaryRefreshRow.row C μ x i a ζ hp k u θ hθ z.1 z.2 y i₀
    change ENNReal.ofReal (∑ i₀,(residual μ β e (B₀ i₀) (N i₀) (double j z.1 z.2 y))^2)=
      ENNReal.ofReal (∑ b : Option Bool,‖M b‖^2)
    simp_rw [hRow]
    rw [Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun b _=>?_
    change (∑ j : Fin d,(M b j)^2)=‖M b‖^2
    exact (EuclideanSpace.real_norm_sq_eq (M b)).symm
  simp_rw [he]
  exact hFresh α
end
end ColdStartV13.VisitStackAuxiliaryRefreshEnergy
#print axioms ColdStartV13.VisitStackAuxiliaryRefreshEnergy.zero_le
