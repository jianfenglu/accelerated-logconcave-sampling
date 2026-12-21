import ColdStartV13.VisitCoefficientInitialNativePrice
import ColdStartV13.VisitTerminalMaterialENN
import ColdStartV13.VisitTerminalPhysicalPath
import ColdStartV13.VisitCoefficientZeroMatrix
namespace ColdStartV13.VisitCoefficientInitialEndpoint
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses ColdStartV13.VisitCoefficientInitialMaterial
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientSourceAddresses
open ColdStartV13.VisitCoefficientInitialBareRows ColdStartV13.VisitInitialMarkedReadWeights
open ColdStartV13.VisitInitialFibreMarkedEnergy ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.VisitInitialSupportedOutput ColdStartV13.VisitInitialLagMarkedEnergy
open ColdStartV13.VisitInitialSupportedLag ColdStartV13.VisitCoefficientScheduledMaterial
open ColdStartV13.ForceMixing ColdStartV13.GibbsCurvature ColdStartV13.VisitCoefficients
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientJointFramePrice ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.OuterTableColumns ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientInitialBareMotion
open ColdStartV13.VisitCoefficientWeightedTable ColdStartV13.VisitCoefficientTableSelection
open ColdStartV13.VisitCoefficientActiveBudget ColdStartV13.VisitCoefficientSliceBudget
open ColdStartV13.VisitTerminalSourceTable
open scoped ENNReal ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

open ColdStartV13.VisitCoefficientFinitePricing ColdStartV13.VisitCoefficientBlockExtraction

open ColdStartV13.VisitCoefficientInitialNativePrice ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitCoefficientNativeTwoFields ColdStartV13.VisitCoefficientArrayCurvature
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientLieDivergence
open ColdStartV13.VisitCoefficientMaterialLaw ColdStartV13.VisitTerminalCharts
open InformationTheory ProbabilityTheory

variable {M : Type*} [Fintype M]

def energyAt {m : ℕ} (μ : Measure X) (β : ℝ) (e : Fin m→ℝ)
    (B : M→ArraySpace m d→ℝ) (N : M→ArraySpace m d→ArraySpace m d) :=
  ∫⁻ y,ENNReal.ofReal (∑ i,(residual μ β e (B i) (N i) y)^2) ∂(sourceRetainedJoint μ (axis β e) β).fst

theorem apply_initial (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (x : X) (hKL : klDiv (Λ.condKernel x) (stdGaussian X)≠⊤)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (B : M→ArraySpace (Total C.p C.H+1) d→ℝ) (N : M→ArraySpace (Total C.p C.H+1) d→ArraySpace (Total C.p C.H+1) d)
    (hB : ∀i,ContDiff ℝ 1 (B i)) (hN : ∀i,ContDiff ℝ 2 (N i)) (K : ℝ≥0∞) :
    let μ := Λ.condKernel x
    let β := gain p
    let e := fun r=>full β (retained C.p C.H ζ r)
    let h := fun r=>tangent β (retained C.p C.H ζ r) (bare C.p C.H ζ)
    let g := fun r=>billRows C t u μ x ζ (clip (1/16) r) p
    let law := fun r=>(sourceRetainedJoint μ (axis β (e r)) β).fst
    let U := fun r (i : M) y=>fderiv ℝ (B i) y (velocity μ β (e r) (h r) y)-
      rowAdjoint (arrayV μ β (e r)) (correctedRow μ β (e r) (h r) (N i)) y
    (∀r∈Ioc (0:ℝ) s,Priced (law r) (fun y=>∑i,(U r i y)^2) (K*g r)) →
    energyAt μ β (e s) B N≤2*energyAt μ β (e 0) B N+
       ENNReal.ofReal (4*s)*(∫⁻ r in Ioc (0:ℝ) s,K*g r) := by
  intro μ β e h g law U hpr
  obtain ⟨J,hJ,ho,hd,hc,hlen,_,_⟩ := VisitTerminalPhysicalPath.initial_path C.p1 ζ hs hp
  obtain ⟨hb,_,hb'⟩ := physical_gain hp
  have hg : Measurable g := by
    have hh := initial_meas C ht u Λ (fun _ : ℝ=>x) measurable_const ζ id (fun _=>p) measurable_id measurable_const
    simpa only [id_eq,max_eq_right hp] using hh
  have HH := VisitTerminalMaterialENN.priced μ hb hb' hKL hs.1 e h hJ ho hd hc hlen B hB N hN
    (fun r=>K*g r) (measurable_const.mul hg).aemeasurable
  have hu : ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) s),Priced (law r) (fun y=>∑i,(U r i y)^2) (K*g r) :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun r hr=>hpr r hr)
  simpa only [energyAt,sub_zero,β] using HH hu

def scoreN (C : Data d) (t : ℝ) (x : X) :=
  Nrow (initialT C.p C.H d x) (initialP C.p C.H d) (VisitCoefficientConcreteInitial.matrix C t)

theorem score (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (x : X) (hKL : klDiv (Λ.condKernel x) (stdGaussian X)≠⊤)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let μ := Λ.condKernel x
    let β := gain p
    let e := fun r=>full β (retained C.p C.H ζ r)
    let B := bareScore C t x
    let N := scoreN C t x
    energyAt μ β (e s) B N≤2*energyAt μ β (e 0) B N+
       ENNReal.ofReal (4*s)*(∫⁻ r in Ioc (0:ℝ) s,scoreCoeff C p*billRows C t u μ x ζ (clip (1/16) r) p) := by
  intro μ β e B N
  have hT : ContDiff ℝ 2 (initialT C.p C.H d x) := contDiff_const.add (initialP C.p C.H d).contDiff
  have hN (k) : ContDiff ℝ 2 (N k) := (rowMap (initialP C.p C.H d) k).contDiff.comp
    (((VisitCoefficientConcreteInitial.native C ht).1.of_le (by simp)).comp hT)
  apply apply_initial C ht u Λ x hKL ζ hs hp B N (fun k=>elem_reg C ht x _ _ 1) hN
  intro r hr
  have hI : r∈Icc (0:ℝ) (1/16) := ⟨hr.1.le,hr.2.trans hs.2⟩
  dsimp only
  rw [clip_eq hI]
  exact VisitCoefficientInitialNativePrice.score C ht u μ x ζ hI hp

theorem delta (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (x : X) (hKL : klDiv (Λ.condKernel x) (stdGaussian X)≠⊤)
    (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let μ := Λ.condKernel x
    let β := gain p
    let e := fun r=>full β (retained C.p C.H ζ r)
    let B := bareDelta C t x
    let K := 3*ENNReal.ofReal ((coeff C)^2*C.a)
    energyAt μ β (e s) B (fun _ _=>0)≤2*energyAt μ β (e 0) B (fun _ _=>0)+
       ENNReal.ofReal (4*s)*(∫⁻ r in Ioc (0:ℝ) s,K*billRows C t u μ x ζ (clip (1/16) r) p) := by
  intro μ β e B K
  apply apply_initial C ht u Λ x hKL ζ hs hp B (fun _ _=>0) (fun k=>elem_reg C ht x _ _ 1) (fun _=>contDiff_const)
  intro r hr
  have hI : r∈Icc (0:ℝ) (1/16) := ⟨hr.1.le,hr.2.trans hs.2⟩
  dsimp only
  rw [clip_eq hI]
  have hh := VisitCoefficientInitialNativePrice.delta C ht u μ x ζ hI hp
  have hz : correctedRow μ β (e r) (tangent β (retained C.p C.H ζ r) (bare C.p C.H ζ)) (fun _=>0) = (0 : ArraySpace (Total C.p C.H+1) d→ArraySpace (Total C.p C.H+1) d) := by
    funext y;simp [correctedRow]
  change Priced _ (fun y=>∑ i,(motion μ β (e r) (tangent β (retained C.p C.H ζ r) (bare C.p C.H ζ)) B i y-
    rowAdjoint _ (correctedRow μ β (e r) (tangent β (retained C.p C.H ζ r) (bare C.p C.H ζ)) (fun _=>0)) y)^2) _
  simp [hz,rowAdjoint,ClockWeightedDivergence.divergence] 
  exact hh
end
end ColdStartV13.VisitCoefficientInitialEndpoint
#print axioms ColdStartV13.VisitCoefficientInitialEndpoint.score
#print axioms ColdStartV13.VisitCoefficientInitialEndpoint.delta
