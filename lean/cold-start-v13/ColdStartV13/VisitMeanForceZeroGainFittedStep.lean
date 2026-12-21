import ColdStartV13.VisitMeanForceZeroGainFittedKernelCore
import ColdStartV13.VisitCoefficientZeroLaw
import ColdStartV13.VisitCoefficientInitialZeroFibre
import ColdStartV13.FixedHistoryKernel

namespace ColdStartV13.VisitMeanForceZeroGainFittedStep
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonTableTree.Frame ColdStartV13.ComparisonImpulseGrowth
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitCoefficientChartAddresses ColdStartV13.VisitCoefficientZeroLaw
open ColdStartV13.ImplicitRowMap ColdStartV13.FixedHistoryKernel
open ColdStartV13.VisitCoefficientInitialBareRows (zslot)
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "Ω" => E×E
local notation "γ" => stdGaussian E
local notation "Γ" => (Measure.prod (stdGaussian E) (stdGaussian E))

/-- Exact zero-gain Markov recursion on the physical comparison center.
The pre-existing native double refresh leaves its entering center
unchanged, and the actual next row uses the two refreshed original labels. -/
theorem actual (C : Data d) (μ : Measure E) [IsProbabilityMeasure μ] (i : Root C.p)
    (a : Prefix C.p C.H) (j : Clock C.p) (ζ : Reduction C.p C.H)
    {p : ℝ} (hp : 10≤p) (x : E) :
    let l := List.ofFn a.2
    let β := gain p
    let e := full β (retained C.p C.H ζ 0)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    law.map (center C.frame x i.val (j::l)) =
      (kernel C i.val j l) ∘ₘ (law.map (center C.frame x i.val l)) := by
  intro l β e law
  let Y := ArraySpace (Total C.p C.H+1) d
  let A : Y→E := center C.frame x i.val l
  let B : Y→E := center C.frame x i.val (j::l)
  let J := nodeSlot C i a
  let K := kernel C i.val j l
  have hA : Measurable A := (center_cont C.frame x i.val l).measurable
  have hB : Measurable B := (center_cont C.frame x i.val (j::l)).measurable
  let _ : IsProbabilityMeasure law := inferInstance
  let _ : IsProbabilityMeasure (law.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  have hs : (0:ℝ)∈Icc (0:ℝ) (1/16) := by norm_num
  have hz : localRetained ζ J 0 0=retained C.p C.H ζ 0 := by
    funext k
    simp [localRetained,retained]
  obtain ⟨_,hw,hg⟩ := (synchronized (d:=d) i a).choose_spec
  have hD (y:Y) (w g:E) : B (double J w g y)=localChild C i.val j l (A y,w,g) := by
    let z := double J w g y
    obtain ⟨h0,h1,h2⟩ := values C x i a w g y
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    change C.frame.localSolve r hr.1 hr.2 (A z)
      ((reads C.p C.H d).W (nodePath i.val l) (keep z))
      ((reads C.p C.H d).G (nodePath i.val l) (keep z)) (outIndex j) = _
    have hW := congrArg (fun f : C.Y→L[ℝ]E=>f (keep z)) hw
    have hG := congrArg (fun f : C.Y→L[ℝ]E=>f (keep z)) hg
    rw [hW,hG,keep_block,keep_block]
    change C.frame.localSolve r hr.1 hr.2 (A z) (readBlock (noise J).castSucc z)
      (readBlock (active J).castSucc z) (outIndex j) = _
    rw [show A z=A y from h0,show readBlock (noise J).castSucc z=w from h1,
      show readBlock (active J).castSucc z=g from h2]
    rfl
  change law.map B=K ∘ₘ (law.map A)
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hB,←Measure.snd_compProd,Measure.snd,lintegral_map hf measurable_snd]
  change _ = ∫⁻ z, (f ∘ Prod.snd) z ∂((law.map A) ⊗ₘ K)
  rw [Measure.lintegral_compProd (hf.comp measurable_snd)]
  have hZ := local_zero C μ i a ζ hs hp (f ∘ B) (hf.comp hB)
  change (∫⁻ y,f (B y) ∂((sourceRetainedJoint μ
    (axis β (full β (localRetained ζ J 0 0))) β).fst)) =
    ∫⁻ y,∫⁻ w,∫⁻ g,f (B (double J w g y)) ∂(γ) ∂(γ)
      ∂((sourceRetainedJoint μ (axis β (full β (localRetained ζ J 0 0))) β).fst) at hZ
  rw [hz] at hZ
  change (∫⁻ y,f (B y) ∂law)=∫⁻ y,∫⁻ w,∫⁻ g,f (B (double J w g y)) ∂(γ) ∂(γ) ∂law at hZ
  have hfK : Measurable (fun u:E=>∫⁻ z,f z ∂(K u)) :=
    (hf.comp measurable_snd).lintegral_kernel_prod_right' (κ:=K)
  rw [hZ]
  change _=(∫⁻ u:E,∫⁻ z:E,f z ∂K u ∂law.map A)
  rw [lintegral_map hfK hA]
  apply lintegral_congr
  intro y
  have hfix : Measurable (fun z : Ω=>localChild C i.val j l (A y,z)) :=
    (localChild_measurable C i.val j l).comp (measurable_const.prodMk measurable_id)
  let U := fun z : Ω=>f (localChild C i.val j l (A y,z))
  have hU : Measurable U := hf.comp hfix
  rw [show K (A y)=(Γ).map (fun z=>localChild C i.val j l (A y,z)) from rfl,lintegral_map hf hfix]
  change _ = ∫⁻ z, U z ∂Γ
  calc
    _ = ∫⁻ w,∫⁻ g,U (w,g) ∂(γ) ∂(γ) := by simp only [hD,U]
    _ = _ := (lintegral_prod U hU.aemeasurable).symm
/-- Exact actual root center marginal under the same native law that
selects every following fitted local clock. -/
theorem root (C : Data d) (μ : Measure E) [IsProbabilityMeasure μ]
    (i : Root C.p) (ζ : Reduction C.p C.H) {p : ℝ} (hp : 10≤p) (x : E) :
    let β := gain p
    let e := full β (retained C.p C.H ζ 0)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    law.map (center C.frame x i.val [])=(γ).map (fun z=>C.frame.rootSolve x z i.val) := by
  intro β e law
  let P := fun z:E=>C.frame.rootSolve x z i.val
  have hP : Measurable P := by
    obtain ⟨_,h⟩ := Frame.physicalCenter_lipschitz (D:=E) C.frame
      (X:=fun _=>x) (Z:=id) (W:=fun _ _=>0) (G:=fun _ _=>0)
      (LipschitzWith.const x) LipschitzWith.id
      (fun _=>⟨0,LipschitzWith.const (0:E)⟩)
      (fun _=>⟨0,LipschitzWith.const (0:E)⟩) i.val []
    exact h.continuous.measurable
  have hRoot : center C.frame x i.val []=P ∘ zslot C := rfl
  change law.map (center C.frame x i.val [])=(γ).map P
  apply Measure.ext_of_lintegral
  intro f hf
  rw [hRoot,lintegral_map hf (hP.comp (zslot C).measurable),lintegral_map hf hP]
  exact VisitCoefficientInitialZeroFibre.marginal C μ ζ hp (f ∘ P) (hf.comp hP)
end
end ColdStartV13.VisitMeanForceZeroGainFittedStep
#print axioms ColdStartV13.VisitMeanForceZeroGainFittedStep.root
#print axioms ColdStartV13.VisitMeanForceZeroGainFittedStep.actual
