import ColdStartV13.VisitMeanForceZeroGainFittedStep
import ColdStartV13.V0704FittedKernel
import ColdStartV13.V0704PairReader
import ColdStartV13.VisitMeanForceOriginalPairCenter
import ColdStartV13.VisitMeanForceZeroGainRawMarginal

/-! Identify the entire canonical first-physical-leaf law with the fitted
kernel iteration. The irrelevant coordinate is projected away before the
induction, rather than replacing the comparison with another sampler. -/
namespace ColdStartV13.V0704MeasuredDecoderPath
open ClockScheduledHstarPrice VisitGrid VisitController ComparisonTableTree
open ClockScheduledPathRenderer ClockScheduledRetainedColumn ClockScheduledTableAddresses
open VisitCoefficientPhysicalPath VisitCoefficientSplitArray VisitCoefficientSourceBochner
open VisitCoefficientFreshPhysicalCenter VisitCoefficientReadJets VisitRankOneGaussian
open VisitCoefficientJointHessianPrice (gain)
open GaussianSobolev VisitArrayConditioning VisitGaussianSupply VisitRetainedArrayBayes
open V0704FittedDecoderPath (path fittedLaw)
open VisitMeanForceOriginalPairLayout (packPair packPair_standard packPair_measurable)
open MeasureTheory ProbabilityTheory
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "γ" => stdGaussian E

theorem first_in (p : ℕ) (hp : 1≤p) : firstRoot p∈rootIndices p := by
  simp only [rootIndices,List.mem_filter,List.mem_finRange,decide_eq_true_eq,true_and]
  exact firstRoot_interior hp

private theorem packed_apply {p H d : ℕ} {q L : ℝ} (hH : 0<H) (F : Frame p q L (Space d))
    (i : Root p) (l : List (Clock p)) (hl : l.length≤H-1) (x : Space d)
    (z : ArraySpace (actualCount p H) d×ArraySpace (actualCount p H) d) :
    center (H:=H) F x i.val l (packPair (p:=p) (H:=H) (d:=d) z)=F.physicalCenter x
      (ComparisonPhysicalDraws.readBlock (ComparisonPhysicalDraws.rootSlot p H) z.1)
      (fun a=>ComparisonPhysicalDraws.readBlock (ComparisonPhysicalDraws.pickSlot H a) z.2)
      (fun a=>ComparisonPhysicalDraws.readBlock (ComparisonPhysicalDraws.pickSlot H a) z.1) i.val l := by
  cases H with
  | zero => omega
  | succ H => exact VisitMeanForceOriginalPairCenter.actual F i l hl x z

theorem canonical_fitted (C : Data d) (X : E) (n : ℕ) (hn : n≤C.H-1) :
    (ScheduledComparisonLaw.baseLaw C.p C.H d).map
      (V0704CanonicalCenters.pairRead C X (firstRoot C.p) (path C.p n))=fittedLaw C X n := by
  let i : Root C.p := ⟨firstRoot C.p,first_in _ C.p1⟩
  let ζ : Reduction C.p C.H := fun _=>⟨0,by simp⟩
  let β := gain (10:ℝ)
  let e := full β (retained C.p C.H ζ 0)
  let L := (sourceRetainedJoint γ (axis β e) β).fst
  let W := fun l : List (Clock C.p)=>center (H:=C.H) C.frame X i.val l
  have hH : 0<C.H := by have := C.k16;unfold Data.H;omega
  have hβ : 0<β := (VisitCoefficientActiveBudget.physical_gain (by norm_num : (10:ℝ)≤10)).1
  have hm (l : List (Clock C.p)) (hl : l.length≤C.H-1) :
      (ScheduledComparisonLaw.baseLaw C.p C.H d).map (V0704CanonicalCenters.pairRead C X i.val l)=L.map (W l) := by
    let Y := ArraySpace (Total C.p C.H) d
    let R := reads C.p C.H d
    let F := fun z : Y=>(inputs C.frame R i.val l (X,z)).1
    obtain ⟨_,hh⟩ := Frame.physicalCenter_lipschitz (D:=Y) C.frame
      (X:=fun _=>X) (LipschitzWith.const X) R.Z.lipschitzWith
      (fun w=>⟨_,(R.W w).lipschitzWith⟩) (fun w=>⟨_,(R.G w).lipschitzWith⟩) i.val l
    have hF : LipschitzWith _ F := hh
    have hK : Measurable (keep : ArraySpace (Total C.p C.H+1) d→Y) := keep.continuous.measurable
    have hStd : (stdGaussian (ArraySpace (Total C.p C.H+1) d)).map keep=stdGaussian Y :=
      ins_adj ▸ projection_stdGaussian _ ins_unit
    have hRaw : L.map keep=stdGaussian Y := VisitMeanForceZeroGainRawMarginal.actual γ ζ hβ
    have hCenter : W l=F ∘ keep := rfl
    let B := ScheduledComparisonLaw.baseLaw C.p C.H d
    let J := packPair (p:=C.p) (H:=C.H) (d:=d)
    let G := stdGaussian (ArraySpace (Total C.p C.H+1) d)
    have eq : V0704CanonicalCenters.pairRead C X i.val l=W l ∘ J :=
      funext fun z=>(packed_apply hH C.frame i l hl X z).symm
    have hW : Measurable (W l) := (center_cont (H:=C.H) C.frame X i.val l).measurable
    have hJ : Measurable J := packPair_measurable
    have hG : B.map J=G := packPair_standard
    calc
      B.map (V0704CanonicalCenters.pairRead C X i.val l)=B.map (W l ∘ J) :=
        congrArg (fun f=>B.map f) eq
      _ = (B.map J).map (W l) := (Measure.map_map hW hJ).symm
      _ = G.map (W l) := congrArg (Measure.map (W l)) hG
      _ = L.map (W l) := by
        have hRaw' : L.map keep=G.map keep := hRaw.trans hStd.symm
        simpa only [hCenter,Measure.map_map hF.continuous.measurable hK] using
          congrArg (Measure.map F) hRaw'.symm
  rw [hm (path C.p n) (by simpa only [path,List.length_replicate] using hn)]
  induction n with
  | zero =>
    exact VisitMeanForceZeroGainFittedStep.root C γ i ζ (by norm_num : (10:ℝ)≤10) X
  | succ n ih =>
    let l := path C.p n
    have hl : l.length<C.H-1 := by simp only [l,path,List.length_replicate];omega
    let pre : Prefix C.p C.H := ⟨⟨l.length,hl⟩,l.get⟩
    have hpre : List.ofFn pre.2=l := List.ofFn_get _
    have h := VisitMeanForceZeroGainFittedStep.actual C γ i pre 0 ζ (by norm_num : (10:ℝ)≤10) X
    dsimp only at h
    rw [hpre] at h
    change L.map (W (0::l))=VisitMeanForceZeroGainFittedStep.kernel C i.val 0 l ∘ₘ fittedLaw C X n
    rw [←ih (by omega)]
    exact h

end
end ColdStartV13.V0704MeasuredDecoderPath
#print axioms ColdStartV13.V0704MeasuredDecoderPath.canonical_fitted
