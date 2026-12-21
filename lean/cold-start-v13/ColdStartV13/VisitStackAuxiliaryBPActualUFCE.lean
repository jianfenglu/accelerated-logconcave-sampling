import ColdStartV13.VisitStackAuxiliaryBPUFCE
import ColdStartV13.VisitStackAuxiliaryBPActualUpperMoments

namespace ColdStartV13.VisitStackAuxiliaryBPActualUFCE
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitTerminalActualUpperLaw (Block pack unpack equiv)
open ColdStartV13.VisitTerminalCalibratedDirect (hi measurable_hi)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (position momentum)
open ColdStartV13.VisitTerminalPaddedFrame (act ldir rho)
open ColdStartV13.VisitSparePhysical (spareGain precisionGain)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitStackAuxiliaryBPObservedMarks (U F0 U_continuous F0_continuous)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ContDiff Gradient RealInnerProductSpace BigOperators NNReal
noncomputable section
set_option maxHeartbeats 850000
variable {d n : ℕ}
local notation "X" => Space d
local notation "T" => State d (n+1)
local notation "Y" => X×(Fin n→X)
local notation "B" => Block d n
local notation "γ" => stdGaussian X

/-- Literal U/F₀ CEs, with all analytic integrability supplied by the
old fourth bound, the exact whole hi observation and the true upper
derivative fields' measured L². No alternative output law is used. -/
theorem actual (μ ν : Measure T) [IsProbabilityMeasure μ] (hm : HasMoment μ)
    (f g : T→ℝ) (hf : ContDiff ℝ 2 f) (hfP : ∀x,0<f x) (h4 : fourth μ f≠⊤)
    (hg : ContDiff ℝ 2 g) (hgP : ∀x,0<g x)
    (hμ : μ=densityLaw (vol d (n+1)) f) (hν : ν=densityLaw (vol d (n+1)) g)
    (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128) {p : ℝ} (hp : 10≤p)
    (J : X→ℝ) (hJ : ContDiff ℝ 2 J) {a : ℝ≥0} (hLip : LipschitzWith a (gradient J)) :
    let R := rho η*spareGain (spareCompletion η) (Fin.last n) (precisionGain p)
    let O := hi (fun x : T=>x.1) (fun x i=>peek i.castSucc x) (peek (Fin.last n)) η p
    let ZU := position f J
    let ZE := momentum f (act η-ldir η)
    let WU := U (g ∘ unpack) J
    let WE := F0 (g ∘ unpack) η R
    (μ.prod γ).map O=ν.map pack →
    MemLp (WU ∘ O) 2 (μ.prod γ) → MemLp (WE ∘ O) 2 (μ.prod γ) →
    (μ.prod γ)[ZU ∘ Prod.fst|MeasurableSpace.comap O inferInstance]=ᵐ[μ.prod γ] (WU ∘ O) ∧
    (μ.prod γ)[ZE ∘ Prod.fst|MeasurableSpace.comap O inferInstance]=ᵐ[μ.prod γ] (WE ∘ O) := by
  intro R O ZU ZE WU WE hLaw iWU iWE
  let m := ν.map pack
  have mO : Measurable O :=
    (measurable_hi (fun x : T=>x.1) measurable_fst (fun x i=>peek i.castSucc x)
      (Measurable.of_eval fun i=>(peek i.castSucc).continuous.measurable)
      (peek (Fin.last n)) (peek (Fin.last n)).continuous.measurable η).comp
      (measurable_const.prodMk measurable_id)
  have hId : MemLp (id : B→B) 4 m := by
    change MemLp (id : B→B) 4 (ν.map pack)
    rw [←hLaw]
    exact (memLp_map_measure_iff continuous_id.aestronglyMeasurable mO.aemeasurable).2
      (VisitStackAuxiliaryBPActualUpperMoments.actual μ hm η p)
  have hmP : IsProbabilityMeasure m := by
    change IsProbabilityMeasure (ν.map pack)
    rw [←hLaw]
    exact (Measure.isProbabilityMeasure_map_iff mO.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure m := hmP
  have hG : ContDiff ℝ 2 (g ∘ unpack) := hg.comp (equiv d n).symm.contDiff
  have cWU : Continuous WU := U_continuous _ hG (fun z=>hgP _) J hJ
  have cWE : Continuous WE := F0_continuous _ hG (fun z=>hgP _) η R
  have transfer (F : B→X) (cF : Continuous F) (iF : MemLp (F ∘ O) 2 (μ.prod γ)) :
      Integrable F m := by
    change Integrable F (ν.map pack)
    rw [←hLaw]
    exact (integrable_map_measure cF.stronglyMeasurable.aestronglyMeasurable mO.aemeasurable).2
      (iF.integrable (by norm_num))
  have hMarks := VisitTerminalOriginalPhaseVectors.actual μ hm f hf hfP h4 J hLip
  obtain ⟨cE,iE⟩ := hMarks.1 (act η-ldir η)
  have iJ (q : X) : Integrable (fun z : B=>fderiv ℝ J z.1.1 q) m := by
    let P : B→L[ℝ]X := (ContinuousLinearMap.fst ℝ X (Fin n→X)).comp (ContinuousLinearMap.fst ℝ Y X)
    have hP : MemLp (⇑P) 4 m := hId.continuousLinearMap_comp P
    have hLip' : LipschitzWith a (fun x=>gradient J x-gradient J 0) := by
      intro x y
      simpa only [edist_sub_right] using hLip x y
    have hD : MemLp (fun z : B=>gradient J (P z)-gradient J 0) 4 m :=
      hLip'.comp_memLp (by simp) hP
    have hGrad : MemLp (fun z : B=>gradient J (P z)) 4 m :=
      (hD.add (memLp_const (gradient J 0))).ae_eq (ae_of_all _ (fun _=>by simp))
    apply (((innerSL ℝ q).integrable_comp (hGrad.integrable (by norm_num)))).congr
    refine ae_of_all _ (fun z=>?_ )
    change inner ℝ q (gradient J z.1.1)=_
    rw [real_inner_comm]
    exact toDual_symm_apply
  have iRef (q : X) : Integrable (fun z : B=>(∑j,η j*inner ℝ (z.1.2 j) q)+
      inner ℝ z.2 (((-(∑j,η j^2))/R) • q)) m := by
    let P := ((ContinuousLinearMap.snd ℝ X (Fin n→X)).comp (ContinuousLinearMap.fst ℝ Y X))
    let ρ := (-(∑j,η j^2))/R
    let F : B→L[ℝ]ℝ := (∑j,η j • ((innerSL ℝ q).comp ((ContinuousLinearMap.proj j).comp P)))+
      (innerSL ℝ (ρ • q)).comp (ContinuousLinearMap.snd ℝ Y X)
    have hF := (hId.continuousLinearMap_comp F).integrable (by norm_num)
    apply hF.congr
    refine ae_of_all _ (fun z=>?_ )
    unfold F
    simp only [_root_.add_apply,sum_apply,ContinuousLinearMap.comp_apply,smul_apply,
      ContinuousLinearMap.proj_apply,P,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
      innerSL_apply_apply,smul_eq_mul]
    exact congrArg₂ (·+·)
      (Finset.sum_congr rfl (fun j _=>congrArg (fun x : ℝ=>η j*x)
        (real_inner_comm (z.1.2 j) q))) (real_inner_comm z.2 (ρ • q))
  exact VisitStackAuxiliaryBPUFCE.actual μ ν f g hf hfP hg hgP hμ hν η hη hp J hJ
    hLaw hMarks.2.2.2.1 cE (hMarks.2.2.2.2.integrable (by norm_num)) (iE.integrable (by norm_num))
    (transfer WU cWU iWU) (transfer WE cWE iWE) iJ iRef

end
end ColdStartV13.VisitStackAuxiliaryBPActualUFCE
#print axioms ColdStartV13.VisitStackAuxiliaryBPActualUFCE.actual
