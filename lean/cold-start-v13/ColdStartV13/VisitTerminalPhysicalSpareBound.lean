import ColdStartV13.VisitTerminalScheduledRMS
import ColdStartV13.VisitTerminalSpareNativeRMS
import ColdStartV13.VisitTerminalFreeAxes
namespace ColdStartV13.VisitTerminalPhysicalSpareBound
open Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalNoisyRow ColdStartV13.VisitTerminalRankLift
open ColdStartV13.VisitTerminalPhysicalFrame ColdStartV13.VisitTerminalFreeAxes
open ColdStartV13.VisitTerminalSpareNativeLaw ColdStartV13.VisitTerminalProjectedLaw
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSparePhysical
noncomputable section
variable {A S E V : Type*} [MeasurableSpace A] [MeasurableSpace S]
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [MeasurableSpace V] [BorelSpace V]
 [SecondCountableTopology V]
local notation "γ" => stdGaussian E
/-- Full row comparison into the original implemented spare OU gain, with the unchanged A'
and Y retained. No upper-law, independence of input marks and spare, or projection premise. -/
theorem actual (μ : Measure A) [IsProbabilityMeasure μ] (Y : A→S) (hY : Measurable Y)
    {k H : ℕ} (hk : 1≤k) (g j : ℝ) (D : A→(Coeff k H→L[ℝ] E)) (hD : Measurable D)
    (hDS : ∀a, D a (fS k H)=0) (hDA : ∀a, D a (f0 k H)=0) (X : A→E) (hX : Measurable X)
    (f : A→V) (hf : Measurable f) (hf₂ : MemLp f 2 μ) {p h : ℝ} (hh : 0≤h) (hh₁ : h≤1/10)
    (hp : 10≤p) (hW : h*(p+2)≤3/2) :
    let l := ell k H g j
    let e := col k H g j
    let n := impulse k H g j
    let χ := chi k H g j
    let B := fun z:A×E=>inflate (D z.1) (fS k H) (f0 k H) (X z.1) z.2
    let σ := spareGain (actualDirection k H g j) (spareID k H) (gain (p+2))
    cost ((μ.prod γ).prod γ) (fun z:(A×E)×E=>((Y z.1.1,B z.1 n),obs (B z.1) l e h p χ z.2))
      (fun z=>f z.1.1) ≤
      cost (μ.prod γ) (fun z:A×E=>((Y z.1,D z.1),σ • X z.1+√(1-σ^2) • z.2)) (fun z=>f z.1) := by
  intro l e n χ B σ
  let b := (spareSize k H g j)⁻¹
  have hχ := (coords (H:=H) hk g j).2.2.2.2.2.2.2
  have hb : b^2<p+2 := by
    change ((spareSize k H g j)^2)⁻¹≤128/127 at hχ
    rw [←inv_pow] at hχ
    change (spareSize k H g j)⁻¹^2<p+2; linarith
  have hsm (a : Coeff k H) : Continuous (fun G:E=>(innerSL ℝ a).smulRight G) :=
    (ContinuousLinearMap.smulRightL ℝ (Coeff k H) E (innerSL ℝ a)).continuous
  have hB : Measurable B := by
    exact ((hD.comp measurable_fst).add ((hsm _).measurable.comp (hX.comp measurable_fst))).add
      ((hsm _).measurable.comp measurable_snd)
  have hhi := VisitTerminalScheduledRMS.actual (μ.prod γ) (fun z=>Y z.1) (hY.comp measurable_fst)
    hk g j B hB (fun z=>f z.1) (hf.comp measurable_fst)
    (hf₂.comp_measurePreserving (f:=Prod.fst) measurePreserving_fst) hh hh₁ hp hW
  apply hhi.trans
  let read := fun z:(S×(Coeff k H→L[ℝ]E))×(E×E)=>(z.1.1,inflate z.1.2 (fS k H) (f0 k H) z.2.1 z.2.2)
  have hread : Measurable read := by
    apply (measurable_fst.comp measurable_fst).prodMk
    exact ((measurable_snd.comp measurable_fst).add
      ((hsm _).measurable.comp (measurable_fst.comp measurable_snd))).add
      ((hsm _).measurable.comp (measurable_snd.comp measurable_snd))
  have hc := VisitTerminalSpareNativeRMS.actual μ (fun a=>(Y a,D a)) X f (hY.prodMk hD) hX hf hf₂ read hread hb
  dsimp only at hc ⊢
  have hA0 := attenuation (H:=H) hk g j (p:=p+2) (by linarith)
  change VisitTerminalSpareRotation.r (p+2) b=σ ∧ b*VisitTerminalSpareRotation.t (p+2)=√(1-σ^2) at hA0
  simp only [read,spareRead,hA0.1,hA0.2] at hc
  simpa only [B,physical_coefficients g j _ (hDS _) (hDA _)] using hc
end
end ColdStartV13.VisitTerminalPhysicalSpareBound
#print axioms ColdStartV13.VisitTerminalPhysicalSpareBound.actual
