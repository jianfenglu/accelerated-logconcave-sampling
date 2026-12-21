import ColdStartV13.VisitTerminalProjectedLaw
import ColdStartV13.VisitTerminalJointFactor
import ColdStartV13.VisitTerminalPhysicalFrame
namespace ColdStartV13.VisitTerminalScheduledRMS
open Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalRankLift ColdStartV13.VisitTerminalNoisyRow
open ColdStartV13.VisitTerminalJointFactor ColdStartV13.VisitTerminalPhysicalFrame
open ColdStartV13.VisitTerminalProjectedLaw
noncomputable section
variable {A S E V : Type*} [MeasurableSpace A] [MeasurableSpace S]
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [MeasurableSpace V] [BorelSpace V]
 [SecondCountableTopology V]
local notation "γ" => stdGaussian E
/-- Actual §6.4: for any square-integrable raw physical mark, compare its projection given
(Y,N,O_h) to its projection given (Y,B_(p+2)), i.e. not to its raw full-array energy.
There is no independence assumption on (Y,B,mark), and no conditional projection premise. -/
theorem actual (μ : Measure A) [IsProbabilityMeasure μ] (Y : A→S) (hY : Measurable Y)
    {k H : ℕ} (hk : 1≤k) (g j : ℝ) (B : A→(Coeff k H→L[ℝ] E)) (hB : Measurable B)
    (f : A→V) (hf : Measurable f) (hf₂ : MemLp f 2 μ) {p h : ℝ} (hh : 0≤h) (hh₁ : h≤1/10)
    (hp : 10≤p) (hW : h*(p+2)≤3/2) :
    let l := ell k H g j
    let e := col k H g j
    let n := impulse k H g j
    let χ := chi k H g j
    let raw := fun z : A×E=>f z.1
    cost (μ.prod γ) (fun z : A×E=>((Y z.1,B z.1 n),obs (B z.1) l e h p χ z.2)) raw ≤
      cost (μ.prod γ) (fun z : A×E=>(Y z.1,lift (B z.1) l (p+2) χ z.2)) raw := by
  intro l e n χ raw
  obtain ⟨he,hl,hle,hn,_,_,hχ,hχ₁⟩ := coords hk g j
  let T := fun z:A×E=>(Y z.1,lift (B z.1) l (p+2) χ z.2)
  let low := fun z:A×E=>((Y z.1,B z.1 n),obs (B z.1) l e h p χ z.2)
  let R := fun z:(S×(Coeff k H→L[ℝ]E))×E=>
    ((z.1.1,z.1.2 n),z.1.2 (row l e h p χ)+fill l e h p χ • z.2)
  have hT : Measurable T := by
    apply (hY.comp measurable_fst).prodMk
    unfold lift
    have hC : Continuous (fun b : Coeff k H→L[ℝ]E=>b.comp (Lmap l (p+2) χ)) := by fun_prop
    have hL : Continuous (fun G:E=>(innerSL ℝ l).smulRight G) :=
      (ContinuousLinearMap.smulRightL ℝ (Coeff k H) E (innerSL ℝ l)).continuous
    exact (hC.measurable.comp (hB.comp measurable_fst)).add ((hL.measurable.comp measurable_snd).const_smul ((√(1+(p+2)))⁻¹))
  have hR : Measurable R := by dsimp [R]; fun_prop
  have hlow : Measurable low := by dsimp [low,obs]; fun_prop
  have hraw : MemLp raw 2 (μ.prod γ) := hf₂.comp_measurePreserving (f:=Prod.fst) measurePreserving_fst
  let Q := fun z:(A×E)×E=>R (T z.1,z.2)
  let F := fun z:(A×E)×E=>raw z.1
  have hQ : Measurable Q := hR.comp ((hT.comp measurable_fst).prodMk measurable_snd)
  have hF : MemLp F 2 ((μ.prod γ).prod γ) := hraw.comp_measurePreserving (f:=Prod.fst) measurePreserving_fst
  have hj := VisitTerminalJointFactor.actual μ (fun a=>(Y a,f a)) B (hY.prodMk hf)
    (fun v=>by fun_prop) l e n hn hl he hle hχ hχ₁ hh hh₁ hp hW
  let shuffle := fun z:((S×V)×E)×E=>(((z.1.1.1,z.1.2),z.2),z.1.1.2)
  have hs : Measurable shuffle := by dsimp [shuffle]; fun_prop
  let J := fun z : A×(E×E)=>(Q ((z.1,z.2.1),z.2.2),F ((z.1,z.2.1),z.2.2))
  have hJ : Measurable J :=
    (hQ.prodMk ((hf.comp measurable_fst).comp measurable_fst)).comp MeasurableEquiv.prodAssoc.symm.measurable
  have ha := measurePreserving_prodAssoc μ γ γ
  have hp1 : ((μ.prod γ).prod γ).map (fun z=>(Q z,F z))=(μ.prod ((stdGaussian E).prod γ)).map J := by
    rw [←ha.map_eq,Measure.map_map hJ ha.measurable]
    rfl
  have h1 (x : ((S×V)×E)×E) : shuffle x=(((x.1.1.1,x.1.2),x.2),x.1.1.2) := rfl
  have Hjoint : ((μ.prod γ).prod γ).map (fun z=>(Q z,F z))=(μ.prod γ).map (fun z=>(low z,raw z)) := by
    rw [hp1]
    have H0 := congrArg (Measure.map shuffle) hj
    rw [Measure.map_map hs (by dsimp only; simp only [lift_apply]; fun_prop (disch := assumption)),
      Measure.map_map hs (by dsimp [obs]; fun_prop (disch := assumption))] at H0
    exact H0
  have eq := same _ _ Q low F raw hQ hlow (hF.integrable (by norm_num)) (hraw.integrable (by norm_num)) Hjoint
  rw [←show cost (μ.prod γ) low raw=cost (μ.prod γ) (fun z : A×E=>((Y z.1,B z.1 n),obs (B z.1) l e h p χ z.2)) raw from rfl,←eq]
  exact VisitTerminalConditionalRMS.rms (μ.prod γ) γ T R hT hR raw hraw
end
end ColdStartV13.VisitTerminalScheduledRMS
#print axioms ColdStartV13.VisitTerminalScheduledRMS.actual
