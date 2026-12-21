import ColdStartV13.VisitTerminalPaddedSpareBound
namespace ColdStartV13.VisitTerminalNativeRows
open Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalFreeAxes
open ColdStartV13.VisitTerminalNoisyRow ColdStartV13.VisitTerminalRankLift
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical ColdStartV13.VisitTerminalProjectedLaw
noncomputable section
variable {A S E V : Type*} [MeasurableSpace A] [MeasurableSpace S]
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [MeasurableSpace V] [BorelSpace V]
 [SecondCountableTopology V]
local notation "γ" => stdGaussian E
def rows {m : ℕ} (T : Fin m→E) : C m→L[ℝ]E := ∑i,(innerSL ℝ (init i)).smulRight (T i)
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem evaluate {m : ℕ} (T : Fin m→E) (v : C m) : rows T v = ∑i,v (some i.castSucc) • T i := by
  simp only [rows,sum_apply,ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply,init,axread]
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem restore {m : ℕ} (T : Fin m→E) (i : Fin m) : rows T (init i)=T i := by
  rw [evaluate]
  simp [init,ax,PiLp.single_apply,ite_smul]
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem free {m : ℕ} (T : Fin m→E) : rows T (sp m)=0 ∧ rows T (gs m)=0 := by
  have h (i : Fin m) : i.castSucc≠Fin.last m := ne_of_lt i.castSucc_lt_last
  simp [evaluate,sp,gs,ax,h]
theorem measurable_rows {m : ℕ} : Measurable (rows (E:=E) (m:=m)) := by
  exact Finset.measurable_sum Finset.univ (fun i _=> (ContinuousLinearMap.smulRightL ℝ (C m) E (innerSL ℝ (init i))).continuous.measurable.comp (measurable_pi_apply i))
omit [MeasurableSpace A] in
theorem sigma {m : ℕ} (Y : A→S) (T : A→Fin m→E) (R : A→E) :
    (inferInstance : MeasurableSpace ((S×(C m→L[ℝ]E))×E)).comap (fun a=>((Y a,rows (T a)),R a)) =
    (inferInstance : MeasurableSpace ((S×(Fin m→E))×E)).comap (fun a=>((Y a,T a),R a)) := by
  let pack := fun z:(S×(Fin m→E))×E=>((z.1.1,rows z.1.2),z.2)
  let unpack := fun z:(S×(C m→L[ℝ]E))×E=>((z.1.1,fun i=>z.1.2 (init i)),z.2)
  have hP : Measurable pack := ((measurable_fst.comp measurable_fst).prodMk (measurable_rows.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd
  have hU : Measurable unpack := by
    apply Measurable.prodMk _ measurable_snd
    apply Measurable.prodMk (measurable_fst.comp measurable_fst)
    apply Measurable.of_eval; intro i
    exact (ContinuousLinearMap.apply ℝ E (init i)).continuous.measurable.comp (measurable_snd.comp measurable_fst)
  apply le_antisymm
  · change MeasurableSpace.comap (pack ∘ fun a=>((Y a,T a),R a)) _ ≤ _
    rw [←MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hP.comap_le
  · have hx : (fun a=>((Y a,T a),R a))=unpack ∘ (fun a=>((Y a,rows (T a)),R a)) := by
      funext a; simp only [unpack,Function.comp_apply,restore]
    rw [hx,←MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hU.comap_le
/-- The exact unprojected source is just the actual tuple of A' rows, spare, and independent
G0. In particular no hidden raw-array encoding, measurable-inverse, or free-axis-zero
conditions on A' are needed, and the original upper observation is the literal row tuple. -/
theorem actual (μ : Measure A) [IsProbabilityMeasure μ] (Y : A→S) (hY : Measurable Y)
    {m : ℕ} (η : Fin m→ℝ) (i : Fin m) (hm : ∑j,(η j)^2≤1/128) (T : A→Fin m→E) (hT : Measurable T)
    (X : A→E) (hX : Measurable X) (f : A→V) (hf : Measurable f) (hf₂ : MemLp f 2 μ)
    {p h : ℝ} (hh : 0≤h) (hh₁ : h≤1/10) (hp : 10≤p) (hW : h*(p+2)≤3/2) :
    let B := fun z:A×E=>inflate (rows (T z.1)) (sp m) (gs m) (X z.1) z.2
    let σ := spareGain (spareCompletion η) (Fin.last m) (gain (p+2))
    cost ((μ.prod γ).prod γ) (fun z:(A×E)×E=>((Y z.1.1,B z.1 (ncol η i)),
      obs (B z.1) (ldir η) (act η) h p ((rho η)⁻¹^2) z.2)) (fun z=>f z.1.1) ≤
    cost (μ.prod γ) (fun z:A×E=>((Y z.1,T z.1),σ • X z.1+√(1-σ^2) • z.2)) (fun z=>f z.1) := by
  intro B σ
  have H := VisitTerminalPaddedSpareBound.actual μ Y hY η i hm (fun a=>rows (T a)) (measurable_rows.comp hT)
    (fun a=>(free (T a)).1) (fun a=>(free (T a)).2) X hX f hf hf₂ hh hh₁ hp hW
  dsimp only at H
  unfold cost at H ⊢
  rw [sigma (fun z:A×E=>Y z.1) (fun z=>T z.1) (fun z=>σ • X z.1+√(1-σ^2) • z.2)] at H
  exact H
end
end ColdStartV13.VisitTerminalNativeRows
#print axioms ColdStartV13.VisitTerminalNativeRows.actual
