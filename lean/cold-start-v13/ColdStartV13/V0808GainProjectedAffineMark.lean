import ColdStartV13.V0808GainHeldAffineCE
import ColdStartV13.V0808GainNativeWindowPrice
import ColdStartV13.VisitGeneralActualEasyRead

/-! The exact original projected mark remains projected after combining
the physically held angular offset and matrix on the same side. The
norm inputs are the true high endpoint costs; the assertion does not
assume the conditional equality for the combined mark. -/
namespace ColdStartV13.V0808GainProjectedAffineMark
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.OUGradientBudget (observedPair)
open ColdStartV13.VisitGeneralActualEasyRead (ProjectedMark)
open ColdStartV13.V0808GainNativeWindowPrice.VisitActualWeightedShiftedWindow (high_forget)
open scoped MeasureTheory ProbabilityTheory
noncomputable section
variable {I K : Type*} [Fintype I] [Fintype K]
local notation "X" => V I
local notation "Y" => V K
local notation "S" => X×X
local notation "Ω" => X×(X×X)

theorem actual (ν : Measure X) [IsProbabilityMeasure ν]
    (κ : Kernel X X) [IsMarkovKernel κ] (a : ℝ) (t : ℝ→ℝ)
    (zHi : S→X) (zLo : ℝ→S→X) (hZ : ProjectedMark ν κ a t zHi zLo)
    (A : X→X→L[ℝ]Y) (b : X→Y) (hA : Continuous A) (hb : Continuous b)
    (hbI : MemLp b 2 ν)
    (hPaid : MemLp (fun w : S=>b w.1+A w.1 (zHi w)) 2 (ν ⊗ₘ κ)) :
    ProjectedMark ν κ a t (fun w=>b w.1+A w.1 (zHi w))
      (fun p w=>b w.1+A w.1 (zLo p w)) := by
  let Γ := stdGaussian X
  let μ := ν ⊗ₘ κ.prod (Kernel.const X Γ)
  let F : Ω→S := fun w=>(w.1,w.2.1)
  have hF : MeasurePreserving F μ (ν ⊗ₘ κ) := high_forget ν κ Γ
  let H : Ω→X := zHi ∘ F
  have hBi : Integrable (fun w : Ω=>b w.1) μ :=
    (hbI.comp_measurePreserving ⟨measurable_fst,Measure.fst_compProd _ _⟩).integrable (by norm_num)
  have hHi : Integrable H μ := (hZ.highL2.comp_measurePreserving hF).integrable (by norm_num)
  have hPi : Integrable (fun w : Ω=>b w.1+A w.1 (H w)) μ :=
    (hPaid.comp_measurePreserving hF).integrable (by norm_num)
  have hAi : Integrable (fun w : Ω=>A w.1 (H w)) μ := by
    refine (hPi.sub hBi).congr (ae_of_all μ (fun w=>?_))
    change b w.1+A w.1 (H w)-b w.1=A w.1 (H w)
    exact add_sub_cancel_left _ _
  let ev : (X→L[ℝ]Y)→L[ℝ]X→L[ℝ]Y := (ContinuousLinearMap.apply ℝ Y).flip
  refine ⟨((hb.comp continuous_fst).stronglyMeasurable).add
    (ev.continuous₂.comp_stronglyMeasurable ((hA.comp continuous_fst).stronglyMeasurable.prodMk
      hZ.highMeas)),hPaid,?_,?_⟩
  · filter_upwards [hZ.fibreCont] with p hp
    exact hp.mono (fun x hx=>continuous_const.add ((A x).continuous.comp hx))
  · filter_upwards [hZ.condExp] with p hp
    let R : Ω→S := fun w=>(w.1,observedPair (t p) w.2)
    let m₀ : MeasurableSpace Ω := inferInstance
    let m : MeasurableSpace Ω := (inferInstance : MeasurableSpace S).comap R
    have hObs : Measurable (observedPair (E:=X) (t p)) := by
      unfold observedPair
      exact (measurable_fst.add (measurable_snd.const_smul
        (Real.sqrt (OUIntegratedMark.clock (t p))))).const_smul (Real.exp (-t p))
    have hR : @Measurable Ω S m₀ _ R := measurable_fst.prodMk (hObs.comp measurable_snd)
    have hm : m≤m₀ := hR.comap_le
    have hRead : @Measurable Ω S m _ R := Measurable.of_comap_le le_rfl
    have hAc : StronglyMeasurable[m] (fun w : Ω=>A w.1) :=
      ((hA.comp (continuous_fst : Continuous (Prod.fst : S→X))).stronglyMeasurable).comp_measurable hRead
    have hbc : StronglyMeasurable[m] (fun w : Ω=>b w.1) :=
      ((hb.comp (continuous_fst : Continuous (Prod.fst : S→X))).stronglyMeasurable).comp_measurable hRead
    have he := V0808GainHeldAffineCE.actual μ m hm H
      (fun w : Ω=>b w.1) (fun w : Ω=>A w.1) hHi hBi hbc hAc hAi
    refine he.trans ?_
    filter_upwards [hp] with w hw
    change μ[H | m] w=zLo p (R w) at hw
    change b w.1+A w.1 (μ[H | m] w)=b w.1+A w.1 (zLo p (R w))
    rw [hw]

/-- A genuine bound on the held coefficient makes the offset square
integrable automatically, using the already paid high endpoint. Thus
the lower affine identity needs no independent offset moment input. -/
theorem actual_of_uniform (ν : Measure X) [IsProbabilityMeasure ν]
    (κ : Kernel X X) [IsMarkovKernel κ] (a : ℝ) (t : ℝ→ℝ)
    (zHi : S→X) (zLo : ℝ→S→X) (hZ : ProjectedMark ν κ a t zHi zLo)
    (A : X→X→L[ℝ]Y) (b : X→Y) (hA : Continuous A) (hb : Continuous b)
    (B : ℝ) (hB : ∀x,‖A x‖≤B)
    (hPaid : MemLp (fun w : S=>b w.1+A w.1 (zHi w)) 2 (ν ⊗ₘ κ)) :
    ProjectedMark ν κ a t (fun w=>b w.1+A w.1 (zHi w))
      (fun p w=>b w.1+A w.1 (zLo p w)) := by
  let ev : (X→L[ℝ]Y)→L[ℝ]X→L[ℝ]Y := (ContinuousLinearMap.apply ℝ Y).flip
  have hM : StronglyMeasurable (fun w : S=>A w.1 (zHi w)) :=
    ev.continuous₂.comp_stronglyMeasurable
      ((hA.comp continuous_fst).stronglyMeasurable.prodMk hZ.highMeas)
  have hAZ : MemLp (fun w : S=>A w.1 (zHi w)) 2 (ν ⊗ₘ κ) :=
    hZ.highL2.of_le_mul hM.aestronglyMeasurable
      (.of_forall fun w=>((A w.1).le_opNorm (zHi w)).trans
        (mul_le_mul_of_nonneg_right (hB w.1) (norm_nonneg _)))
  have hOff : MemLp (fun w : S=>b w.1) 2 (ν ⊗ₘ κ) := by
    refine MemLp.ae_eq (ae_of_all (ν ⊗ₘ κ) (fun w=>?_)) (hPaid.sub hAZ)
    change b w.1+A w.1 (zHi w)-A w.1 (zHi w)=b w.1
    exact add_sub_cancel_right _ _
  have hFst : (ν ⊗ₘ κ).map (Prod.fst : S→X)=ν := Measure.fst_compProd _ _
  have hbI : MemLp b 2 ν := by
    rw [←hFst]
    exact (memLp_map_measure_iff hb.stronglyMeasurable.aestronglyMeasurable
      measurable_fst.aemeasurable).2 hOff
  exact actual ν κ a t zHi zLo hZ A b hA hb hbI hPaid

end
end ColdStartV13.V0808GainProjectedAffineMark

#assert_standard_axioms ColdStartV13.V0808GainProjectedAffineMark.actual
#print axioms ColdStartV13.V0808GainProjectedAffineMark.actual

#assert_standard_axioms ColdStartV13.V0808GainProjectedAffineMark.actual_of_uniform
#print axioms ColdStartV13.V0808GainProjectedAffineMark.actual_of_uniform
