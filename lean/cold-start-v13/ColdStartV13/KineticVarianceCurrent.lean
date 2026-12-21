import ColdStartV13.KineticVarianceSelector
import ColdStartV13.KineticRandomCost
import ColdStartV13.KineticMarkovProjection

/-! A jointly measurable current over all variances at a fixed phase law. -/
namespace ColdStartV13.KineticVarianceCurrent
open MeasureTheory ProbabilityTheory InformationTheory Filter InnerProductSpace
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.KineticVarianceSelector
open ColdStartV13.TransportFromLSI ColdStartV13.KineticVariancePlan
open ColdStartV13.KineticRandomCost ColdStartV13.KineticMarkovProjection ColdStartV13.GibbsCurvature
open scoped ENNReal ProbabilityTheory RealInnerProductSpace MeasureTheory
noncomputable section
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [mE : MeasurableSpace E] [BorelSpace E]

def observe (X : Ω→E) (v : ℝ) (z : Ω×E) : E := X z.1+Real.sqrt v • z.2

def clockCurrent (μ : Measure Ω) (X P : Ω→E) (C : Kernel (ℝ×E) E) (ell v : ℝ) : ℝ :=
  (∫ z : Ω×E, ∫ y, inner ℝ (observe X v z-y) (P z.1) ∂(C (v,observe X v z))
    ∂(μ.prod (stdGaussian E)))/ell

/-- The dependence on variance is actually measurable, not an external
choice of the physical current at every variance. -/
theorem clockCurrent_measurable (μ : Measure Ω) [IsProbabilityMeasure μ] (X P : Ω→E)
    (hX : Measurable X) (hP : Measurable P) (C : Kernel (ℝ×E) E) [IsMarkovKernel C]
    (ell : ℝ) : Measurable (clockCurrent μ X P C ell) := by
  let T := fun z : ℝ×(Ω×E) => (z.1,observe X z.1 z.2)
  have hT : Measurable T := by unfold T observe; fun_prop
  let G := fun z : (ℝ×(Ω×E))×E => inner ℝ (observe X z.1.1 z.1.2-z.2) (P z.1.2.1)
  have hG : Measurable G := by unfold G observe; fun_prop
  let CC := C.comap T hT
  have hI := hG.stronglyMeasurable.integral_kernel_prod_right' (κ:=CC)
  have hOuter := hI.integral_kernel_prod_right' (κ := Kernel.const ℝ (μ.prod (stdGaussian E)))
  change Measurable (fun v : ℝ =>
    (∫ z : Ω×E, ∫ y, inner ℝ (observe X v z-y) (P z.1) ∂(C (v,observe X v z))
      ∂(μ.prod (stdGaussian E)))/ell)
  simpa only [CC,Kernel.comap_apply,Kernel.const_apply,T,G] using hOuter.measurable.div_const ell

/-- Given the actual source marginal after Gaussian noise, drawing
an additional endpoint from the transition pushes to the true plan. -/
private theorem map_draw {A B D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D]
    (μ : Measure A) [IsProbabilityMeasure μ] {Y : A→B} (hY : Measurable Y)
    (C : Kernel B D) [IsMarkovKernel C] :
    (μ ⊗ₘ C.comap Y hY).map (fun z : A×D => (Y z.1,z.2)) = μ.map Y ⊗ₘ C := by
  let F := fun z : A×D => (Y z.1,z.2)
  have hF : Measurable F := (hY.comp measurable_fst).prodMk measurable_snd
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hF]
  change (∫⁻ z, (f ∘ F) z ∂(μ ⊗ₘ C.comap Y hY)) = _
  rw [Measure.lintegral_compProd (hf.comp hF),
    Measure.lintegral_compProd hf,lintegral_map (hf.lintegral_kernel_prod_right' (κ:=C)) hY]
  rfl

theorem observe_map_heat (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω→E} (hX : Measurable X) (v : ℝ) :
    (μ.prod (stdGaussian E)).map (observe X v) = heatLaw (μ.map X) v := by
  let F := fun z : E×E => z.1+Real.sqrt v • z.2
  have hF : Measurable F := by unfold F; fun_prop
  have hP := Measure.map_prod_map μ (stdGaussian E) hX measurable_id
  change _ = (μ.map X |>.prod (stdGaussian E)).map F
  have hGprod : (μ.map X).prod (stdGaussian E) = (μ.prod (stdGaussian E)).map (Prod.map X id) := by
    simpa only [Measure.map_id] using hP
  rw [hGprod,Measure.map_map hF (hX.prodMap measurable_id)]
  rfl

/-- The v13 physical current with conditional momentum energy K,
implemented through a *single* jointly measurable transport kernel
and controlled along the entire clock by H_X + mη. -/
theorem exists_bounded_clock_current [Nontrivial E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X P : Ω→E} (hX : Measurable X) (hPM : Measurable P) (hP : MemLp P 2 μ)
    (hX₂ : MemLp X 2 μ) {U : E→ℝ} {m ell k η : ℝ} (hm : 0 < m) (hell : 0 < ell)
    (hk : 0 ≤ k) (hη : 0 < η) (hU : Continuous U)
    (hSC : StrongConvexOn Set.univ m U)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hU₂ : MemLp id 2 (gibbs U))
    (hFin : klDiv (μ.map X) (gibbs U) ≠ ⊤)
    (hK : (∫ z, ‖(μ[P | mE.comap X]) z‖^2 ∂μ) ≤ 2*k) :
    ∃ (C : Kernel (ℝ×E) E), IsMarkovKernel C ∧
      Measurable (clockCurrent μ X P C ell) ∧ ∀ v ≥ 0,
      let Γ := heatLaw (μ.map X) v ⊗ₘ C.comap (fun x : E => (v,x)) measurable_prodMk_left
      Γ.fst = heatLaw (μ.map X) v ∧ Γ.snd = heatLaw (gibbs U) v ∧
      planCost Γ ≤ primalHalfW2Sq (heatLaw (μ.map X) v) (heatLaw (gibbs U) v) + ENNReal.ofReal η ∧
      (ell*Real.sqrt m)*|clockCurrent μ X P C ell v| ≤
        2*Real.sqrt (((klDiv (μ.map X) (gibbs U)).toReal+m*η)*k) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let p := μ.map X
  let q := gibbs U
  let : IsProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure q := gibbs_probability hIU
  have hP₂ : MemLp (id : E→E) 2 p :=
    (memLp_map_measure_iff measurable_id.stronglyMeasurable.aestronglyMeasurable hX.aemeasurable).2 hX₂
  obtain ⟨C₂,C,hC₂,hC,hSel⟩ := exists_variance_near_optimal_disintegrated p q hP₂ hU₂ hη
  let : IsMarkovKernel C := hC
  refine ⟨C,hC,clockCurrent_measurable μ X P hX hPM C ell,?_⟩
  intro v hv
  let K := C.comap (fun x : E => (v,x)) measurable_prodMk_left
  let σ := μ.prod (stdGaussian E)
  let Y := observe X v
  have hY : Measurable Y := by unfold Y observe; fun_prop
  let M := σ ⊗ₘ K.comap Y hY
  let : IsProbabilityMeasure (heatLaw p v) := isProbabilityMeasure_heatLaw p v
  let Γ := heatLaw p v ⊗ₘ K
  let A := fun z : (Ω×E)×E => (Y z.1,z.2)
  have hA : Measurable A := (hY.comp measurable_fst).prodMk measurable_snd
  have hΓ : M.map A = Γ := by
    unfold M A Γ
    rw [map_draw σ hY K,observe_map_heat μ hX v]
  obtain ⟨hΓfst,hΓsnd,hEq,hCost⟩ := hSel v hv
  change Γ = C₂ v at hEq
  rw [← hEq] at hCost hΓfst hΓsnd
  change Γ.fst = _ ∧ Γ.snd = _ ∧ _ ∧ _
  refine ⟨hΓfst,hΓsnd,hCost,?_⟩
  obtain ⟨hd,hBound⟩ := smoothed_near_optimal_displacement_cost p hm hU hSC hIU hFin v Γ hη.le hCost
  let d := fun z : (Ω×E)×E => Y z.1-z.2
  have hdM : MemLp d 2 M :=
    hd.comp_measurePreserving ⟨hA,hΓ⟩
  have hB : (∫ z, ‖d z‖^2 ∂M) ≤ 2*((klDiv p q).toReal+m*η)/m := by
    have hi := hd.integrable_norm_pow' (p:=2)
    have hI : AEStronglyMeasurable (fun z : E×E => ‖z.1-z.2‖^2) (M.map A) := by
      rw [hΓ]; exact hi.aestronglyMeasurable
    have hMap := integral_map hA.aemeasurable hI
    rw [hΓ] at hMap
    exact hMap.symm.trans_le hBound
  let F := fun z : (Ω×E)×E => inner ℝ (d z) (P z.1.1)
  have hP' : MemLp (fun z : (Ω×E)×E => P z.1.1) 2 M :=
    (hP.comp_fst (stdGaussian E)).comp_measurePreserving ⟨measurable_fst,Measure.fst_compProd σ _⟩
  have hFI : Integrable F M :=
    (L2.integrable_inner (𝕜:=ℝ) (hdM.toLp d) (hP'.toLp (fun z => P z.1.1))).congr
      ((hdM.coeFn_toLp.and hP'.coeFn_toLp).mono fun z ⟨hz,hz'⟩ => by
        change inner ℝ (hdM.toLp d z) (hP'.toLp (fun t => P t.1.1) z) = _
        rw [hz,hz'])
  have hCur : clockCurrent μ X P C ell v = (∫ z, F z ∂M)/ell := by
    rw [Measure.integral_compProd hFI]
    rfl
  rw [hCur]
  let step := fun z : E×E => z.1+Real.sqrt v • z.2
  have hs : Measurable step := by unfold step; fun_prop
  have h: F = fun z : (Ω×E)×E => inner ℝ ((fun y : E×E => y.1-y.2) (step (X z.1.1,z.1.2),z.2)) (P z.1.1) := rfl
  rw [h]
  have hw : Measurable (fun y : E×E => y.1-y.2) := by fun_prop
  exact current_bound_randomized hX hs K hP hw.stronglyMeasurable hdM hell hm
    (add_nonneg ENNReal.toReal_nonneg (mul_nonneg hm.le hη.le)) hk hB hK

end
end ColdStartV13.KineticVarianceCurrent

#print axioms ColdStartV13.KineticVarianceCurrent.clockCurrent_measurable
#print axioms ColdStartV13.KineticVarianceCurrent.exists_bounded_clock_current
