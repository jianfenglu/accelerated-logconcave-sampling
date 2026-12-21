import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticVarianceCurrent
import ColdStartV13.KineticMomentumEntropy

/-! Bound the already selected current, rather than introducing a new
selector in the bound. -/
namespace ColdStartV13.KineticSelectedClockBound
open MeasureTheory ProbabilityTheory InformationTheory Filter InnerProductSpace
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.TransportFromLSI ColdStartV13.KineticVariancePlan
open ColdStartV13.KineticRandomCost ColdStartV13.KineticMarkovProjection
open ColdStartV13.GibbsCurvature ColdStartV13.KineticVarianceCurrent
open ColdStartV13.KineticMomentumEntropy
open scoped ENNReal ProbabilityTheory RealInnerProductSpace MeasureTheory
noncomputable section

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [mE : MeasurableSpace E] [BorelSpace E]

/-- The one-clock lift has exactly the previously selected endpoint
plan as its endpoint marginal. -/
theorem draw_transport_law {A B D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D]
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

/-- Current estimate for the given η-near-optimal transition, with no
choice of a second current kernel. -/
theorem selected_clock_bound [Nontrivial E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X P : Ω→E} (hX : Measurable X) (hP : MemLp P 2 μ)
    {U : E→ℝ} {m ell k η : ℝ} (hm : 0 < m) (hell : 0 < ell)
    (hk : 0 ≤ k) (hη : 0 ≤ η) (hU : Continuous U)
    (hSC : StrongConvexOn Set.univ m U)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hFin : klDiv (μ.map X) (gibbs U) ≠ ⊤)
    (hK : (∫ z, ‖(μ[P | mE.comap X]) z‖^2 ∂μ) ≤ 2*k)
    (C : Kernel (ℝ×E) E) [IsMarkovKernel C] (v : ℝ)
    (hCost : planCost (heatLaw (μ.map X) v ⊗ₘ C.comap (fun x : E => (v,x)) measurable_prodMk_left) ≤
      primalHalfW2Sq (heatLaw (μ.map X) v) (heatLaw (gibbs U) v)+ENNReal.ofReal η) :
    (ell*Real.sqrt m)*|clockCurrent μ X P C ell v| ≤
      2*Real.sqrt (((klDiv (μ.map X) (gibbs U)).toReal+m*η)*k) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let p := μ.map X
  let q := gibbs U
  let : IsProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure q := gibbs_probability hIU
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
    rw [draw_transport_law σ hY K,observe_map_heat μ hX v]
  obtain ⟨hd,hBound⟩ := smoothed_near_optimal_displacement_cost p hm hU hSC hIU hFin v Γ hη hCost
  let d := fun z : (Ω×E)×E => Y z.1-z.2
  have hdM : MemLp d 2 M := hd.comp_measurePreserving ⟨hA,hΓ⟩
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
    (add_nonneg ENNReal.toReal_nonneg (mul_nonneg hm.le hη)) hk hB hK

/-- Specialization to a true phase law. The conditional momentum
energy and position KL are discharged by the joint phase KL. -/
theorem phase_selected_clock_bound [Nontrivial E] (μ : Measure (E×E)) [IsProbabilityMeasure μ]
    {U : E→ℝ} {m ell η : ℝ} (hm : 0 < m) (hell : 0 < ell) (hη : 0 ≤ η)
    (hU : Continuous U) (hSC : StrongConvexOn Set.univ m U)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hFin : klDiv μ ((gibbs U).prod (stdGaussian E)) ≠ ⊤)
    (C : Kernel (ℝ×E) E) [IsMarkovKernel C] (v : ℝ)
    (hCost : planCost (heatLaw μ.fst v ⊗ₘ C.comap (fun x : E => (v,x)) measurable_prodMk_left) ≤
      primalHalfW2Sq (heatLaw μ.fst v) (heatLaw (gibbs U) v)+ENNReal.ofReal η) :
    let hx := (klDiv μ.fst (gibbs U)).toReal
    let k := (klDiv μ ((gibbs U).prod (stdGaussian E))).toReal-hx
    (ell*Real.sqrt m)*|clockCurrent μ Prod.fst Prod.snd C ell v| ≤
      2*Real.sqrt ((hx+m*η)*k) := by
  dsimp only
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hIU
  have hXle : klDiv μ.fst (gibbs U) ≤ klDiv μ ((gibbs U).prod (stdGaussian E)) := by
    have h := klDiv_map_le μ ((gibbs U).prod (stdGaussian E)) measurable_fst
    rwa [← Measure.fst,← Measure.fst,Measure.fst_prod] at h
  obtain ⟨hP,_,hK⟩ := momentum_condExp_energy_le μ (gibbs U) hFin
  exact selected_clock_bound μ measurable_fst hP hm hell
    (sub_nonneg.2 (ENNReal.toReal_mono hFin hXle)) hη hU hSC hIU
    (ne_top_of_le_ne_top hFin hXle) hK C v hCost

end
end ColdStartV13.KineticSelectedClockBound

#print axioms ColdStartV13.KineticSelectedClockBound.draw_transport_law
#print axioms ColdStartV13.KineticSelectedClockBound.selected_clock_bound
#print axioms ColdStartV13.KineticSelectedClockBound.phase_selected_clock_bound

#assert_standard_axioms ColdStartV13.KineticSelectedClockBound.phase_selected_clock_bound
