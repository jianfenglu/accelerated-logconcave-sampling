import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticPhaseEntropy
import ColdStartV13.KineticHeatReference
import ColdStartV13.KineticRandomComparison
import ColdStartV13.KineticEndpointPairing

/-! Actual randomized Gaussian entropy comparison on the physical phase. -/
namespace ColdStartV13.KineticPhaseComparison
open MeasureTheory ProbabilityTheory InformationTheory Filter Set InnerProductSpace
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.KineticVarianceCurrent
open ColdStartV13.KineticPhaseEntropy ColdStartV13.KineticHeatReference
open ColdStartV13.KineticRandomComparison ColdStartV13.KineticEndpointPairing
open ColdStartV13.KineticGaussianEndpoints ColdStartV13.KineticVariancePlan
open ColdStartV13.GibbsCurvature ColdStartV13.TransportFromLSI ColdStartV13.RelativeDeBruijn
open scoped ENNReal NNReal ProbabilityTheory MeasureTheory RealInnerProductSpace
noncomputable section
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E]

omit [Nontrivial E] in
/-- Gaussian smoothing preserves finite second moment without any
regularity assumption on the unsmoothed measure. -/
theorem heat_position_memLp (p : Measure E) [IsProbabilityMeasure p]
    (hp : MemLp (id : E→E) 2 p) (u : ℝ) :
    MemLp (id : E→E) 2 (heatLaw p u) := by
  let F := fun z : E×E => z.1+Real.sqrt u • z.2
  have hF : Measurable F := by unfold F; fun_prop
  have hN : MemLp (id : E→E) 2 (stdGaussian E) := IsGaussian.memLp_two_id
  have h := (hp.comp_fst (stdGaussian E)).add ((hN.comp_snd p).const_smul (Real.sqrt u))
  change MemLp F 2 (p.prod (stdGaussian E)) at h
  exact (memLp_map_measure_iff (measurable_id.stronglyMeasurable.aestronglyMeasurable) hF.aemeasurable).2 h

/-- Use the actual phase endpoints Z and B with Markov-randomized η
near-optimal transports. Conditional Gaussian comparison, true
reference heat curvature, source entropy data processing, and
transport cost cancellation yield the physical crossed drift. -/
theorem actual_randomized_phase_comparison
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X W : Ω→E} (hX : Measurable X) (hW : Measurable W)
    (hXL : MemLp X 2 μ) (hWL : MemLp W 2 μ)
    (ρ₀ : Measure E) [IsProbabilityMeasure ρ₀]
    {V : E→ℝ} (hV : ContDiff ℝ 1 V) (hconv : ConvexOn ℝ (univ : Set E) V)
    {L : ℝ≥0} (hVL : LipschitzWith L (fderiv ℝ V))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hV₂ : MemLp (id : E→E) 2 (gibbs V))
    {b u η : ℝ} (hb : 0 < b) (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hρ₀ : heatLaw ρ₀ (b^2) = gibbs V)
    (Kz Kb : Kernel E E) [IsMarkovKernel Kz] [IsMarkovKernel Kb] :
    let v := u+b^2
    let p := μ.map X
    let q := gibbs V
    let σ := μ.prod (stdGaussian E)
    let B := observe X v
    let Z := fun z : Ω×E => B z+b • W z.1
    let hB : Measurable B := by unfold B observe; fun_prop
    let hZ : Measurable Z := hB.add ((hW.comp measurable_fst).const_smul b)
    let Λ := μ.map (fun z => (X z+b • W z,W z))
    let pz := σ.map Z
    let pb := σ.map B
    let Γz := pz ⊗ₘ Kz
    let Γb := pb ⊗ₘ Kb
    let Mz := σ ⊗ₘ Kz.comap Z hZ
    let Mb := σ ⊗ₘ Kb.comap B hB
    let l := fun z : E×E =>
      Real.log (HeatEquation.density p v z.1)-Real.log (HeatEquation.density q v z.2)
    let A := (klDiv Λ (ρ₀.prod (stdGaussian E))).toReal
    let h := (klDiv pz (heatLaw q u)).toReal
    let hx := (klDiv p q).toReal
    let zW := (∫ z : (Ω×E)×E, inner ℝ (Z z.1-z.2) (W z.1.1) ∂Mz)/b
    let bW := (∫ z : (Ω×E)×E, inner ℝ (B z.1-z.2) (W z.1.1) ∂Mb)/b
    klDiv Λ (ρ₀.prod (stdGaussian E)) ≠ ⊤ →
    Γz.snd = heatLaw q u → Γb.snd = heatLaw q v →
    planCost Γz ≤ primalHalfW2Sq pz (heatLaw q u)+ENNReal.ofReal η →
    planCost Γb ≤ primalHalfW2Sq pb (heatLaw q v)+ENNReal.ofReal η →
    hx ≤ A ∧ h ≤ A ∧ zW-bW ≤ 2*A-3*h/2-(∫ z, l z ∂Γb)+2*η/b^2 := by
  dsimp only
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let v := u+b^2
  have hv : 0 < v := add_pos_of_nonneg_of_pos hu (sq_pos_of_pos hb)
  let p := μ.map X
  let q := gibbs V
  let : IsProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure q := gibbs_probability hIV
  let σ := μ.prod (stdGaussian E)
  let B := observe X v
  let Z := fun z : Ω×E => B z+b • W z.1
  have hB : Measurable B := by unfold B observe; fun_prop
  have hZ : Measurable Z := hB.add ((hW.comp measurable_fst).const_smul b)
  let Λ := μ.map (fun z => (X z+b • W z,W z))
  let Q := σ.map (fun z => (Z z,B z))
  let : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (hZ.prodMk hB).aemeasurable).mpr inferInstance
  let pz := σ.map Z
  let pb := σ.map B
  let : IsProbabilityMeasure pz := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure pb := (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).mpr inferInstance
  let Γz := pz ⊗ₘ Kz
  let Γb := pb ⊗ₘ Kb
  let Mz := σ ⊗ₘ Kz.comap Z hZ
  let Mb := σ ⊗ₘ Kb.comap B hB
  let l := fun z : E×E =>
    Real.log (HeatEquation.density p v z.1)-Real.log (HeatEquation.density q v z.2)
  let A := (klDiv Λ (ρ₀.prod (stdGaussian E))).toReal
  let h := (klDiv pz (heatLaw q u)).toReal
  let hx := (klDiv p q).toReal
  let zW := (∫ z : (Ω×E)×E, inner ℝ (Z z.1-z.2) (W z.1.1) ∂Mz)/b
  let bW := (∫ z : (Ω×E)×E, inner ℝ (B z.1-z.2) (W z.1.1) ∂Mb)/b
  change klDiv Λ (ρ₀.prod (stdGaussian E)) ≠ ⊤ →
    Γz.snd = heatLaw q u → Γb.snd = heatLaw q v →
    planCost Γz ≤ primalHalfW2Sq pz (heatLaw q u)+ENNReal.ofReal η →
    planCost Γb ≤ primalHalfW2Sq pb (heatLaw q v)+ENNReal.ofReal η →
    hx ≤ A ∧ h ≤ A ∧ zW-bW ≤ 2*A-3*h/2-(∫ z, l z ∂Γb)+2*η/b^2
  intro hFin hΓzs hΓbs hCostZ hCostB
  have hQf : Q.fst = pz := by unfold Q pz Measure.fst; rw [Measure.map_map measurable_fst (hZ.prodMk hB)]; rfl
  have hQs : Q.snd = pb := by unfold Q pb Measure.snd; rw [Measure.map_map measurable_snd (hZ.prodMk hB)]; rfl
  obtain ⟨hBPush,hDPI,hXEnt⟩ := actual_phase_pair_entropy μ hX hW ρ₀ hb.le hu
  change Q.snd = heatLaw p v at hBPush
  change klDiv Q (forwardReference (heatLaw (heatLaw ρ₀ (b^2)) u) b) ≤ _ at hDPI
  rw [hρ₀] at hDPI hXEnt
  obtain ⟨U,hU,hUconv,hUL,hIU,huLaw,hVLaw⟩ :=
    kinetic_heat_reference hV hconv hVL hIV (b:=b) hu
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hIU
  have hPB : MemLp (id : E→E) 2 p :=
    (memLp_map_measure_iff measurable_id.stronglyMeasurable.aestronglyMeasurable hX.aemeasurable).2 hXL
  have hB₂ : MemLp (id : E→E) 2 pb := by
    rw [← hQs,hBPush]; exact heat_position_memLp p hPB v
  have hBVar := hB₂.comp_of_map hB.aemeasurable
  have hZ₂ : MemLp (id : E→E) 2 pz :=
    (memLp_map_measure_iff measurable_id.stronglyMeasurable.aestronglyMeasurable hZ.aemeasurable).2
      (hBVar.add ((hWL.comp_fst (stdGaussian E)).const_smul b))
  have hRef₂ : MemLp (id : E→E) 2 (gibbs U) := by
    rw [← huLaw]; exact heat_position_memLp q hV₂ u
  have hRefv₂ : MemLp (id : E→E) 2 (heatLaw (gibbs U) (b^2)) :=
    heat_position_memLp (gibbs U) hRef₂ (b^2)
  rw [huLaw] at hDPI
  have hFinQ := ne_top_of_le_ne_top hFin hDPI
  have hAQ : (klDiv Q (forwardReference (gibbs U) b)).toReal ≤ A :=
    ENNReal.toReal_mono hFin hDPI
  have hm : Measurable (fun z : E×E => (z.1,z.1+b • z.2)) := by fun_prop
  let : IsProbabilityMeasure (forwardReference (gibbs U) b) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hRefF : (forwardReference (gibbs U) b).fst = gibbs U := by
    unfold forwardReference Measure.fst
    rw [Measure.map_map measurable_fst hm]
    change ((gibbs U).prod (stdGaussian E)).fst = gibbs U
    rw [Measure.fst_prod]
  have hMono := klDiv_map_le Q (forwardReference (gibbs U) b) measurable_fst
  change klDiv Q.fst (forwardReference (gibbs U) b).fst ≤ _ at hMono
  have hMono' : klDiv pz (heatLaw q u) ≤ klDiv Q (forwardReference (gibbs U) b) := by
    calc
      _ = klDiv Q.fst (forwardReference (gibbs U) b).fst := by rw [hRefF,hQf,← huLaw]
      _ ≤ _ := hMono
  refine ⟨ENNReal.toReal_mono hFin hXEnt,ENNReal.toReal_mono hFin (hMono'.trans hDPI),?_⟩
  have hΓzf : Γz.fst = Q.fst := (Measure.fst_compProd pz Kz).trans hQf.symm
  have hΓbf : Γb.fst = Q.snd := (Measure.fst_compProd pb Kb).trans hQs.symm
  rw [huLaw] at hΓzs hCostZ
  rw [← hVLaw] at hΓbs hCostB
  rw [← hQf] at hZ₂ hCostZ
  rw [← hQs] at hB₂ hCostB
  have hCmp := randomized_transport_cancellation Q Γz Γb p hU hUconv hUL hIU hv hb hη hBPush
    hΓzf hΓzs hΓbf hΓbs hZ₂ hB₂ hRef₂ hRefv₂ hCostZ hCostB hFinQ hAQ
  let Qs := Q.map Prod.swap
  let : IsProbabilityMeasure Qs :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  let Tz := KineticRandomEndpoint.retainedMove Γz Q.condKernel
  let Tb := KineticRandomEndpoint.retainedMove Γb Qs.condKernel
  let cz := fun t : (E×E)×E => inner ℝ (t.1.1-t.1.2) (b⁻¹ • (t.1.1-t.2))/b
  let cb := fun t : (E×E)×E => inner ℝ (t.1.1-t.1.2) (b⁻¹ • (t.2-t.1.1))/b
  have hPhase : ∀ z : Ω×E, Z z-B z = b • W z.1 := by intro z; unfold Z; abel
  have hPair := retained_motion_pairings σ hZ hB hb hPhase Kz Kb
  change (∫ a, cz a ∂Tz) = zW ∧ (∫ a, cb a ∂Tb) = bW at hPair
  have hl : Measurable l := by
    have h1 := (HeatEquation.gaussian_density_contDiff_pos p hv).1.continuous.measurable
    have h2 := (HeatEquation.gaussian_density_contDiff_pos q hv).1.continuous.measurable
    exact ((h1.comp measurable_fst).log).sub ((h2.comp measurable_snd).log)
  have hLog := retained_log_pair Γb Qs.condKernel hl
  simp only at hCmp
  change (∫ a, cz a ∂Tz)-(∫ a, cb a ∂Tb) ≤ 2*A-3/2*(klDiv Q.fst (gibbs U)).toReal-
    (∫ a : (E×E)×E, (Real.log (HeatEquation.density p v a.1.1)-
      Real.log (HeatEquation.density (gibbs U) (b^2) a.1.2)) ∂Tb)+2*η/b^2 at hCmp
  -- The mixed likelihood in the reverse bound uses the doubly smoothed
  -- reference. At strictly positive b² and v its density is canonical.
  have hρlift : (fun x => HeatEquation.density (gibbs U) (b^2) x) =
      HeatEquation.density q v := by
    let : IsProbabilityMeasure (gibbs U) := gibbs_probability hIU
    let f := HeatEquation.density (gibbs U) (b^2)
    let g := HeatEquation.density q v
    have hf := (HeatEquation.gaussian_density_contDiff_pos (gibbs U) (sq_pos_of_pos hb)).1.continuous
    have hg := (HeatEquation.gaussian_density_contDiff_pos q hv).1.continuous
    have hLaw : heatLaw (gibbs U) (b^2) = heatLaw q v := hVLaw
    rw [heatLaw_eq_densityLaw (gibbs U) (sq_pos_of_pos hb),heatLaw_eq_densityLaw q hv] at hLaw
    change (volume : Measure E).withDensity (fun x => ENNReal.ofReal (f x)) =
      (volume : Measure E).withDensity (fun x => ENNReal.ofReal (g x)) at hLaw
    have ha := Measure.rnDeriv_withDensity (volume : Measure E) (hf.measurable.ennreal_ofReal)
    have hc := Measure.rnDeriv_withDensity (volume : Measure E) (hg.measurable.ennreal_ofReal)
    change (volume.withDensity (fun x => ENNReal.ofReal (f x))).rnDeriv volume =ᵐ[volume]
      (fun x => ENNReal.ofReal (f x)) at ha
    rw [hLaw] at ha
    have he := ha.symm.trans hc
    have hae : f =ᵐ[(volume : Measure E)] g := by
      filter_upwards [he] with z hz
      exact (ENNReal.ofReal_eq_ofReal_iff
        ((HeatEquation.gaussian_density_contDiff_pos (gibbs U) (sq_pos_of_pos hb)).2 z).le
        ((HeatEquation.gaussian_density_contDiff_pos q hv).2 z).le).mp hz
    exact Measure.eq_of_ae_eq hae hf hg
  have hh : (klDiv Q.fst (gibbs U)).toReal = h := by rw [hQf,← huLaw]
  rw [hPair.1,hPair.2,hh] at hCmp
  simp_rw [congrFun hρlift] at hCmp
  change zW-bW ≤ 2*A-3/2*h-(∫ a, l a.1 ∂Tb)+2*η/b^2 at hCmp
  rw [hLog] at hCmp
  linarith only [hCmp]

end
end ColdStartV13.KineticPhaseComparison

#print axioms ColdStartV13.KineticPhaseComparison.actual_randomized_phase_comparison

#assert_standard_axioms ColdStartV13.KineticPhaseComparison.heat_position_memLp
#assert_standard_axioms ColdStartV13.KineticPhaseComparison.actual_randomized_phase_comparison
