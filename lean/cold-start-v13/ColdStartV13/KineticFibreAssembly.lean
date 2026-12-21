import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticPhaseComparison
import ColdStartV13.KineticPhysicalFibre
import ColdStartV13.KineticCrossedPlane
import ColdStartV13.KineticLikelihood

/-! The full fixed-fibre physical current inequality with randomized transports. -/
namespace ColdStartV13.KineticFibreAssembly
open MeasureTheory ProbabilityTheory InformationTheory Filter Set InnerProductSpace
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.KineticVarianceCurrent
open ColdStartV13.KineticPhaseEntropy ColdStartV13.KineticPhaseComparison
open ColdStartV13.KineticPhysicalFibre ColdStartV13.KineticCrossedPlane ColdStartV13.KineticLikelihood
open ColdStartV13.KineticVariance ColdStartV13.KineticVariancePlan
open ColdStartV13.GibbsCurvature ColdStartV13.TransportFromLSI
open ColdStartV13.SourceShiftedPlane ColdStartV13.ShiftedPlaneAlgebra
open ColdStartV13.EntropyJacobian ColdStartV13.ScoreAlgebra ColdStartV13.HeatPosteriorUpper
open scoped ENNReal NNReal ProbabilityTheory MeasureTheory RealInnerProductSpace
noncomputable section
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [mE : MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E] in
private theorem draw_map {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    {Y : A→E} (hY : Measurable Y) (C : Kernel E E) [IsMarkovKernel C] :
    (μ ⊗ₘ C.comap Y hY).map (fun z : A×E => (Y z.1,z.2)) = μ.map Y ⊗ₘ C := by
  let F := fun z : A×E => (Y z.1,z.2)
  have hF : Measurable F := (hY.comp measurable_fst).prodMk measurable_snd
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hF]
  change (∫⁻ z, (f ∘ F) z ∂(μ ⊗ₘ C.comap Y hY)) = _
  rw [Measure.lintegral_compProd (hf.comp hF),
    Measure.lintegral_compProd hf,lintegral_map (hf.lintegral_kernel_prod_right' (κ:=C)) hY]
  rfl

/-- Both transported positions use the true phase and selected
near-optimal kernels. The resulting pointwise current inequality
contains only genuine source costs and 8η/ℓ². In particular no endpoint
KL comparison, crossed supporting plane, or refresh identity is assumed. -/
theorem actual_fixed_fibre_current
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X P W : Ω→E} (hX : Measurable X) (hW : Measurable W)
    (hXL : MemLp X 2 μ) (hPL : MemLp P 2 μ) (hWL : MemLp W 2 μ)
    (ρ₀ : Measure E) [IsProbabilityMeasure ρ₀]
    {U V : E→ℝ} (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hTail : DensityTail (normalizedDensity U))
    {m : ℝ} {L : ℝ≥0} (hm : 0 < m)
    (hSC : StrongConvexOn (univ : Set E) m V)
    (hVL : LipschitzWith L (fderiv ℝ V)) (hV₂ : MemLp (id : E→E) 2 (gibbs V))
    {b u η ξ ell : ℝ} (hell : 0 < ell) (hb : ell/2 ≤ b ∧ b ≤ ell) (hu : 0 ≤ u)
    (hη : 0 ≤ η) (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1) (hwindow : 2*ξ*(u+b^2) ≤ 1)
    (hρ₀ : heatLaw ρ₀ (b^2) = gibbs V) (hXp : μ.map X = gibbs U)
    (g : E→E) (hgL : MemLp g 2 (gibbs U))
    (hg : (μ[(fun z => P z-W z) | mE.comap X]) =ᵐ[μ] (fun z => b • g (X z)))
    (hGap : Integrable (fun x => forceGap V x (gradient V x) (g x) ξ) (gibbs U))
    (hFI : Integrable (fun x => ‖gradient V x-gradient U x‖^2) (gibbs U))
    (Kz Kb : Kernel E E) [IsMarkovKernel Kz] [IsMarkovKernel Kb] :
    let v := u+b^2
    let p := gibbs U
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
    let gap := ∫ x, forceGap V x (gradient V x) (g x) ξ ∂p
    let FI := ∫ x, ‖gradient V x-gradient U x‖^2 ∂p
    let A := (klDiv Λ (ρ₀.prod (stdGaussian E))).toReal
    let h := (klDiv pz (heatLaw q u)).toReal
    let hx := (klDiv p q).toReal
    let current := (∫ z : (Ω×E)×E, inner ℝ (B z.1-z.2) (P z.1.1) ∂Mb)/ell
    let currentOut := (∫ z : ((Ω×E)×E)×E, inner ℝ (Z z.1.1-z.1.2)
      (refresh ξ • (W z.1.1.1+Real.sqrt ξ • z.2)) ∂(Mz.prod (stdGaussian E)))/ell
    klDiv Λ (ρ₀.prod (stdGaussian E)) ≠ ⊤ →
    Γz.snd = heatLaw q u → Γb.snd = heatLaw q v →
    planCost Γz ≤ primalHalfW2Sq pz (heatLaw q u)+ENNReal.ofReal η →
    planCost Γb ≤ primalHalfW2Sq pb (heatLaw q v)+ENNReal.ofReal η →
    currentOut-refresh ξ*current ≤ -hx/8+(A-hx)/2+3*(A-h)/2+gap+v*FI+8*η/ell^2 := by
  dsimp only
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let v := u+b^2
  have hb' := (div_pos hell (by norm_num : (0:ℝ)<2)).trans_le hb.1
  have hv : 0 < v := add_pos_of_nonneg_of_pos hu (sq_pos_of_pos hb')
  let p := gibbs U
  let q := gibbs V
  let : IsProbabilityMeasure p := gibbs_probability hIU
  let : IsProbabilityMeasure q := gibbs_probability hIV
  let σ := μ.prod (stdGaussian E)
  let B := observe X v
  let Z := fun z : Ω×E => B z+b • W z.1
  have hB : Measurable B := by unfold B observe; fun_prop
  have hZ : Measurable Z := hB.add ((hW.comp measurable_fst).const_smul b)
  let Λ := μ.map (fun z => (X z+b • W z,W z))
  let pz := σ.map Z
  let pb := σ.map B
  let : IsProbabilityMeasure pz := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure pb := (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).mpr inferInstance
  let Γz := pz ⊗ₘ Kz
  let Γb := pb ⊗ₘ Kb
  let Mz := σ ⊗ₘ Kz.comap Z hZ
  let Mb := σ ⊗ₘ Kb.comap B hB
  let gap := ∫ x, forceGap V x (gradient V x) (g x) ξ ∂p
  let FI := ∫ x, ‖gradient V x-gradient U x‖^2 ∂p
  let A := (klDiv Λ (ρ₀.prod (stdGaussian E))).toReal
  let h := (klDiv pz (heatLaw q u)).toReal
  let hx := (klDiv p q).toReal
  let current := (∫ z : (Ω×E)×E, inner ℝ (B z.1-z.2) (P z.1.1) ∂Mb)/ell
  let currentOut := (∫ z : ((Ω×E)×E)×E, inner ℝ (Z z.1.1-z.1.2)
      (refresh ξ • (W z.1.1.1+Real.sqrt ξ • z.2)) ∂(Mz.prod (stdGaussian E)))/ell
  change klDiv Λ (ρ₀.prod (stdGaussian E)) ≠ ⊤ →
    Γz.snd = heatLaw q u → Γb.snd = heatLaw q v →
    planCost Γz ≤ primalHalfW2Sq pz (heatLaw q u)+ENNReal.ofReal η →
    planCost Γb ≤ primalHalfW2Sq pb (heatLaw q v)+ENNReal.ofReal η →
    currentOut-refresh ξ*current ≤ -hx/8+(A-hx)/2+3*(A-h)/2+gap+v*FI+8*η/ell^2
  intro hFin hΓzs hΓbs hCostZ hCostB
  let l := fun z : E×E =>
    Real.log (HeatEquation.density p v z.1)-Real.log (HeatEquation.density q v z.2)
  have hConv : ConvexOn ℝ (univ : Set E) V := strongConvexOn_zero.mp (StrongConvexOn.mono hm.le hSC)
  obtain ⟨hXA,hzA,hCmp⟩ := actual_randomized_phase_comparison μ hX hW hXL hWL ρ₀ hV hConv
    hVL hIV hV₂ hb' hu hη hρ₀ Kz Kb hFin hΓzs hΓbs hCostZ hCostB
  change (klDiv (μ.map X) q).toReal ≤ A at hXA
  rw [hXp] at hXA hCmp
  have hXp₂ : MemLp (id : E→E) 2 p := by
    unfold p
    rw [← hXp]
    exact (memLp_map_measure_iff measurable_id.stronglyMeasurable.aestronglyMeasurable hX.aemeasurable).2 hXL
  have hPb : pb = heatLaw p v := by unfold pb B; rw [observe_map_heat μ hX v,hXp]
  have hb₂ : MemLp (id : E→E) 2 pb := hPb.symm ▸ heat_position_memLp p hXp₂ v
  have hz₂ : MemLp (id : E→E) 2 pz :=
    (memLp_map_measure_iff measurable_id.stronglyMeasurable.aestronglyMeasurable hZ.aemeasurable).2
      ((hb₂.comp_of_map hB.aemeasurable).add ((hWL.comp_fst (stdGaussian E)).const_smul b))
  have hΓzf : Γz.fst = pz := Measure.fst_compProd pz Kz
  have hΓbf : Γb.fst = pb := Measure.fst_compProd pb Kb
  have hΓzD : MemLp (fun z : E×E => z.1-z.2) 2 Γz :=
    ((hΓzf.symm ▸ hz₂).comp_of_map measurable_fst.aemeasurable).sub
      ((hΓzs.symm ▸ heat_position_memLp q hV₂ u).comp_of_map measurable_snd.aemeasurable)
  have hΓbD : MemLp (fun z : E×E => z.1-z.2) 2 Γb :=
    ((hΓbf.symm ▸ hb₂).comp_of_map measurable_fst.aemeasurable).sub
      ((hΓbs.symm ▸ heat_position_memLp q hV₂ v).comp_of_map measurable_snd.aemeasurable)
  have hKL : klDiv p q ≠ ⊤ := by
    have hA := (actual_phase_pair_entropy μ hX hW ρ₀ hb'.le hu).2.2
    rw [hXp,hρ₀] at hA
    exact ne_top_of_le_ne_top hFin hA
  have hLog := gibbs_logRatio_integrable hU.continuous hIU hIV hKL
  have hl : Integrable l Γb := mixed_heat_log_integrable p q Γb hv
    (hΓbf.symm ▸ hb₂) (hΓbs.symm ▸ heat_position_memLp q hV₂ v)
  have hPlane := physical_randomized_shifted_plane μ hU hV hIU hIV hTail hm hSC hVL hv hξ hwindow hb'
    Kb hX hXp (hPL.sub hWL) g hg hgL hLog hGap hFI
  have hl' := hl
  have hD' := hΓbD
  unfold Γb at hl' hD'
  rw [hPb] at hl' hD'
  have hPlane' := hPlane hl' hD'
  rw [← hPb] at hPlane'
  let dz := fun z : (Ω×E)×E => Z z.1-z.2
  let db := fun z : (Ω×E)×E => B z.1-z.2
  let WM := fun z : (Ω×E)×E => W z.1.1
  let PM := fun z : (Ω×E)×E => P z.1.1
  have hlZ : MeasurePreserving (fun z : (Ω×E)×E => (Z z.1,z.2)) Mz Γz :=
    ⟨(hZ.comp measurable_fst).prodMk measurable_snd,draw_map σ hZ Kz⟩
  have hlB : MeasurePreserving (fun z : (Ω×E)×E => (B z.1,z.2)) Mb Γb :=
    ⟨(hB.comp measurable_fst).prodMk measurable_snd,draw_map σ hB Kb⟩
  have hdz : MemLp dz 2 Mz := hΓzD.comp_measurePreserving hlZ
  have hdb : MemLp db 2 Mb := hΓbD.comp_measurePreserving hlB
  have hwz : MemLp WM 2 Mz := (hWL.comp_fst (stdGaussian E)).comp_measurePreserving
    ⟨measurable_fst,Measure.fst_compProd σ _⟩
  have hwb : MemLp WM 2 Mb := (hWL.comp_fst (stdGaussian E)).comp_measurePreserving
    ⟨measurable_fst,Measure.fst_compProd σ _⟩
  have hpb : MemLp PM 2 Mb := (hPL.comp_fst (stdGaussian E)).comp_measurePreserving
    ⟨measurable_fst,Measure.fst_compProd σ _⟩
  have hG0 : 0 ≤ gap := by
    apply integral_nonneg
    intro x
    have hF := finite_conjugate_of_strong_convex hm hV.continuous hSC (g x)
    have hs : inner ℝ (g x) x-V x ≤ sSup (range (fun z => inner ℝ (g x) z-V z)) :=
      le_csSup hF ⟨x,rfl⟩
    change 0 ≤ V x+sSup (range (fun z => inner ℝ (g x) z-V z))-inner ℝ (g x) x+
      ‖g x-gradient V x‖^2/(2*ξ)
    linarith only [hs,div_nonneg (sq_nonneg ‖g x-gradient V x‖) (by positivity : 0 ≤ 2*ξ)]
  have hF0 : 0 ≤ v*FI := mul_nonneg hv.le (integral_nonneg (fun _ => sq_nonneg _))
  exact physical_pointwise_current Mz Mb hdz hwz hdb hwb hpb hell hξ.le hξ₁ hb
    ENNReal.toReal_nonneg hXA hzA hG0 hF0 hη hCmp hPlane'

end
end ColdStartV13.KineticFibreAssembly

#print axioms ColdStartV13.KineticFibreAssembly.actual_fixed_fibre_current

#assert_standard_axioms ColdStartV13.KineticFibreAssembly.actual_fixed_fibre_current
