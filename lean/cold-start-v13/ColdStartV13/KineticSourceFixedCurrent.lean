import ColdStartV13.KineticSourceClockFamily
import ColdStartV13.KineticSelectedClockBound
import ColdStartV13.KineticActualClockIdentity
import ColdStartV13.KineticFibreAssembly
import ColdStartV13.SourceCrossedPlaneData
import ColdStartV13.SourceRandomizedCrossedPlane

/-! The fixed physical comparison uses the actual stage-consistent
current on both sides, and genuine entropy/mean-force terms. -/
namespace ColdStartV13.KineticSourceFixedCurrent
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonMomentStep
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.PhysicalLengthReplay
open ColdStartV13.RandomLengthDisintegration
open ColdStartV13.KineticSourcePhaseClock ColdStartV13.KineticSourceClockFamily
open ColdStartV13.KineticSourceClockSelector ColdStartV13.KineticFibreAssembly
open ColdStartV13.KineticSelectedClockBound ColdStartV13.KineticNextClock
open ColdStartV13.KineticActualClockIdentity ColdStartV13.KineticReferencePair
open ColdStartV13.KineticVariance ColdStartV13.KineticVarianceCurrent
open ColdStartV13.KineticVariancePlan ColdStartV13.KineticPhaseComparison
open ColdStartV13.GibbsCurvature ColdStartV13.TransportFromLSI
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.SourceCrossedPlaneData
open ColdStartV13.SourceShiftedPlane ColdStartV13.ScoreAlgebra ColdStartV13.ActualMeanSlope
open ColdStartV13.ShiftedPlaneAlgebra ColdStartV13.HeatPosteriorUpper
open ColdStartV13.SourceRandomizedCrossedPlane ColdStartV13.SourcePlaneMomentUse
open ColdStartV13.SourcePlaneIntegrability
open scoped ENNReal NNReal ProbabilityTheory MeasureTheory RealInnerProductSpace
noncomputable section

section Lift

variable {E R : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace R]

/-- Ignoring the independent table tape gives exactly the incoming
phase current, not merely the same bound. -/
theorem incoming_clock_ignore_table (μ : Measure (E×E)) [IsProbabilityMeasure μ]
    (ν : Measure R) [IsProbabilityMeasure ν]
    (C : Kernel (ℝ×E) E) [IsMarkovKernel C] (ell v : ℝ) :
    clockCurrent (μ.prod ν) (fun z => z.1.1) (fun z => z.1.2) C ell v =
      clockCurrent μ Prod.fst Prod.snd C ell v := by
  let γ := stdGaussian E
  let σ := (μ.prod ν).prod γ
  let M := fun z : ((E×E)×R)×E => (z.1.1,z.2)
  let K := C.comap (fun z : (E×E)×E => (v,observe Prod.fst v z))
    (by unfold observe; fun_prop)
  let Φ := fun z : ((E×E)×E)×E =>
    inner ℝ (observe Prod.fst v z.1-z.2) z.1.1.2
  have hΦ : Measurable Φ := by unfold Φ observe; fun_prop
  have hI := hΦ.stronglyMeasurable.integral_kernel_prod_right' (κ:=K)
  have hMeas : Measurable M := measurable_fst.fst.prodMk measurable_snd
  have hP : σ.map M = μ.prod γ := by
    have H := Measure.map_prod_map (μ.prod ν) γ measurable_fst measurable_id
    rw [Measure.map_id,Measure.map_fst_prod,measure_univ,one_smul] at H
    exact H.symm
  have hJ := integral_map (hMeas.aemeasurable (μ:=σ)) hI.aestronglyMeasurable
  rw [hP] at hJ
  change (∫ z, (fun y => ∫ w, Φ (y,w) ∂K y) (M z) ∂σ)/ell =
    (∫ z, ∫ y, Φ (z,y) ∂K z ∂(μ.prod γ))/ell
  rw [← hJ]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- An actual lifted plan with finite second moments on both endpoint
marginals has square-integrable displacement on the original tape. -/
theorem lifted_plan_displacement {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (K : Kernel E E) [IsMarkovKernel K]
    {Y : Ω→E} (hY : Measurable Y)
    (hx : MemLp id 2 (μ.map Y)) (hy : MemLp id 2 (μ.map Y ⊗ₘ K).snd) :
    MemLp (fun z : Ω×E => Y z.1-z.2) 2 (μ ⊗ₘ K.comap Y hY) := by
  let Γ := μ.map Y ⊗ₘ K
  let Z := fun z : Ω×E => (Y z.1,z.2)
  have hZ : Measurable Z := (hY.comp measurable_fst).prodMk measurable_snd
  have hΓ := draw_transport_law μ hY K
  change (μ ⊗ₘ K.comap Y hY).map Z = Γ at hΓ
  have hS : Γ.fst = μ.map Y := Measure.fst_compProd _ _
  have hD : MemLp (fun z : E×E => z.1-z.2) 2 Γ :=
    ((hS.symm ▸ hx).comp_of_map measurable_fst.aemeasurable).sub
      (hy.comp_of_map measurable_snd.aemeasurable)
  exact hD.comp_measurePreserving ⟨hZ,hΓ⟩

end Lift

variable {p d : ℕ} {q L : ℝ}

/-- Source position second moment in every variance clock. -/
theorem phaseClockMeasure_memLp (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (j : ℕ) (h : ℕ→ℝ×ℝ) (v : ℝ) :
    MemLp id 2 (phaseClockMeasure F n ξ j h v) := by
  unfold phaseClockMeasure
  rw [← clockSeedMap_law F n ξ j h v]
  have hm : Measurable (fun a => clockSeedMap F n ξ j ((pastLengths j h,v),a)) :=
    (clockSeedMap_measurable F n ξ j).comp (measurable_const.prodMk measurable_id)
  exact (memLp_map_measure_iff continuous_id.aestronglyMeasurable hm.aemeasurable).2
    (clockSeedMap_memLp_realized F n ξ j h v)

/-- The source's fixed-length current comparison with no hypothetical
independence, optical map, or unverified clock re-identification. The
explicit η term is the actual near-optimality slack. -/
theorem actual_source_fixed_current [Nontrivial (Space d)]
    (F : Frame p q L (Space d)) (n : ℕ) {ξ : ℝ}
    (h : ℕ→ℝ×ℝ) (j : ℕ)
    (ρ₀ : Measure (Space d)) [IsProbabilityMeasure ρ₀]
    {V : Space d→ℝ} (hV : ContDiff ℝ 1 V)
    (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    {m : ℝ} {M : NNReal} (hm : 0 < m)
    (hSC : StrongConvexOn Set.univ m V) (hVL : LipschitzWith M (fderiv ℝ V))
    (hV₂ : MemLp id 2 (gibbs V))
    {u η ell : ℝ} (hell : 0 < ell) (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1)
    (C : ClockFamily d) (hC : ∀ l, IsMarkovKernel (C l))
    (hPlan : ∀ (i : ℕ) (v : ℝ), 0 ≤ v → (selectedStagePlan F n ξ C i h v).snd = heatLaw (gibbs V) v ∧
      planCost (selectedStagePlan F n ξ C i h v) ≤
        primalHalfW2Sq (phaseClockMeasure F n ξ i h v) (heatLaw (gibbs V) v)+ENNReal.ofReal η) :
    let b := length (h j).1 (h j).2
    let v := u+b^2
    let Λ := actualShiftedPhase F n ξ h j
    let n₀ := (phaseLaw F n ξ h j).fst
    let Cb := specializeClock j (C j) (pastLengths j h)
    let Cz := specializeClock (j+1) (C (j+1)) (pastLengths (j+1) h)
    let A := (klDiv Λ (ρ₀.prod (stdGaussian (Space d)))).toReal
    let Hx := (klDiv n₀ (gibbs V)).toReal
    let Hz := (klDiv (phaseClockMeasure F n ξ (j+1) h u) (heatLaw (gibbs V) u)).toReal
    let G := ∫ x, forceGap V x (gradient V x) (meanSlope F n ξ h j x) ξ ∂n₀
    ell/2 ≤ b ∧ b ≤ ell → 2*ξ*v ≤ 1 →
    heatLaw ρ₀ (b^2) = gibbs V → klDiv Λ (ρ₀.prod (stdGaussian (Space d))) ≠ ⊤ →
      ∃ R : Space d×Space d→ℝ,
        llr (phaseLaw F n ξ h j) ((gibbs V).prod (stdGaussian (Space d))) =ᵐ[phaseLaw F n ξ h j] R ∧
        Integrable (fun z : Space d×Space d => ‖gradient (fun y => R (y,z.2)) z.1‖^2)
          (phaseLaw F n ξ h j) ∧
        clockCurrent (phaseLaw F n ξ h (j+1)) Prod.fst Prod.snd Cz ell u -
          refresh ξ * clockCurrent (phaseLaw F n ξ h j) Prod.fst Prod.snd Cb ell v ≤
          -Hx/8+(A-Hx)/2+3*(A-Hz)/2+G+
          v*(∫ z : Space d×Space d, ‖gradient (fun y => R (y,z.2)) z.1‖^2
              ∂(phaseLaw F n ξ h j))+8*η/ell^2 := by
  intro b v Λ n₀ Cb Cz A Hx Hz G hb hwin hρ hFin
  let μ := sourceInputLaw F n ξ h j
  let X := sourcePosition (p:=p) (d:=d) n
  let P := fun z : Input p (n+1) d => z.1.2
  let W := frozenImpulse F n (h j).1 (h j).2
  let g := meanSlope F n ξ h j
  let : IsMarkovKernel (C j) := hC j
  let : IsMarkovKernel (C (j+1)) := hC (j+1)
  let : IsMarkovKernel Cb := inferInstanceAs (IsMarkovKernel (specializeClock j (C j) (pastLengths j h)))
  let : IsMarkovKernel Cz := inferInstanceAs (IsMarkovKernel (specializeClock (j+1) (C (j+1)) (pastLengths (j+1) h)))
  let Kb := Cb.comap (fun x : Space d => (v,x)) measurable_prodMk_left
  let Kz := Cz.comap (fun x : Space d => (u,x)) measurable_prodMk_left
  let σ := μ.prod (stdGaussian (Space d))
  let B := observe X v
  let Z := fun z : Input p (n+1) d×Space d => B z+b • W z.1
  have hX : Measurable X := sourcePosition_measurable n
  obtain ⟨_,hLW⟩ := frozenImpulse_lipschitz F n (h j).1 (h j).2
  have hW : Measurable W := hLW.continuous.measurable
  have hB : Measurable B := by unfold B observe; fun_prop
  have hZ : Measurable Z := hB.add ((hW.comp measurable_fst).const_smul b)
  have hX₀ : μ.map X = n₀ := by
    rw [sourcePosition_map]
    change (pastKernel F n ξ j (pastLengths j h)).fst = _
    rw [pastKernel_eq_frozenPhase]
  have hb' : 0 < b := length_pos _ _
  have hv : 0 ≤ v := add_nonneg hu (sq_nonneg b)
  have hpair : σ.map (fun z => (Z z,B z)) = physicalEndpointLaw Λ b u := by
    rw [physicalEndpointLaw_eq Λ hb'.le hu]
    exact actual_endpoint_pair_eq μ hX hW b u
  have hPZ : σ.map Z = phaseClockMeasure F n ξ (j+1) h u := by
    have hr := congrArg Measure.fst hpair
    rw [Measure.fst,Measure.map_map measurable_fst (hZ.prodMk hB)] at hr
    exact hr.trans (actual_endpoint_marginal_clocks F n ξ h j hu).1
  have hPB : σ.map B = phaseClockMeasure F n ξ j h v := by rw [observe_map_heat μ hX v,hX₀]; rfl
  obtain ⟨hPlanB,hCostB⟩ := hPlan j v hv
  obtain ⟨hPlanZ,hCostZ⟩ := hPlan (j+1) u hu
  change (phaseClockMeasure F n ξ j h v ⊗ₘ Kb).snd = _ at hPlanB
  change (phaseClockMeasure F n ξ (j+1) h u ⊗ₘ Kz).snd = _ at hPlanZ
  change planCost (phaseClockMeasure F n ξ j h v ⊗ₘ Kb) ≤ _ at hCostB
  change planCost (phaseClockMeasure F n ξ (j+1) h u ⊗ₘ Kz) ≤ _ at hCostZ
  rw [← hPB] at hPlanB hCostB
  rw [← hPZ] at hPlanZ hCostZ
  obtain ⟨U,hU,hIU,hTail,hUeq,hDefect,hg,hgL,_hLog,hGap,hFI⟩ :=
    physical_crossed_plane_data F n ξ h j hV hm hSC hVL
  have hXU : μ.map X = gibbs U := hUeq
  have hN : n₀ = gibbs U := hX₀.symm.trans hXU
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  let : IsProbabilityMeasure (phaseLaw F n ξ h j) := (phaseLaw_hasMoment F n ξ h j).1
  have hmμ : ColdStartV13.ExponentialSquareMoment.HasMoment μ :=
    prod_hasMoment (phaseLaw_hasMoment F n ξ h j).2 (baseLaw_exponential p (n+1) d)
  have hXl := (projection_lipschitz (E:=Space d) (Space d)).1.comp
    (projection_lipschitz (E:=Phase d) (NoiseBlock p (n+1) d)).1
  have hPl := (projection_lipschitz (E:=Space d) (Space d)).2.comp
    (projection_lipschitz (E:=Phase d) (NoiseBlock p (n+1) d)).1
  have hLm {f : Input p (n+1) d→Space d} {k : NNReal}
      (hk : LipschitzWith k f) : MemLp f 2 μ :=
    (hasMoment_memLp_two _ (ColdStartV13.ExponentialSquareMoment.map_lipschitz hk hmμ)).comp_of_map
      hk.continuous.measurable.aemeasurable
  have hXL : MemLp X 2 μ := hLm hXl
  have hPL : MemLp P 2 μ := hLm hPl
  have hWL : MemLp W 2 μ := hLm hLW
  have hKin := actual_fixed_fibre_current μ hX hW hXL hPL hWL ρ₀ hU hV hIU hIV hTail
    hm hSC hVL hV₂ hell hb hu hη hξ hξ₁ hwin hρ hXU g hgL hg hGap hFI Kz Kb hFin
    hPlanZ hPlanB hCostZ hCostB
  have hBL : MemLp id 2 (σ.map B) := hPB.symm ▸ phaseClockMeasure_memLp F n ξ j h v
  have hBB : MemLp id 2 (σ.map B ⊗ₘ Kb).snd := hPlanB.symm ▸ heat_position_memLp _ hV₂ v
  have hbDisp := lifted_plan_displacement σ Kb hB hBL hBB
  have hCb := actual_incoming_clock_eq μ hX hPL Cb ell v hbDisp
  have hCb' : clockCurrent μ X P Cb ell v = clockCurrent (phaseLaw F n ξ h j) Prod.fst
      Prod.snd Cb ell v := incoming_clock_ignore_table (phaseLaw F n ξ h j) _ Cb ell v
  let ν := phaseLaw F n ξ h (j+1)
  let : IsProbabilityMeasure ν := (phaseLaw_hasMoment F n ξ h (j+1)).1
  let Z' := fun z : Phase d×Space d => observe (id : Space d→Space d) u (z.1.1,z.2)
  have hZ' : Measurable Z' := by unfold Z' observe; fun_prop
  have hZeq : Z' = observe Prod.fst u := rfl
  have hp'z : (ν.prod (stdGaussian (Space d))).map Z' = σ.map Z := by
    rw [hZeq,observe_map_heat ν measurable_fst u,hPZ]
    rfl
  have hZL : MemLp id 2 ((ν.prod (stdGaussian (Space d))).map Z') := by
    rw [hp'z,hPZ]
    exact phaseClockMeasure_memLp F n ξ (j+1) h u
  have hZZ : MemLp id 2 (((ν.prod (stdGaussian (Space d))).map Z') ⊗ₘ Kz).snd := by
    rw [hp'z,hPlanZ]
    exact heat_position_memLp _ hV₂ u
  have hzDisp := lifted_plan_displacement (ν.prod (stdGaussian (Space d))) Kz hZ' hZL hZZ
  have hν : refreshedPhaseLaw Λ b ξ = ν := (phaseLaw_succ_eq_refreshedPhaseLaw F n ξ h j).symm
  have hCz := actual_outgoing_clock_eq μ hX hW hWL hb' hu ξ ell Cz
  dsimp only at hCz
  change MemLp (fun z : (Phase d×Space d)×Space d => Z' z.1-z.2) 2
      (((refreshedPhaseLaw Λ b ξ).prod (stdGaussian (Space d))) ⊗ₘ Kz.comap Z' hZ') → _ at hCz
  rw [hν] at hCz
  have hCz' := hCz hzDisp
  dsimp only at hKin hCb
  rw [hCz',hCb,hCb',hPZ,← hN] at hKin
  change clockCurrent (refreshedPhaseLaw Λ b ξ) Prod.fst Prod.snd Cz ell u -
    refresh ξ * clockCurrent (phaseLaw F n ξ h j) Prod.fst Prod.snd Cb ell v ≤
    -Hx/8+(A-Hx)/2+3*(A-Hz)/2+G+v*(∫ x, ‖gradient V x-gradient U x‖^2 ∂n₀)+8*η/ell^2 at hKin
  rw [hν] at hKin
  change clockCurrent (phaseLaw F n ξ h (j+1)) Prod.fst Prod.snd Cz ell u -
    refresh ξ * clockCurrent (phaseLaw F n ξ h j) Prod.fst Prod.snd Cb ell v ≤
    -Hx/8+(A-Hx)/2+3*(A-Hz)/2+G+v*(∫ x, ‖gradient V x-gradient U x‖^2 ∂n₀)+8*η/ell^2 at hKin
  obtain ⟨R,hRN,hIR,hBound⟩ := source_phase_jointFisher_renderer F n hξ h j hU hV hIU
    hIV hTail hN.symm hVL
  have hComp : (∫ x, ‖gradient V x-gradient U x‖^2 ∂gibbs U) ≤
      ∫ z : Space d×Space d, ‖gradient (fun y => R (y,z.2)) z.1‖^2 ∂(phaseLaw F n ξ h j) := by
    have hF := (actual_fisher_finite hU hV hIU hTail hVL).2.2
    rwa [hF] at hBound
  rw [← hN] at hComp
  have hScale := mul_le_mul_of_nonneg_left hComp hv
  exact ⟨R,hRN,hIR,by linarith only [hKin,hScale]⟩

end
end ColdStartV13.KineticSourceFixedCurrent

#print axioms ColdStartV13.KineticSourceFixedCurrent.actual_source_fixed_current
