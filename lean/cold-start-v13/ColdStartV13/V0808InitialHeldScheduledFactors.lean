import ColdStartV13.V0808InitialHeldScheduledGeometry
import ColdStartV13.V0808InitialHeldUnitInput
import ColdStartV13.V0808InitialHeldPhysicalLaws
import ColdStartV13.V0808InitialPositionSelectedChart
import ColdStartV13.V0808InitialHeldFromUnitAndHigh
import ColdStartV13.VisitMomentumRegression
import ColdStartV13.V0808OriginalRawFirst
import ColdStartV13.VisitFullArrayThirdChart

set_option maxHeartbeats 1500000

/-! The scheduled finite observation changes only the true spare of the
original unit tagged draw. This couples the two actual split laws
directly, without constructing a second arbitrary latent conditional. -/

/-! The actual unit draw establishes its own retained law and its actual
normalized spare. This closes the remaining β=1 split without importing
the old latent source kernel or a selected conditional version. -/
namespace ColdStartV13.V0808InitialHeldUnitSplit
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos stdDensity_contDiff)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.V0808InitialHeldSideHaar (face restore base base_prob)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialHeldUnitRows (unitSpare row_data)
open ColdStartV13.V0808InitialThinNormalizedFibre (mass fibre fibre_markov disintegration_identity)
open ColdStartV13.V0808InitialThinFibreScale (factor)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "M" => (X×A)
local notation "Z" => (X×X)

private theorem map_density_e {U W : Type*} [MeasurableSpace U] [MeasurableSpace W]
    (μ : Measure U) (e : U≃ᵐ W) (g : U→ℝ≥0∞) (hg : Measurable g) :
    (μ.withDensity g).map e=(μ.map e).withDensity (g ∘ e.symm) := by
  ext U₀ hU₀
  rw [Measure.map_apply e.measurable hU₀,withDensity_apply _ (e.measurable hU₀),withDensity_apply _ hU₀,
    ←lintegral_indicator (e.measurable hU₀),←lintegral_indicator hU₀,
    lintegral_map ((hg.comp e.symm.measurable).indicator hU₀) e.measurable]
  apply lintegral_congr
  intro x
  simp only [Set.indicator,Set.mem_preimage,Function.comp_apply,e.symm_apply_apply]
  rfl

theorem literal_density (j : Fin n) (f : M→ℝ) (hf : Measurable f) :
    let V := (volume : Measure X)
    let Γ := densityLaw (V.prod (volume : Measure A)) f
    let τ := base (d:=d) j
    let g := fun y : M×X=>ENNReal.ofReal (f (restore j (y.1.2,(y.1.1,y.2)))/
      (stdDensity y.1.2/stdDensity (0:X)))
    Γ.map (split j)=((V.prod τ).prod V).withDensity g := by
  intro V Γ τ g
  let : IsProbabilityMeasure τ := base_prob j
  let a : (A×X)×X≃ᵐ A×(X×X) := MeasurableEquiv.prodAssoc
  let e : A×X≃ᵐ X×A := MeasurableEquiv.prodComm
  let B : A×Z≃ᵐ M×X := a.symm.trans (e.prodCongr (MeasurableEquiv.refl X))
  let q := fun y : A×Z=>ENNReal.ofReal (f (restore j y)/(stdDensity y.1/stdDensity (0:X)))
  have mq : Measurable q := ((hf.comp (V0808InitialHeldSideHaar.restore_meas j)).div
    ((stdDensity_contDiff.continuous.measurable.comp measurable_fst).div_const _)).ennreal_ofReal
  have hS : split (d:=d) j=B ∘ face j := by
    funext y
    rw [Function.comp_apply,V0808InitialHeldSideHaar.literal_face]
    rfl
  have hB : (τ.prod (V.prod V)).map B=(V.prod τ).prod V := by
    have h := Measure.map_prod_map (τ.prod V) V e.measurable (measurable_id : Measurable (id : X→X))
    rw [Measure.map_id] at h
    change (τ.prod (V.prod V)).map ((Prod.map e id) ∘ a.symm)=_
    rw [←Measure.map_map (e.measurable.prodMap measurable_id) a.symm.measurable,
      (measurePreserving_prodAssoc τ V V).symm.map_eq,←h]
    change (((τ.prod V).map Prod.swap).prod V)=_
    rw [Measure.prod_swap]
  rw [hS,←Measure.map_map B.measurable (V0808InitialHeldSideHaar.face_meas j),
    V0808InitialHeldSideHaar.actual j f hf,
    map_density_e _ B q mq,hB]
  rfl

theorem actual (j : Fin n) (f : M→ℝ) (hf : Continuous f) (hp : ∀y,0<f y)
    {C b : ℝ} (hC : 0<C) (hb : 0<b) (hEnv : ∀y,f y≤C*Real.exp (-b*‖y‖^2)) :
    let Γ := densityLaw ((volume : Measure X).prod (volume : Measure A)) f
    IsProbabilityMeasure Γ →
    let μ := (Γ.map (split j)).fst
    IsProbabilityMeasure μ ∧ IsMarkovKernel (unitSpare j f) ∧
      Γ.map (split j)=μ ⊗ₘ unitSpare j f := by
  intro Γ hΓ μ
  let : IsProbabilityMeasure Γ := hΓ
  let V := (volume : Measure X)
  let τ := base (d:=d) j
  let : IsProbabilityMeasure τ := base_prob j
  let q := fun y : M×X=>ENNReal.ofReal (f (restore j (y.1.2,(y.1.1,y.2))))
  let c := fun y : M=>ENNReal.ofReal ((stdDensity y.2/stdDensity (0:X))⁻¹)
  let g := fun y : M×X=>ENNReal.ofReal (f (restore j (y.1.2,(y.1.1,y.2)))/
    (stdDensity y.1.2/stdDensity (0:X)))
  have ms : Measurable (fun y : M×X=>(y.1.2,(y.1.1,y.2))) :=
    measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)
  have mq : Measurable q := (hf.measurable.comp ((V0808InitialHeldSideHaar.restore_meas j).comp ms)).ennreal_ofReal
  have mg : Measurable g :=
    ((hf.measurable.comp ((V0808InitialHeldSideHaar.restore_meas j).comp ms)).div
      ((stdDensity_contDiff.continuous.measurable.comp measurable_fst.snd).div_const _)).ennreal_ofReal
  have hC₀ (x : M) : 0<(stdDensity x.2/stdDensity (0:X))⁻¹ :=
    inv_pos.mpr (div_pos (stdDensity_pos _) (stdDensity_pos _))
  have hc (x : M) : c x≠0 := (ENNReal.ofReal_pos.mpr (hC₀ x)).ne'
  have hc' (x : M) : c x≠⊤ := ENNReal.ofReal_ne_top
  have hFac (x : M) (z : X) : g (x,z)=c x*q (x,z) := by
    unfold g c q
    rw [←ENNReal.ofReal_mul (hC₀ x).le,div_eq_mul_inv,mul_comm]
  have hR (x : M) := row_data j f hf hp hC hb hEnv x.2 x.1
  have hmq (x : M) : mass V q x=ENNReal.ofReal
      (V0808InitialCanonicalUpperContinuous.row j x.2 f x.1) :=
    (ofReal_integral_eq_lintegral_ofReal (hR x).1 (ae_of_all _ fun _=>(hp _).le)).symm
  have h0 (x : M) : mass V q x≠0 := by rw [hmq]; exact (ENNReal.ofReal_pos.mpr (hR x).2).ne'
  have hQ (x : M) : mass V q x≠⊤ := by rw [hmq]; exact ENNReal.ofReal_ne_top
  have hMass (x : M) : mass V g x=c x*mass V q x := by
    unfold mass
    simp_rw [hFac x]
    exact lintegral_const_mul _ (mq.comp measurable_prodMk_left)
  have hg0 (x : M) : mass V g x≠0 := by rw [hMass]; exact mul_ne_zero (hc x) (h0 x)
  have hgF (x : M) : mass V g x≠⊤ := by rw [hMass]; exact ENNReal.mul_ne_top (hc' x) (hQ x)
  have hK := fibre_markov V g mg hg0 hgF
  let : IsMarkovKernel (fibre V g) := hK
  have hFull : Γ.map (split j)=((V.prod τ).withDensity (mass V g)) ⊗ₘ fibre V g :=
    (literal_density j f hf.measurable).trans (disintegration_identity (V.prod τ) V g mg hg0 hgF)
  have hμ : μ=(V.prod τ).withDensity (mass V g) := by
    unfold μ
    rw [hFull,Measure.fst_compProd]
  have hF : fibre V g=unitSpare j f := by
    ext x s hs
    have h := factor V q g mq mg x (c x) (hc x) (hc' x) (h0 x) (hQ x) (hFac x)
    change fibre V g x s=fibre V q x s
    rw [h]
  have mSplit : Measurable (split (d:=d) j) := by
    unfold V0808InitialHeldSideAE.split V0808InitialHeldSideAE.eraseArray V0808InitialHeldSideAE.spare
    fun_prop
  let : IsProbabilityMeasure (Γ.map (split j)) :=
    (Measure.isProbabilityMeasure_map_iff mSplit.aemeasurable).2 inferInstance
  refine ⟨inferInstance,hF ▸ hK,?_⟩
  rw [hFull,hμ,hF]

end
end ColdStartV13.V0808InitialHeldUnitSplit
#assert_standard_axioms ColdStartV13.V0808InitialHeldUnitSplit.actual
#print axioms ColdStartV13.V0808InitialHeldUnitSplit.actual

/-! The complete exact scheduled-law upper position adapter, before any
lag pricing. It discharges the two split inputs of the thin conditional
proof directly on the physical beta=1 and finite-p scheduled paths. -/
namespace ColdStartV13.V0808InitialHeldScheduledUpper
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Gradient ENNReal BigOperators MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitSparePhysical (basis)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw vol)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff paddedCoeff_mass)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced reduced_mass)
open ColdStartV13.VisitMomentumRegression (absoluteGain physical_noise_lower physicalNoiseVariance)
open ColdStartV13.VisitNativeTraceRead (atom peek)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitComplementDensity (stdDensity)
open ColdStartV13.HeatEquation (density)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.VisitFullArrayChart (replaceRow positive_C2_density_of_chart)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.GainActualForwardClock ColdStartV13.QuadratureFitTransfer
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGrid ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.RetainedWarmLikelihood (ell)
open ColdStartV13.V0808InitialHeldSideHaar (face restore)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialHeldSideFactor (retainedSwap retainedSwap_prob swapSpare)
open ColdStartV13.V0808InitialCanonicalUpperContinuous (row)
open ColdStartV13.V0808InitialHeldUnitRows (unitSpare)
open ColdStartV13.V0808InitialUnitInputEnvelope (unitInput)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe)
open ColdStartV13.V0808InitialHeldPhysicalHighSplit (attenBefore)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.VisitActualMixedGainTape (actualMixedTags taggedArray taggedArray_measurable)
open ColdStartV13.VisitGaussianSupply (baseMeasure Realization)
open ColdStartV13.VisitRankOneGaussian (replaceProjection)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Z" => (X×X)

/-- Original physical kernels and positive densities, before any heat reference
or held differentiation. Keeping these witnesses in a named type avoids
a dependent chain of existential subgoals in the scheduled constructor. -/
structure NativeFactor {d n : ℕ} (j : Fin n) (β : ℝ)
    (Γ₁ Γ : Measure (State d n)) where
  unitDensity : State d n→ℝ
  fullDensity : State d n→ℝ
  unitLaw : Γ₁=densityLaw (vol d n) unitDensity
  fullLaw : Γ=densityLaw (vol d n) fullDensity
  unitSmooth : ContDiff ℝ 2 unitDensity
  fullSmooth : ContDiff ℝ 2 fullDensity
  unitPos : ∀ y,0<unitDensity y
  fullPos : ∀ y,0<fullDensity y
  sideMassPos : ∀ a : ArraySpace n d,
    0<∫ z : Space d×Space d,fullDensity (restore j (a,z))
      ∂((volume : Measure (Space d)).prod volume)
  unitUpper : ∃ C b : ℝ,0<C ∧ 0<b ∧ ∀ y,unitDensity y≤C*Real.exp (-b*‖y‖^2)
  fullUpper : ∃ C b : ℝ,0<C ∧ 0<b ∧ ∀ y,fullDensity y≤C*Real.exp (-b*‖y‖^2)
  retainedProb : IsProbabilityMeasure (Γ₁.map (split j)).fst
  unitSpareMarkov : IsMarkovKernel (unitSpare j unitDensity)
  unitSplit : Γ₁.map (split j)=(Γ₁.map (split j)).fst ⊗ₘ unitSpare j unitDensity
  fullSplit : Γ.map (split j)=(Γ₁.map (split j)).fst ⊗ₘ observe (unitSpare j unitDensity) β
  sideMarginal : Γ.map (fun y=>(face j y).1)=(retainedSwap (Γ₁.map (split j)).fst).fst

theorem native_factor (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge C.p)) (hpaths : Function.Injective paths)
    {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p) :
    let n := (paddedRows C.p H nw g₁ g₂).length
    ∀ ζ : Fin n→ℝ, (∀i,0≤ζ i) → (∀i,ζ i≤1) →
    let M := State d (n+1)
    let i : Fin (n+1) := 0
    let j := Fin.last n
    let _A := ArraySpace (n+1) d
    let R := lift (d:=d) (basis i)
    let η := reduced (paddedCoeff C.p H nw g₁ g₂) ζ
    let β := absoluteGain (∑k,(η k)^2) p
    ∀ E : M≃M, (∀y,E y=replaceRow R (fun x z=>initialMomentumAt C.frame C.p1 ((2*t,x),z)) y) →
    let Γ₁ := (unitInput C.frame depth ξ hist step H nw time g₁ g₂ paths ζ).map E
    let Γ := (rawLaw C.frame depth ξ hist step H nw time g₁ g₂ paths ζ p).map E
    Nonempty (NativeFactor j β Γ₁ Γ) := by
  intro n ζ hζ₀ hζ₁ M i j A R η β E he Γ₁ Γ
  have hn : 0<n := by simp [n,paddedRows]
  have hij : i≠j := fun h=>Nat.ne_of_lt hn (congrArg Fin.val h)
  have hmass : ∑k,(η k)^2≤1/128 :=
    (reduced_mass _ ζ hζ₀ hζ₁).trans (paddedCoeff_mass C.p H nw C.p1 g₁ g₂)
  have hN : 0≤∑ k,(η k)^2 := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hp0 : 0<p := by linarith
  have hβ : β^2<1 := by
    have hv := physical_noise_lower hN hmass hp
    change 1/(2*p)≤1-β^2 at hv
    have h₀ : 0<1/(2*p) := by positivity
    linarith only [hv,h₀]
  obtain ⟨D,θ,hDθ,hθForm,_,_,_,_,hOn,hE,hEi⟩ :=
    V0808InitialPositionSelectedChart.actual C ht i E he
  obtain ⟨hsp,hatom⟩ := V0808InitialPhysicalSpareFixed.actual i j hij (fun x z=>D x z) E hOn
  have hA : 90≤C.A := by have := C.hA; omega
  have hFt : (C.frame.rootBound:ℝ)=rowBound C.p C.q := by
    unfold Data.frame posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA C.k16 (show C.k=2^C.s from rfl) C.cut = u
    rcases u with ⟨_,_,_,_,_,_,_⟩
    rfl
  obtain ⟨A₁,J₁,hA₁,hJ₁,hGrow,hJac⟩ :=
    V0808InitialObservedChartEnvelope.actual C.frame C.p1 ht i E D hFt
      (fun x z=>(hDθ x z).trans (hθForm x z)) hE hEi hOn
  obtain ⟨g₁₀,hU,hU2,hUP,B₁₀,b₁₀,hB₁₀,hb₁₀,hUEnv⟩ :=
    V0808InitialUnitInputEnvelope.actual C.frame depth hξ hist step H nw time C.p1 g₁ g₂ paths hpaths ζ hζ₀ hζ₁
  obtain ⟨g₀,hG,hG2,hGP,_,B₀,b₀,_,_,hB₀,hb₀,_,_,hGEnv,_⟩ :=
    VisitActualRawGaussianBounds.actual_native_raw_gaussian_bounds C.frame depth hξ hist step H nw time
      C.p1 g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  let : (vol d (n+1)).IsAddHaarMeasure := by unfold vol; infer_instance
  let f₁ := obs E g₁₀
  let f := obs E g₀
  obtain ⟨hMap₁,hf₁,hf₁P⟩ := positive_C2_density_of_chart (vol d (n+1)) E hE hEi g₁₀ hU2 hUP
  obtain ⟨hMap,hf,hfP⟩ := positive_C2_density_of_chart (vol d (n+1)) E hE hEi g₀ hG2 hGP
  have hΓ₁ : Γ₁=densityLaw (vol d (n+1)) f₁ := by unfold Γ₁; rw [hU]; exact hMap₁
  have hΓ : Γ=densityLaw (vol d (n+1)) f := by unfold Γ; rw [hG]; exact hMap
  have hF₁ := V0808InitialObservedUpperEnvelope.actual E g₁₀ hA₁ hJ₁ hB₁₀ hb₁₀ hGrow hJac
    (fun y=>(hUP y).le) hUEnv
  have hF := V0808InitialObservedUpperEnvelope.actual E g₀ hA₁ hJ₁ hB₀ hb₀ hGrow hJac
    (fun y=>(hGP y).le) hGEnv
  let Λ := phaseLaw C.frame depth ξ hist (step+1)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  let tags := actualMixedTags H time g₁ g₂ paths
  let B := taggedArray (d:=d) tags
  have mB : Measurable B := taggedArray_measurable tags
  let Q := lift (d:=d) (spareCompletion η)
  let U₁ := fun z : (X×X)×Realization d=>(z.1.1,replaceProjection Q z.1.2 (B z.2))
  have mU₁ : Measurable U₁ := by unfold U₁ replaceProjection; fun_prop
  have hUnitProb : IsProbabilityMeasure (unitInput C.frame depth ξ hist step H nw time g₁ g₂ paths ζ) := by
    change IsProbabilityMeasure ((Λ.prod (baseMeasure d)).map U₁)
    exact (Measure.isProbabilityMeasure_map_iff mU₁.aemeasurable).2 inferInstance
  have hΓ₁Prob : IsProbabilityMeasure Γ₁ :=
    (Measure.isProbabilityMeasure_map_iff hE.continuous.measurable.aemeasurable).2 hUnitProb
  let ν := (Γ₁.map (split j)).fst
  let κ₁ := unitSpare j f₁
  have hΓ₁Prob' : IsProbabilityMeasure (densityLaw (vol d (n+1)) f₁) := hΓ₁ ▸ hΓ₁Prob
  obtain ⟨hnP,hκ,hUnit⟩ :=
    V0808InitialHeldUnitSplit.actual j f₁ hf₁.continuous hf₁P hF₁.1 hF₁.2.1 hF₁.2.2 hΓ₁Prob'
  have hν : IsProbabilityMeasure ν := by simpa only [ν,hΓ₁,vol] using hnP
  let : IsProbabilityMeasure ν := hν
  let : IsMarkovKernel κ₁ := hκ
  have hUnit' : Γ₁.map (split j)=ν ⊗ₘ κ₁ := by
    simpa only [ν,κ₁,hΓ₁,vol] using hUnit
  have hFinite : Γ.map (split j)=ν ⊗ₘ observe κ₁ β := by
    dsimp only [Γ]
    rw [V0808InitialHeldScheduledAttenuation.actual C.frame depth ξ hist step H nw time g₁ g₂ p paths ζ]
    rw [V0808InitialHeldPhysicalHighSplit.gain_exact η hmass hp]
    exact V0808InitialHeldPhysicalHighSplit.high_law j β E hE.continuous hsp hatom
      _ ν κ₁ hUnit'
  have hB (a : A) : 0<∫ z : Z,f (restore j (a,z)) ∂((volume : Measure X).prod volume) :=
    (V0808InitialHeldSideMass.actual j f hf.continuous hfP hF.1 hF.2.1 hF.2.2 a).2
  let S := retainedSwap ν
  let : IsProbabilityMeasure S := retainedSwap_prob ν
  let K := S.condKernel ⊗ₖ swapSpare (observe κ₁ β)
  have hSideFace : Γ.map (face j)=S.fst ⊗ₘ K :=
    V0808InitialHeldSideFactor.actual j Γ ν _ hFinite
  have hSide : Γ.map (fun y=>(face j y).1)=S.fst := by
    change Γ.map (Prod.fst ∘ face j)=S.fst
    rw [←Measure.map_map measurable_fst (V0808InitialHeldSideHaar.face_meas j),hSideFace]
    exact Measure.fst_compProd S.fst K
  have hEnv₁ : ∃ C₁ b₁ : ℝ,0<C₁ ∧ 0<b₁ ∧ ∀ y,f₁ y≤C₁*Real.exp (-b₁*‖y‖^2) :=
    ⟨J₁*B₁₀*Real.exp b₁₀,b₁₀/(2*A₁^2),hF₁.1,hF₁.2.1,hF₁.2.2⟩
  have hEnv₂ : ∃ C₂ b₂ : ℝ,0<C₂ ∧ 0<b₂ ∧ ∀ y,f y≤C₂*Real.exp (-b₂*‖y‖^2) :=
    ⟨J₁*B₀*Real.exp b₀,b₀/(2*A₁^2),hF.1,hF.2.1,hF.2.2⟩
  exact ⟨⟨f₁,f,hΓ₁,hΓ,hf₁,hf,hf₁P,hfP,hB,hEnv₁,hEnv₂,hν,hκ,hUnit',hFinite,hSide⟩⟩

end
end ColdStartV13.V0808InitialHeldScheduledUpper

#assert_standard_axioms ColdStartV13.V0808InitialHeldScheduledUpper.native_factor
#print axioms ColdStartV13.V0808InitialHeldScheduledUpper.native_factor

/-! Exactly identify a positive continuous scheduled finite density with
the same original old likelihood chosen by the positional score and price. -/
namespace ColdStartV13.V0808InitialHeldChosenDensity
open Set Filter MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeAncestralDensity (State vol rawLaw)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitSparePhysical (observedColumn precisionGain)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitFullArrayChart (positive_C2_density_of_chart)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw)
open ColdStartV13.ComparisonTableTree (Frame)
open ColdStartV13.VisitController (Edge)
noncomputable section
variable {grid rows d : ℕ} {q L : ℝ}
local notation "X" => Space d

theorem actual (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ) (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1)
    {p : ℝ} (hp : 10≤p) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y)
    (hLaw : (momentumObservedLaw (phaseLaw F depth ξ hist (step+1))
      (precisionGain p) (Real.sqrt (1-(precisionGain p)^2))).map (WithLp.toLp 2)=
        densityLaw (stdGaussian (Joint X)) k) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let μ := rawLaw F depth ξ hist step H nw time g₁ g₂ paths ζ p
    let b := observedColumn (spareCompletion (reduced (paddedCoeff grid H nw g₁ g₂) ζ))
      (Fin.last n) (precisionGain p)
    ∀ (E : State d (n+1)≃State d (n+1)), ContDiff ℝ 3 E → ContDiff ℝ 3 E.symm →
      ∀ f : State d (n+1)→ℝ, Continuous f → (∀y,0<f y) →
        μ.map E=densityLaw (vol d (n+1)) f → f=obs E (raw k b) := by
  intro n μ b E hE hEi f hf hfP hμ
  have hμ₀ : μ=densityLaw (vol d (n+1)) (raw k b) :=
    (V0808OriginalRawFirst.actual F depth hξ hist step H nw time hg g₁ g₂ paths hpaths ζ
      hζ₀ hζ₁ hp k hk hkP hLaw).1
  obtain ⟨hRaw,hPos⟩ := raw_jets k hk hkP b
  let : (vol d (n+1)).IsAddHaarMeasure := by unfold vol; infer_instance
  obtain ⟨hMap,hCont,hP⟩ := positive_C2_density_of_chart (vol d (n+1)) E hE hEi (raw k b) hRaw hPos
  have hEq : densityLaw (vol d (n+1)) f=densityLaw (vol d (n+1)) (obs E (raw k b)) :=
    hμ.symm.trans (by rw [hμ₀]; exact hMap)
  have hAE := (withDensity_eq_iff_of_sigmaFinite (μ:=vol d (n+1))
    hf.measurable.ennreal_ofReal.aemeasurable
    hCont.continuous.measurable.ennreal_ofReal.aemeasurable).mp hEq
  exact Measure.eq_of_ae_eq
    (hAE.mono (fun y hy=>(ENNReal.ofReal_eq_ofReal_iff (hfP y).le (hP y).le).mp hy))
    hf hCont.continuous
end
end ColdStartV13.V0808InitialHeldChosenDensity
#assert_standard_axioms ColdStartV13.V0808InitialHeldChosenDensity.actual
#print axioms ColdStartV13.V0808InitialHeldChosenDensity.actual
