import ColdStartV13.V0808DirectT4ClockLowerNativeBorel
import ColdStartV13.V0808DirectT4ClockPhysicalDensity
import ColdStartV13.V0808DirectT4ClockJoin

/-! Full lower relative log, not just its spare derivative. The same
unit law fixes the density and the erased marginal for every precision;
the exceptional sets are exchanged only by measured Fubini. -/
namespace ColdStartV13.V0808DirectT4ClockLowerRelative
open Set Filter MeasureTheory ProbabilityTheory
open scoped ContDiff
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitMomentumRegression (absoluteGain scaledPrior physicalNoiseVariance physical_noise_lower)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitRetainedLikelihoodBridge (relativeJointLog)
open ColdStartV13.RetainedWarmLikelihood (ell)
open ColdStartV13.HeatEquation (prefactor)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.V0808InitialHeldSideHaar (face restore restore_meas)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldUnitRows (unitSpare row_data)
open ColdStartV13.V0808InitialCanonicalUpperContinuous (row)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (sideMass)
open ColdStartV13.V0808MixedHeldScheduledOU (density_unique)
open ColdStartV13.V0808MixedT4NativeLowerSections (pinned_factor)
open ColdStartV13.V0808MixedT4NativeQ (f retained_mass_bounds)
open ColdStartV13.V0808DirectT4ClockLowerNativeBorel (G log_borel log_C2)
open ColdStartV13.V0808DirectT4ClockPhysicalDensity (prior retainedA relative actual_gain)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Z" => X × X

def C (D : Inputs d) {E : D.Ambient≃D.Ambient} {v : ℝ}
    (rv : D.Factor E v) (t p : ℝ) (a : D.Erased) : Z→ℝ :=
  relative D.spare rv.unitDensity a (D.heatField t a) (absoluteGain D.retainedMass p)

private theorem gain_sq (D : Inputs d) {p : ℝ} (hp : 10≤p) :
    (absoluteGain D.retainedMass p)^2<1 := by
  obtain ⟨h₀,h₁⟩ := retained_mass_bounds D
  have hz : 0<p := by linarith
  have h := (show 0<1/(2*p) by positivity).trans_le (physical_noise_lower h₀ h₁ hp)
  exact sub_pos.mp h

theorem one_precision (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t p v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (hE : ContDiff ℝ 3 E)
    (hEi : ContDiff ℝ 3 E.symm) (rv : D.Factor E v) :
    ∀ᵐ a ∂(D.fullLaw E v).map (fun y=>(face D.spare y).1),
      C D rv t p a=G D E t (p,a) := by
  obtain ⟨rp,hF⟩ := pinned_factor D hξ hpaths ht hp E he hE hEi
  have hUnit : rp.unitDensity=rv.unitDensity := density_unique rp.unitDensity rv.unitDensity
    rp.unitSmooth.continuous rv.unitSmooth.continuous (fun z=>(rp.unitPos z).le)
    (fun z=>(rv.unitPos z).le) (rp.unitLaw.symm.trans rv.unitLaw)
  let : IsProbabilityMeasure D.reference := D.reference_probability
  have hC : ∀ a,Continuous (D.heatField t a) := by
    intro a
    have hr : 0<1-t^2 := by
      nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    obtain ⟨hK,hKP⟩ := HeatEquation.gaussian_density_contDiff_pos D.reference hr
    have hT : Continuous (fun x : X=>x+t • D.rootMap.adjoint a) :=
      continuous_id.add continuous_const
    exact ((hK.continuous.comp hT).log (fun x=>(hKP _).ne')).neg
  have h := V0808DirectT4ClockPhysicalDensity.actual D.spare (D.unitLaw E) (D.fullLaw E p)
    (gain_sq D hp) rp (D.heatField t) hC
  have hSide : (D.fullLaw E p).map (fun y=>(face D.spare y).1)=
      (D.fullLaw E v).map (fun y=>(face D.spare y).1) :=
    rp.sideMarginal.trans rv.sideMarginal.symm
  rw [hSide] at h
  exact h.mono (fun a ha=>by
    funext z
    change relative D.spare rv.unitDensity a (D.heatField t a) (absoluteGain D.retainedMass p) z =
      V0808MixedT4PhysicalLower.loLog D t (f D E p) a z
    rw [←hUnit,←hF]
    exact ha.2.2.1 z)

theorem continuous_slice (D : Inputs d) {E : D.Ambient≃D.Ambient} {t v p : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p) (rv : D.Factor E v) (a : D.Erased) :
    Continuous (C D rv t p a) := by
  let u := rv.unitDensity
  let κ := prior D.spare u a
  let : IsMarkovKernel (unitSpare D.spare u) := rv.unitSpareMarkov
  let : IsMarkovKernel κ := by unfold κ prior; infer_instance
  obtain ⟨C₀,b,hC,hb,hEnv⟩ := rv.unitUpper
  obtain ⟨_,hκ⟩ := V0808InitialHeldUnitRows.actual D.spare u rv.unitSmooth.continuous
    rv.unitPos hC hb hEnv
  have hB : 0<sideMass D.spare u a :=
    (V0808InitialHeldSideMass.actual D.spare u rv.unitSmooth.continuous rv.unitPos hC hb hEnv a).2
  have hpRow := fun x=>(row_data D.spare u rv.unitSmooth.continuous rv.unitPos hC hb hEnv a x).2
  have hκ' (x : X) : κ x=densityLaw volume (fun o=>u (restore D.spare (a,(x,o)))/row D.spare a u x) :=
    hκ a x
  obtain ⟨_,hm,hEll⟩ := V0808InitialCanonicalUpperContinuous.actual D.spare a u
    rv.unitSmooth.continuous rv.unitPos hC hb hEnv κ (gain_sq D hp) hB hpRow hκ' (D.heatField t a)
  let : IsProbabilityMeasure D.reference := D.reference_probability
  have hr : 0<1-t^2 := by
    nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  obtain ⟨hJ,hJP⟩ := HeatEquation.gaussian_density_contDiff_pos D.reference hr
  have hHeat : Continuous (D.heatField t a) :=
    ((hJ.continuous.comp (continuous_id.add continuous_const)).log (fun x=>(hJP _).ne')).neg
  change Continuous (fun z : Z=>Real.log (row D.spare a u z.1/sideMass D.spare u a) +
    D.heatField t a z.1 + ell (κ z.1) (absoluteGain D.retainedMass p) z.2)
  exact ((((hm.div_const _).log (fun x=>(div_pos (hpRow x) hB).ne')).add hHeat).comp
    continuous_fst).add hEll

private theorem row_borel (D : Inputs d) (u : D.Ambient→ℝ)
    (hu : Measurable u) (x : X) : Measurable (fun a=>row D.spare a u x) := by
  let F : D.Erased×X→ℝ := fun q=>u (restore D.spare (q.1,(x,q.2)))
  have hR : Measurable (fun q : D.Erased×X=>restore D.spare (q.1,(x,q.2))) :=
    (restore_meas D.spare).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hF : Measurable F := hu.comp hR
  exact (hF.stronglyMeasurable.integral_prod_right' (ν:=(volume : Measure X))).measurable

private theorem side_mass_borel (D : Inputs d) (u : D.Ambient→ℝ) (hu : Measurable u) :
    Measurable (sideMass D.spare u) := by
  let F : D.Erased×Z→ℝ := fun q=>u (restore D.spare q)
  have hF : Measurable F := hu.comp (restore_meas D.spare)
  exact (hF.stronglyMeasurable.integral_prod_right'
    (ν:=((volume : Measure X).prod volume))).measurable

private theorem heat_borel_at (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (x : X) :
    Measurable (fun b : D.Erased=>D.heatField t b x) := by
  let : IsProbabilityMeasure D.reference := D.reference_probability
  have hr : 0<1-t^2 := by
    nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hSc : Measurable (fun u : D.Erased=>t • D.rootMap.adjoint u) :=
    D.rootMap.adjoint.continuous.measurable.const_smul t
  have hAt : Measurable (fun u : D.Erased=>x+t • D.rootMap.adjoint u) :=
    measurable_const.add hSc
  have hDen : Measurable (HeatEquation.density D.reference (1-t^2)) :=
    (HeatEquation.gaussian_density_contDiff_pos D.reference hr).1.continuous.measurable
  exact (Real.measurable_log.comp (hDen.comp hAt)).neg

private theorem retained_eval_borel (D : Inputs d) (u : D.Ambient→ℝ) (hu : Measurable u)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (x : X) :
    Measurable (fun b : D.Erased=>retainedA D.spare u b (D.heatField t b) x) := by
  unfold retainedA
  exact (Real.measurable_log.comp ((row_borel D u hu x).div (side_mass_borel D u hu))).add
    (heat_borel_at D ht x)

set_option maxHeartbeats 2600000 in
private theorem ell_eval_borel (D : Inputs d) {E : D.Ambient≃D.Ambient} {v : ℝ}
    (rv : D.Factor E v) (z : Z) :
    Measurable (fun q : ℝ×D.Erased=>
      ell (prior D.spare rv.unitDensity q.2 z.1) (absoluteGain D.retainedMass q.1) z.2) := by
  let R := X×D.Erased
  let κ : Kernel R X := unitSpare D.spare rv.unitDensity
  let : IsMarkovKernel κ := rv.unitSpareMarkov
  let read : ℝ×D.Erased→R×(ℝ×X) := fun q=>((z.1,q.2),(q.1,z.2))
  let den : R×(ℝ×X)→ℝ := fun q=>HeatEquation.density
    (scaledPrior (κ q.1) D.retainedMass q.2.1) (physicalNoiseVariance D.retainedMass q.2.1) q.2.2
  have hRead : Measurable read :=
    (measurable_const.prodMk measurable_snd).prodMk (measurable_fst.prodMk measurable_const)
  have hDen : Measurable den := V0808MixedT4PhysicalBorel.conditional_density (d:=d) κ D.retainedMass
  have hEval (q : ℝ×D.Erased) :
      prior D.spare rv.unitDensity q.2 z.1 = κ (z.1,q.2) := by
    rfl
  let off : ℝ := Real.log (prefactor X 1)
  let tail : ℝ := ‖z.2‖^2/2
  have hForm : (fun q : ℝ×D.Erased=>
      ell (prior D.spare rv.unitDensity q.2 z.1) (absoluteGain D.retainedMass q.1) z.2) =
      fun q=>Real.log (den (read q))-off+tail := by
    funext q
    rw [hEval q]
    rfl
  rw [hForm]
  exact ((Real.measurable_log.comp (hDen.comp hRead)).sub measurable_const).add measurable_const

set_option maxHeartbeats 1800000 in
theorem evaluations_borel (D : Inputs d) {E : D.Ambient≃D.Ambient} {t v : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (rv : D.Factor E v) (z : Z) :
    Measurable (fun q : ℝ×D.Erased=>C D rv t q.1 q.2 z) := by
  unfold C relative
  exact ((retained_eval_borel D rv.unitDensity rv.unitSmooth.continuous.measurable ht z.1).comp
    measurable_snd).add (ell_eval_borel D rv z)

private theorem erased_prob (D : Inputs d) {E : D.Ambient≃D.Ambient} {v : ℝ}
    (rv : D.Factor E v) :
    IsProbabilityMeasure ((D.fullLaw E v).map (fun y=>(face D.spare y).1)) := by
  let ν := ((D.unitLaw E).map (V0808InitialHeldSideAE.split D.spare)).fst
  let : IsProbabilityMeasure ν := rv.retainedProb
  let R := V0808InitialHeldSideFactor.retainedSwap ν
  let : IsProbabilityMeasure R := V0808InitialHeldSideFactor.retainedSwap_prob ν
  have hR : ((D.fullLaw E v).map (fun y=>(face D.spare y).1))=R.fst := rv.sideMarginal
  rw [hR]
  infer_instance

private theorem clock_read (D : Inputs d) {E : D.Ambient≃D.Ambient} {t p v : ℝ}
    (rv : D.Factor E v) (b : D.Erased) (hp : 10≤p) (hpv : p≤v) :
    Function.uncurry (relativeJointLog (prior D.spare rv.unitDensity b)
      (retainedA D.spare rv.unitDensity b (D.heatField t b))
      (Real.exp (-ouPrecisionClock D.retainedMass v p)*absoluteGain D.retainedMass v)) =
      C D rv t p b := by
  obtain ⟨hc,hc'⟩ := retained_mass_bounds D
  exact congrArg (fun β=>Function.uncurry (relativeJointLog (prior D.spare rv.unitDensity b)
    (retainedA D.spare rv.unitDensity b (D.heatField t b)) β)) (actual_gain _ _ _ hc hc' hp hpv)

private theorem evaluation_borel {P S : Type*} [MeasurableSpace P] [MeasurableSpace S]
    (F : P→S→ℝ) (hF : Measurable (Function.uncurry F)) (z : S) :
    Measurable (fun q : P=>F q z) := by
  let read : P→P×S := fun q=>(q,z)
  have hRead : Measurable read := measurable_id.prodMk measurable_const
  exact hF.comp hRead

set_option maxHeartbeats 1600000 in
private theorem actual_lower_eval (D : Inputs d) (hξ : 0<D.ξ) (E : D.Ambient≃D.Ambient)
    (hEi : ContDiff ℝ 3 E.symm) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (z : Z) :
    Measurable (fun q : ℝ×D.Erased=>G D E t q z) := by
  let P := ℝ×D.Erased
  have h : Measurable (Function.uncurry (G D E t)) := log_borel D hξ E hEi (t:=t) ht
  exact evaluation_borel (P:=P) (S:=Z) (G D E t) h z

set_option maxHeartbeats 2700000 in
theorem swap_original (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (ha : 10≤a)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (hE : ContDiff ℝ 3 E)
    (hEi : ContDiff ℝ 3 E.symm) (rv : D.Factor E v) :
    ∀ᵐ b ∂(D.fullLaw E v).map (fun y=>(face D.spare y).1),
      ∀ᵐ p ∂(volume : Measure ℝ).restrict (Icc a (a+1)),
        C D rv t p b=G D E t (p,b) := by
  let A := D.Erased
  let ρ := (volume : Measure ℝ).restrict (Icc a (a+1))
  let τ : Measure A := (D.fullLaw E v).map (fun y=>(face D.spare y).1)
  let F : ℝ→A→Z→ℝ := C D rv t
  let L : ℝ→A→Z→ℝ := fun p b=>G D E t (p,b)
  let : IsProbabilityMeasure τ := erased_prob D rv
  have hLegal : ∀ᵐ p ∂ρ,p∈Icc a (a+1) := ae_restrict_mem measurableSet_Icc
  have hFB (z : Z) : Measurable (fun q : ℝ×A=>F q.1 q.2 z) := evaluations_borel D ht rv z
  have hLB (z : Z) : Measurable (fun q : ℝ×A=>L q.1 q.2 z) :=
    actual_lower_eval D hξ E hEi ht z
  have hFC (p : ℝ) (hp : p∈Icc a (a+1)) (b : A) : Continuous (F p b) :=
    continuous_slice D ht (ha.trans hp.1) rv b
  have hLC (p : ℝ) (b : A) : Continuous (L p b) :=
    (log_C2 D hξ hpaths E ht he hE hEi (p,b)).continuous
  have hOrig (p : ℝ) (hp : p∈Icc a (a+1)) : ∀ᵐ b ∂τ,F p b=L p b :=
    one_precision D hξ hpaths ht (ha.trans hp.1) E he hE hEi rv
  have hEq : ∀ᵐ p ∂ρ,∀ᵐ b ∂τ,F p b=L p b := hLegal.mono hOrig
  exact V0808DirectT4ClockJoin.swap_whole_spatial ρ τ F L (Icc a (a+1)) hLegal
    hFB hLB hFC (fun p _ b=>hLC p b) hEq

set_option maxHeartbeats 2700000 in
/-- This is exactly the whole-spatial lower equality consumed by
ClockPriceAE, with the same p interval and upper gain as the original. -/
theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (hE : ContDiff ℝ 3 E)
    (hEi : ContDiff ℝ 3 E.symm) (rv : D.Factor E v) :
    ∀ᵐ b ∂(D.fullLaw E v).map (fun y=>(face D.spare y).1),
      (fun p=>Function.uncurry (relativeJointLog (prior D.spare rv.unitDensity b)
        (retainedA D.spare rv.unitDensity b (D.heatField t b))
        (Real.exp (-ouPrecisionClock D.retainedMass v p)*absoluteGain D.retainedMass v)))
      =ᵐ[(volume : Measure ℝ).restrict (Icc a (a+1))] (fun p=>G D E t (p,b)) := by
  let ρ := (volume : Measure ℝ).restrict (Icc a (a+1))
  let τ := (D.fullLaw E v).map (fun y=>(face D.spare y).1)
  have hLegal : ∀ᵐ p ∂ρ,p∈Icc a (a+1) := ae_restrict_mem measurableSet_Icc
  have hSwap : ∀ᵐ b ∂τ,∀ᵐ p ∂ρ,C D rv t p b=G D E t (p,b) :=
    swap_original D hξ hpaths ht ha E he hE hEi rv
  filter_upwards [hSwap] with b hb
  filter_upwards [hLegal,hb] with p hp hPoint
  have hPv : p≤v := by linarith only [hp.2,hv.1]
  exact (clock_read D (t:=t) rv b (ha.trans hp.1) hPv).trans hPoint

end
end ColdStartV13.V0808DirectT4ClockLowerRelative
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockLowerRelative.one_precision
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockLowerRelative.evaluations_borel
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockLowerRelative.swap_original
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockLowerRelative.actual
