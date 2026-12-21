import ColdStartV13.VisitGeneralGainShape
import ColdStartV13.VisitPhysicalSpectralPrice
import ColdStartV13.VisitInterpolatedMomentumPrice
namespace ColdStartV13.VisitGeneralGainPrice
open ColdStartV13.VisitGeneralGainClock ColdStartV13.VisitGeneralGainMatrix ColdStartV13.VisitGeneralGainShape
open ColdStartV13.VisitGeneralGainObservation ColdStartV13.VisitGainFamilyObservation ColdStartV13.VisitGainFamilyPotential
open ColdStartV13.VisitMomentumFibreConsumer ColdStartV13.VisitMomentumFibrePair ColdStartV13.VisitGaussianHessianL1
open ColdStartV13.VisitMomentumForm ColdStartV13.VisitMomentumPair
open ColdStartV13.GibbsCurvature (gibbs)
open Real MeasureTheory ProbabilityTheory Set Filter Finset InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPhysicalMomentumMatrix ColdStartV13.VisitPhysicalMomentumLower
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitMomentumPair ColdStartV13.VisitMomentumObservationPair
open ColdStartV13.VisitMomentumLocalConsumer ColdStartV13.VisitMomentumSemigroup
open ColdStartV13.VisitClockPriceIntegral ColdStartV13.VisitClockPayoffFubini ColdStartV13.VisitClockMatrixTest
open ColdStartV13.VisitPhysicalRidgeEnergy ColdStartV13.VisitSpectralClockBudget ColdStartV13.VisitSpectralEvent
open ColdStartV13.VisitMatrixTraceBudget ColdStartV13.VisitMatrixPosterior
open ColdStartV13.VisitMatrixCoordinates ColdStartV13.VisitRegularizedKlein ColdStartV13.VisitMatrixEntropyEndpoints
open ColdStartV13.OUIntegratedMark ColdStartV13.OUGradientBudget ColdStartV13.HeatMarkCoupling
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))
local notation "Ops" I:max => ((V I) →L[ℝ] V I)
local notation "Ω" => (V I×V I)×V I

open ColdStartV13.VisitPhysicalPayoffSupport


variable {g dg : ℝ→ℝ} {a v σ η : ℝ}
theorem q_integrable (μ : Measure (V I)) [IsProbabilityMeasure μ] {r : ℝ} (hn : 0<1-r^2) (i j : I) :
    Integrable (qEntry (gainPotential μ r) i j) (gainLaw μ r) := by
  let W := gainPotential μ r
  let e := EuclideanSpace.basisFun I ℝ
  have hg := (gaussian_relative_hessian_L1 (VisitGainFamilyPotential.gainPrior μ r) hn (e i) (e j)
    (e.orthonormal.norm_eq_one i) (e.orthonormal.norm_eq_one j)).1
  rw [gainLaw_eq_heatLaw]
  refine hg.congr (ae_of_all _ fun x => ?_)
  have hb (i : I) : e i=GaussianSobolev.basisDir i := EuclideanSpace.basisFun_apply I ℝ i
  have hδ := orthonormal_iff_ite.mp e.orthonormal i j
  change ⟪e i,e j⟫-fderiv ℝ (fderiv ℝ W) x (e i) (e j)=qEntry W i j x
  rw [qEntry_hessian_coords W (gainPotential_contDiff μ hn),hδ,hb,hb]

set_option maxHeartbeats 650000 in
theorem point (μ : Measure (V I)) [IsProbabilityMeasure μ]
    (C : Chart g dg a v σ η) {p : ℝ} (hp : p∈Icc a (a+1))
    (f : V I→Mat I) (hf : StronglyMeasurable f) {M : ℝ} (hF : ∀x,‖f x‖≤M)
    (hPSD : ∀x,isPSDContraction (f x)) {ε : ℝ} (hε : 0<ε)
    (hE : regularizedOUintegrand (gainLaw μ (g v)) f ε (time g v p) ≠ ⊤) :
    payoff μ f g v p ≤ meanTrace (gainLaw μ (g v)) f+
      (1/2)*(regularizedOUintegrand (gainLaw μ (g v)) f ε (time g v p)).toReal+ε*(dimension I*(1+v/η)) := by
  let ν := gainLaw μ (g v)
  let νlow := gainLaw μ (g p)
  let W := gainPotential μ (g p)
  let : IsProbabilityMeasure ν := probability μ _
  let : IsProbabilityMeasure νlow := probability μ _
  have hp' : p∈Icc a v := ⟨hp.1,hp.2.trans C.gap.le⟩
  have hvv : v∈Icc a v := ⟨hp'.1.trans hp'.2,le_rfl⟩
  obtain ⟨hn,hi,hv⟩ := C.bounds hp'
  have hg1 := (C.bounds hvv).1
  have ht := (attenuation C.toWindow hp).1
  have hW := gainPotential_contDiff μ hn
  obtain ⟨hZ,hG⟩ := gainPotential_eq_gibbs μ hn
  have hQ := q_integrable μ hn
  have hMap : νlow=(ν.prod (stdGaussian (V I))).map (observedPair (time g v p)) :=
    (observed μ C.toWindow hp (by nlinarith [sq_nonneg (g v-1)])).symm
  have hLow (x z : V I) : -(v/η)*‖z‖^2≤⟪z,toOperator (qCoordinates W x) z⟫ := by
    rw [q_uses_actual_hessian W hW]
    exact gainPotential_relative_lower μ hn (by linarith) x z
  have hP := true_observation_pairings ν νlow W hW hQ ht hMap f hf hF hPSD
  have hA := actual_fibre_momentum_payoff ν νlow W hW hZ hG hQ hLow ht hMap f hf hF hPSD hε hE
  unfold payoff observer
  rw [hP.1]
  exact hA.trans_eq (by rw [hP.2]; dsimp only [dimension,ν]; ring)

omit [DecidableEq I] in
theorem energy_measurable (μ : Measure (V I)) [IsProbabilityMeasure μ] (C : Chart g dg a v σ η)
    (f : V I→Mat I) (hf : StronglyMeasurable f) {M : ℝ} (hF : ∀x,‖f x‖≤M)
    (hPSD : ∀x,isPSDContraction (f x)) {ε : ℝ} (hε : 0<ε) :
    AEMeasurable (fun p => regularizedOUintegrand μ f ε (time g v p)) (volume.restrict (Icc a (a+1))) := by
  let s := time g v (a+1)
  have h1 : a+1∈Icc a (a+1) := ⟨by linarith, le_rfl⟩
  have hs := (attenuation C.toWindow h1).1
  have hMT : Measurable (time g v) := measurable_const.sub (Real.measurable_log.comp C.measurable)
  have hM := (clamped_ridge_energy_measurable μ f hf hF hPSD hε hs).comp hMT
  refine hM.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
  change regularizedOUintegrand μ f ε (max (time g v p) s)=_
  rw [max_eq_left (by
    unfold s time
    exact sub_le_sub_left ((log_strictMono C.toWindow).monotoneOn
      (show p∈Icc a v from ⟨hp.1,hp.2.trans C.gap.le⟩) ⟨h1.1,C.gap.le⟩ hp.2) _)]

theorem payoff_integrable (μ : Measure (V I)) [IsProbabilityMeasure μ]
    (C : Chart g dg a v σ η) (f : V I→Mat I) (hf : StronglyMeasurable f) {M : ℝ} (hF : ∀x,‖f x‖≤M) :
    IntegrableOn (payoff μ f g v) (Icc a (a+1)) := by
  let ν := gainLaw μ (g v)
  let : IsProbabilityMeasure ν := probability μ _
  let χ := fun _ : ℝ => (1:ℝ)
  have hI := kernel_integrable μ (χ:=χ) measurable_const (fun _ => ⟨zero_le_one,le_rfl⟩) C
  let B := fun x => markFunctional (f x)
  have hb : StronglyMeasurable B := markFunctional_continuous.comp_stronglyMeasurable hf
  have hc (x : V I) : ‖B x‖≤(Fintype.card I:ℝ)^2*M :=
    (markFunctional_norm (f x)).trans (mul_le_mul_of_nonneg_left (hF x) (sq_nonneg _))
  refine ((upperAverage_payoff _ ν _ _ hI B hb hc).1).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
  unfold payoff
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change markFunctional (f z.1) ((1:ℝ) • VisitGaussianFibreClock.fibreQ μ g (noiseStd g) (p,observer g v (p,z)))=_
    rw [one_smul,matrix_eq μ (C.bounds (show p∈Icc a v from ⟨hp.1,hp.2.trans C.gap.le⟩)).1,markFunctional_apply]
    rfl

set_option maxHeartbeats 400000 in
theorem price (μ : Measure (V I)) [IsProbabilityMeasure μ] (C : Chart g dg a v σ η)
    {χ : ℝ→ℝ} (hχ : Measurable χ) (hB : ∀p,0≤χ p ∧ χ p≤1)
    {f : V I→Mat I} (hf : StronglyMeasurable f) {M : ℝ} (hF : ∀x,‖f x‖≤M)
    (hPSD : ∀x,isPSDContraction (f x)) (hd : 0<dimension I) (hm : 0<meanTrace (gainLaw μ (g v)) f) :
    let m := meanTrace (gainLaw μ (g v)) f
    (∫p in Icc a (a+1),χ p*payoff μ f g v p)≤m+(v^2/(2*σ))*m*log (dimension I/m) := by
  intro m
  let ν := gainLaw μ (g v)
  let ρ := (volume : Measure ℝ).restrict (Icc a (a+1))
  let d := dimension I
  let : IsProbabilityMeasure ν := probability μ _
  let : IsFiniteMeasure ρ := by unfold ρ; infer_instance
  have hρ : ρ.real univ≤1 := by rw [Measure.real_def,show ρ=volume.restrict (Icc a (a+1)) from rfl,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc,show a+1-a=1 by ring]; simp
  let r := fun e p => regularizedOUintegrand ν f e (time g v p)
  let K := fun e => (v^2/σ)*(ridgeUpper d m e-ridgeLower d m e)
  have hσ := C.rate
  have hη := C.positiveNoise
  have hv : 0≤v := by linarith [C.start,C.gap]
  have hNarrow (e : ℝ) (he : 0<e) : 0≤ridgeUpper d m e-ridgeLower d m e := by
    obtain ⟨hL,hU⟩ := heat_entropy_exact_range ν f hf hF hPSD he hd (by norm_num : 0<(1:ℝ))
    exact sub_nonneg.mpr (hL.trans hU)
  have hN (e : ℝ) (he : 0<e) : 0≤K e := mul_nonneg (by positivity) (hNarrow e he)
  have hE (e : ℝ) (he : 0<e) : (∫⁻p,r e p ∂ρ)≤ENNReal.ofReal (K e) := by
    have hT := true_matrix_budget_endpoints ν f hf hF hPSD he hd
    have hClock := transfer C.toWindow (regularizedOUintegrand ν f e)
    unfold K
    rw [ENNReal.ofReal_mul (by positivity : 0≤v^2/σ)]
    exact hClock.trans (by gcongr; exact hT)
  have hPoint (e : ℝ) (he : 0<e) : ∀ᵐ p ∂ρ, r e p≠⊤ → payoff μ f g v p≤m+(1/2)*(r e p).toReal+e*(d*(1+v/η)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp hfin
    exact point μ C hp f hf hF hPSD he hfin
  have hLim : Tendsto K (𝓝 (0:ℝ)) (𝓝 ((v^2/σ)*(m*log (d/m)))) := (ridge_range_limit hd hm).const_mul _
  have hP := selected_payoff_unregularized ρ hρ (payoff_integrable μ C f hf hF) hχ hB hm.le
    (show 0≤d*(1+v/η) from mul_nonneg hd.le (by positivity)) hN hLim
    (fun e he => energy_measurable ν C f hf hF hPSD he) hE hPoint
  exact hP.trans_eq (by ring)
end
end ColdStartV13.VisitGeneralGainPrice
#print axioms ColdStartV13.VisitGeneralGainPrice.price
