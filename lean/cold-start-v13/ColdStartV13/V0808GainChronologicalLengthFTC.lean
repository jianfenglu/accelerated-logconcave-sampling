import ColdStartV13.V0808GainChronologicalLengthRate
import ColdStartV13.V0806NativeFixedLengthDensity
import ColdStartV13.V0808StarCompactGainClosed
import ColdStartV13.V0808StarCompactGainEnvelope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import ColdStartV13.StandardAxiomAudit

/-! Fixed-precision chronological sampled-length primitive. The only auxiliary
rescaling puts the physical interval [0,1/16] into the analytic [0,1] envelope;
the result and its derivative stay in the original sampled-length coordinate. -/
namespace ColdStartV13.V0808GainChronologicalLengthFTC
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open VisitArrayConditioning VisitNativeAncestralDensity VisitNativeTraceRead
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (M size not_spare)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryTreeRestriction (select select_spare coeff_support)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitCoefficientPhysicalPath (full mass retained)
open V0808UniformGainColumn (uniformRetained scaledReduction)
open V0808GainNativeTangents (compactPath normalization)
open V0808StarCompactGainInputs (allowed allowed_eq)
open V0808StarCompactGainDerivative (spatial_read spare_read)
open V0808StarCompactGainClosed (iso_of_radius)
open V0808GainChronologicalLengthRate (expected fullRate)
open private radius coefficients spare_product from ColdStartV13.V0808GainChronologicalLengthRate
open V0808GainStarPreshearPayoff (pos)
open VisitSparePhysical (precisionGain)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open VisitMovingGainScore (readL)
open VisitAmbientGainPDE (raw raw_jets)
open VisitChartContinuity (obs)
open VisitNativeTranslatedReference (ref)
open VisitJointPhaseWhite (Joint)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitComplementDensity (pairDensity stdDensity)
open VisitDensityRatioCalculus (RatioTwo std_ratio_two)
open VisitTestedScorePrice (reference_ratio)
open VisitStackPriceCalculus (Priced)
open VisitStackThirdCalculus (PricedThird)
open VisitJetPolyPrice (Jet)
open VisitNativePairAdjoints (dir)
open VisitFiniteSparePair (Xdir Sdir)
open VisitActualAngularMixed (Z)
open RelativeDeBruijn (densityLaw)
open ExponentialSquareMoment (HasMoment)
open V0808GainEndpointStarMaterial (StarMaterial)
open GibbsCurvature
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ComparisonMomentStep (beforeNoiseLaw)
open ComparisonPhysicalDraws (frozenImpulse)
open V0808CanonicalOldLikelihood (canonical)
open scoped BigOperators ContDiff Topology RealInnerProductSpace
noncomputable section
variable {p h d : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (M p h) d
local notation "S" => State d (M p h)
local notation "N" => (physicalCount p h+size p h)
local notation "sp" => Fin.last N
local notation "I" => Set.Icc (0:ℝ) 1
local notation "J₀" => Set.Icc (0:ℝ) (1/16)
set_option maxHeartbeats 2500000


private theorem scale_mem {u : ℝ} (hu : u∈I) : u/16∈J₀ :=
  ⟨by linarith [hu.1],by linarith [hu.2]⟩

private theorem unscale_mem {s : ℝ} (hs : s∈J₀) : 16*s∈I :=
  ⟨by linarith [hs.1],by linarith [hs.2]⟩

private theorem reduced_one (ζ : Reduction p (h+1)) :
    scaledReduction ζ (⟨1,zero_le_one,le_rfl⟩ : I)=ζ := by
  funext i
  apply Subtype.ext
  exact one_mul _

private theorem uniform_one (ζ : Reduction p (h+1)) (s : ℝ) :
    uniformRetained ζ s 1=retained p (h+1) ζ s := by
  have h := V0808UniformGainColumn.literal ζ s (⟨1,zero_le_one,le_rfl⟩ : I)
  rw [reduced_one] at h
  exact h

theorem analytic (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hΛ : HasMoment Λ)
    (hg : 1≤p) (ζ : Reduction p (h+1)) {v : ℝ} (hv : 10≤v)
    (k f : Joint X→ℝ) (hkF : k=fun x=>f x/stdDensity x)
    (hf : RatioTwo f) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x) (hKJ : Jet (fderiv ℝ (Real.log ∘ k)))
    (hK : (momentumObservedLaw Λ (precisionGain v) (Real.sqrt (1-(precisionGain v)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k)
    {B b₀ : ℝ} (hB : 0<B) (hb₀ : 0<b₀) (hTail : ∀x,f x≤B*Real.exp (-b₀*‖x‖^2))
    (E : S≃S) (hE : PricedThird E) (hEI : Priced E.symm) (hI : ContDiff ℝ 3 E.symm)
    (hS : ∀y,peek sp (E y)=peek sp y) (hShift : ∀y z,E (y+atom sp z)=E y+atom sp z)
    (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r) (D : A→L[ℝ]X)
    (hD : ∀z,D (atom sp z).2=0) :
    let F := expected Λ ζ v E k P r D
    ContinuousOn F J₀ ∧ ∀s∈J₀,IntervalIntegrable (deriv F) volume 0 s := by
  intro F₀
  let a := fun t : ℝ=>retained p (h+1) ζ (t/16)
  let β := precisionGain v
  let c := compactPath (h:=h) v a
  let α := normalization (h:=h) v a
  let U := fun (i : Fin d) (_ : ℝ)=>Xdir (d:=d) N i
  let V := fun (i : Fin d) t=>α t • Sdir (d:=d) N i
  let m := vol d (M p h)
  let g := pairDensity (E:=A) (stdDensity (E:=X))
  let q := ref P r D
  let Q := fun t=>readL (d:=d) (c t)
  let μ := fun t=>(densityLaw m (raw k (c t))).map E
  let ρ := fun t=>observed Λ ζ (t/16) v rfl E
  let f₀ := fun t=>obs E (raw k (c t))
  let L := fun t y=>Real.log (f₀ t y/q y)
  let F := fun (i : Fin d) t y=>dir (L t) (U i t) y*dir (L t) (V i t) y
  let : m.IsAddHaarMeasure := by unfold m vol; infer_instance
  have hA (i : Fin (Total p (h+1))) : Continuous (fun t=>a t i) := by
    change Continuous (fun t : ℝ=>(t/16)*ClockScheduledRetainedColumn.bare p (h+1) ζ i)
    exact (continuous_id.div_const _).mul continuous_const
  have hMass : Continuous (fun t=>mass (a t)) := by
    change Continuous (fun t=>∑i,(a t i)^2)
    exact continuous_finsetSum _ (fun i _=>(hA i).pow 2)
  have hIso (t : ℝ) (ht : mass (a t)≤β^2) :
      (lift (d:=d) (c t)).adjoint.comp (lift (c t))=ContinuousLinearMap.id ℝ X := by
    change mass (retained p (h+1) ζ (t/16))≤β^2 at ht
    rw [←uniform_one ζ (t/16)] at ht
    have hc : c t=compactPath (h:=h) v (uniformRetained ζ (t/16)) 1 := by
      unfold c compactPath a
      rw [uniform_one]
    rw [hc]
    exact iso_of_radius ζ (t/16) v 1 hv ht
  have hgR : RatioTwo g :=
    ((std_ratio_two (E:=X)).comp_linear (fst ℝ X A)).prod
      ((std_ratio_two (E:=A)).comp_linear (snd ℝ X A))
  have hRef : RatioTwo q := reference_ratio P hr D
  obtain ⟨K,k₀,hK₀,hk₀,hTop⟩ := VisitUniformGainTail.uniform_tail (E:=A) f hB hb₀ hTail
  let J := fun (i : Fin d) t=>∫y,F i t y ∂μ t
  have hR (t : ℝ) (ht : t∈I) : mass (a t)<β^2 := sub_pos.mp (radius hg ζ (scale_mem ht) hv)
  have hEnv (θ : ℝ) (hθ : θ∈I) :
      ∀ᶠ t in 𝓝 θ,∀x,g x*k (Q t x)≤K*Real.exp (-k₀*‖x‖^2) := by
    have hNear : ∀ᶠ t in 𝓝 θ,mass (a t)<β^2 := hMass.continuousAt (Iio_mem_nhds (hR θ hθ))
    exact hNear.mono (fun t ht x=>by rw [hkF]; exact hTop (lift (c t)) (hIso t ht.le) x)
  have hsmooth (t : ℝ) (ht : t∈I) : ContDiffAt ℝ 1 (α) t ∧ ContDiffAt ℝ 1 Q t := by
    have hlin : ContDiffAt ℝ 1 (fun t : ℝ=>t/16) t := (contDiffAt_id.div contDiffAt_const (by norm_num))
    obtain ⟨hα,hQ⟩ := coefficients (d:=d) hg ζ (scale_mem ht) hv
    let a₀ := retained p (h+1) ζ
    let α₀ := normalization (h:=h) v a₀
    let Q₀ := fun s : ℝ=>readL (d:=d) (compactPath (h:=h) v a₀ s)
    have hα₁ : ContDiffAt ℝ 1 α₀ (t/16) := hα.of_le (by norm_num)
    have hQ₁ : ContDiffAt ℝ 1 Q₀ (t/16) := hQ.of_le (by norm_num)
    have hαt : ContDiffAt ℝ 1 (α₀ ∘ (fun s : ℝ=>s/16)) t := hα₁.comp t hlin
    have hQt : ContDiffAt ℝ 1 (Q₀ ∘ (fun s : ℝ=>s/16)) t := hQ₁.comp t hlin
    exact ⟨hαt,hQt⟩
  have hEach (i : Fin d) : (∀t∈I,DifferentiableAt ℝ (J i) t) ∧
      ∃ b : ℝ,∀t∈I,‖deriv (J i) t‖≤b :=
    V0808StarCompactGainEnvelope.actual m E hE hEI hI g q hgR hRef k hk hkP hKJ Q (U i) (V i)
      (fun t ht=>(hsmooth t ht).2) (fun _ _=>contDiffAt_const)
      (fun t ht=>(hsmooth t ht).1.smul contDiffAt_const) hK₀.le hk₀ hEnv
  have hEq (t : ℝ) (ht : t∈I) : F₀ (t/16)=∑i,J i t := by
    have hfθ : RatioTwo (raw k (c t)) := by
      rw [hkF]
      exact V0808StarCompactGainInputs.raw_ratio f hf (c t) (hIso t (hR t ht).le)
    have hmθ : HasMoment (densityLaw m (raw k (c t))) :=
      V0808StarCompactGainInputs.raw_moment Λ hΛ k hk hkP (c t) (hIso t (hR t ht).le) β hK
    have hInt (i : Fin d) : Integrable (F i t) (μ t) :=
      VisitObservedPairIntegrable.score_pair m E hE hEI hI _ q hfθ hRef hmθ (U i t) (V i t)
    have hρ : ρ t=densityLaw m (f₀ t) := by
      have hc : c t=VisitStackAuxiliaryFixedLengthColumn.column ζ (t/16) v :=
        (V0808GainNativeTangents.physical (h:=h) hg ζ (scale_mem ht) hv).2.1
      change observed Λ ζ (t/16) v rfl E=densityLaw m (obs E (raw k (c t)))
      rw [hc]
      exact (V0806NativeFixedLengthDensity.actual (h:=h) Λ hg ζ rfl
        (scale_mem ht) hv k hk hkP hK E hE.smooth hI).1
    obtain ⟨hRaw,hPos⟩ := raw_jets k hk hkP (c t)
    have hPush : μ t=densityLaw m (f₀ t) :=
      (VisitFullArrayChart.positive_C2_density_of_chart m E hE.smooth hI _ hRaw hPos).1
    have hμρ : μ t=ρ t := hPush.trans hρ.symm
    change (∫y,⟪pos (L t) y,β⁻¹ • Z k (c t) E y⟫_ℝ ∂ρ t)=∑i,∫y,F i t y ∂μ t
    rw [←hμρ,←integral_finsetSum _ (fun i _=>hInt i)]
    apply integral_congr_ae
    refine ae_of_all _ fun y=>?_
    change ⟪pos (L t) y,β⁻¹ • Z k (c t) E y⟫_ℝ=∑i,F i t y
    rw [←spatial_read (L t) y,←spare_read P hr D k hk hkP (c t) E hE.smooth hI hD hS hShift
      (α t) β (spare_product hg ζ (scale_mem ht) hv) y]
    exact VisitFiniteSparePair.pairing (L t) (α t) y
  have he (s : ℝ) (hs : s∈J₀) : F₀ s=∑i,J i (16*s) := by
    have h := hEq (16*s) (unscale_mem hs)
    rw [show (16*s)/16=s by ring] at h
    exact h
  refine ⟨?_,?_⟩
  · have hC : ContinuousOn (fun s : ℝ=>∑i,J i (16*s)) J₀ := by
      refine continuousOn_finsetSum _ (fun i _ s hs=>?_ )
      exact ((((hEach i).1 (16*s) (unscale_mem hs)).continuousAt).comp
        (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
    exact hC.congr he
  · choose b hb using fun i=>(hEach i).2
    intro s hs
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1]
    have hC : IntegrableOn (fun _ : ℝ=>16*∑i,b i) (Ioo (0:ℝ) s) volume :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    apply hC.mono' (measurable_deriv _).aestronglyMeasurable
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro t ht
    have ht' : t∈J₀ := ⟨ht.1.le,ht.2.le.trans hs.2⟩
    have hN : F₀ =ᶠ[𝓝 t] (fun u=>∑i,J i (16*u)) :=
      Filter.Eventually.mono (Ioo_mem_nhds ht.1 ht.2)
        (fun u hu=>he u ⟨hu.1.le,hu.2.le.trans hs.2⟩)
    have hDsum : HasDerivAt (fun u=>∑i,J i (16*u)) (∑i,deriv (J i) (16*t)*16) t :=
      HasDerivAt.fun_sum (fun i _=>((hEach i).1 (16*t) (unscale_mem ht')).hasDerivAt.comp t
        (by simpa only [mul_one] using (hasDerivAt_id' t).const_mul (16:ℝ)))
    rw [(hDsum.congr_of_eventuallyEq hN).deriv,←Finset.sum_mul]
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : 0≤(16:ℝ)),mul_comm (‖∑i,deriv (J i) (16*t)‖) 16]
    exact mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _=>hb i (16*t) (unscale_mem ht')))) (by norm_num)

theorem actual (C : Data d) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (step : ℕ) (ζ : Reduction C.p (h+1))
    {v r : ℝ} (hv : 10≤v)
    (hr : 0<r) (E : State d (M C.p h)≃State d (M C.p h))
    (hE : PricedThird E) (hEI : Priced E.symm) (hI : ContDiff ℝ 3 E.symm)
    (hX : ∀y,(E y).1=y.1)
    (hS : ∀y,peek (Fin.last (physicalCount C.p h+size C.p h)) (E y)=
      peek (Fin.last (physicalCount C.p h+size C.p h)) y)
    (hShift : ∀y z,E (y+atom (Fin.last (physicalCount C.p h+size C.p h)) z)=
      E y+atom (Fin.last (physicalCount C.p h+size C.p h)) z)
    (D : ArraySpace (M C.p h) d→L[ℝ]X)
    (hD : ∀z,D (atom (Fin.last (physicalCount C.p h+size C.p h)) z).2=0) :
    let Λ := phaseLaw C.frame h ξ history (step+1)
    letI := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (history step).1 (history step).2)
    let k := canonical P ℓ ξ v
    let μ := V0808PaidGainHessian.prior C
    let F := expected Λ ζ v E k μ r D
    let rate := fun s=>∫ y,fullRate ζ v s E k μ r D y ∂observed Λ ζ s v rfl E
    ContinuousOn F J₀ ∧ ∀s∈J₀,IntervalIntegrable rate volume 0 s ∧
      F s-F 0=(∫u in (0:ℝ)..s,rate u) := by
  intro Λ ℓ P k μ F rate
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  let : IsProbabilityMeasure μ := V0808PaidGainHessian.prior_probability C
  obtain ⟨f,hEq,hf,hLaw,hk,hkp,hkJ,B,b₀,hB,hb₀,hTop⟩ :=
    V0808StarCompactGainInputs.phase C.frame h hξ history step hv
  obtain ⟨hCont,hInt⟩ : ContinuousOn F J₀ ∧ ∀s∈J₀,IntervalIntegrable (deriv F) volume 0 s :=
    analytic Λ (phaseLaw_hasMoment C.frame h ξ history (step+1)).2 C.p1 ζ hv
      k f hEq hf hk hkp hkJ hLaw hB hb₀ hTop E hE hEI hI hS hShift μ hr D hD
  have hd (s : ℝ) (hs : s∈Ioo (0:ℝ) (1/16)) : HasDerivAt F (rate s) s :=
    (V0808GainChronologicalLengthRate.actual C hξ history step ζ hv hs hr E hE hEI hI hX hS hShift D hD).1
  refine ⟨hCont,fun s hs=>?_⟩
  have hi := hInt s hs
  have hRate : IntervalIntegrable rate volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1] at hi ⊢
    exact (integrableOn_congr_fun (fun t ht=>(hd t ⟨ht.1,ht.2.trans_le hs.2⟩).deriv) measurableSet_Ioo).mp hi
  exact ⟨hRate,(intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    (hCont.mono (fun _ hu=>⟨hu.1,hu.2.trans hs.2⟩))
    (fun t ht=>hd t ⟨ht.1,ht.2.trans_le hs.2⟩) hRate).symm⟩

end
end ColdStartV13.V0808GainChronologicalLengthFTC
#assert_standard_axioms ColdStartV13.V0808GainChronologicalLengthFTC.analytic
#assert_standard_axioms ColdStartV13.V0808GainChronologicalLengthFTC.actual
#print axioms ColdStartV13.V0808GainChronologicalLengthFTC.actual
