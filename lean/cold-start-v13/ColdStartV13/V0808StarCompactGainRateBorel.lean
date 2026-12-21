import ColdStartV13.V0808StarCompactGainDerivative
import ColdStartV13.V0808BorelSpatialJets
import ColdStartV13.V0808MeasuredClockDerivative
import ColdStartV13.V0808MixedT4NativeDensityBorelCore
import ColdStartV13.StandardAxiomAudit

/-! Jointly measurable original gain rate in θ, sampled length and precision.
The extension is a single Haar integral of the observed density times the 
position/spare score pairing. It agrees with the physical original mean at every
point of the closed physical box; no law or charts are chosen measurably. -/
namespace ColdStartV13.V0808StarCompactGainRateBorel
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledRetainedColumn (Reduction Total)
open ClockScheduledHstarPrice (Data)
open VisitStackAuxiliaryFullLabels (M size not_spare)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryTreeRestriction (select)
open VisitCoefficientPhysicalPath (full mass)
open VisitSparePhysical (precisionGain)
open V0808UniformGainColumn (uniformRetained uniformDirection scaledReduction)
open V0808GainNativeTangents (normalization compactPath)
open V0808StarCompactGainInputs (allowed allowed_eq)
open V0808StarCompactGainDerivative (expected signedRate spatial_read spare_read)
open V0808GainStarPreshearPayoff (pos)
open VisitActualAngularMixed (Z)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitJointPhaseWhite (Joint)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitAmbientGainPDE (raw raw_jets)
open VisitNativeTranslatedReference (ref reference_density)
open VisitChartContinuity (obs)
open VisitNativePairAdjoints (dir)
open VisitFiniteSparePair (Xdir Sdir)
open VisitNativeTraceRead (peek atom peek_atom)
open VisitFullArrayChart (positive_C2_density_of_chart)
open V0808GainEndpointStarMaterial (StarMaterial)
open RelativeDeBruijn (densityLaw)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ComparisonMomentStep (beforeNoiseLaw)
open ComparisonPhysicalDraws (frozenImpulse)
open V0808CanonicalOldLikelihood (canonical)
open GibbsCurvature
open scoped BigOperators Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {p h d : ℕ}
local notation "X" => Space d
local notation "N" => (physicalCount p h+size p h)
local notation "A" => ArraySpace (M p h) d
local notation "S" => State d (M p h)
local notation "sp" => Fin.last N
local notation "T" => ℝ×(ℝ×ℝ)

def β (z : T) := precisionGain (max 10 z.2.2)
def coef (ζ : Reduction p (h+1)) (z : T) :=
  compactPath (h:=h) (max 10 z.2.2) (uniformRetained ζ z.2.1) z.1
def α (ζ : Reduction p (h+1)) (z : T) :=
  normalization (h:=h) (max 10 z.2.2) (uniformRetained ζ z.2.1) z.1

private theorem coeffs (ζ : Reduction p (h+1)) :
    (∀i,Measurable (fun z : T=>coef ζ z i)) ∧ Measurable (α ζ) := by
  let a := fun (z : T)=>uniformRetained ζ z.2.1 z.1
  have mB : Measurable β := by unfold β precisionGain; fun_prop
  have mw (i : Fin (Total p (h+1))) :
      Measurable (fun z : T=>uniformDirection ζ z.2.1 i) := by
    refine Fin.cases ?_ (fun k=>?_) i
    · exact measurable_const
    · refine Fin.addCases (fun l=>?_) (fun l=>?_) k
      · simpa only [uniformDirection,Fin.cases_succ,Fin.addCases_left] using
          (show Measurable (fun z : T=>z.2.1*ClockScheduledRetainedColumn.reduced p (h+1) ζ l) from
            measurable_snd.fst.mul_const _)
      · simpa only [uniformDirection,Fin.cases_succ,Fin.addCases_right] using
          (show Measurable (fun _ : T=>(0:ℝ)) from measurable_const)
  have ma (j : Fin (Total p (h+1))) : Measurable (fun z : T=>a z j) := by
    refine Fin.cases ?_ (fun i=>?_) j
    · exact measurable_snd.fst
    · exact measurable_fst.mul (mw i.succ)
  have mF (j : Fin (Total p (h+1)+1)) : Measurable (fun z : T=>full (β z) (a z) j) := by
    refine Fin.lastCases ?_ (fun i=>?_) j
    · simp only [full,Fin.lastCases_last,mass]
      exact ((mB.pow_const 2).sub (Finset.measurable_sum _ (fun i _=>(ma i).pow_const 2))).sqrt
    · simpa only [full,Fin.lastCases_castSucc] using ma i
  exact ⟨fun i=>(mF (select (p:=p) (h:=h) i)).div mB,(mF (select (p:=p) (h:=h) sp)).inv⟩

def mean (ζ : Reduction p (h+1)) (E : S≃S) (k : ℝ→Joint X→ℝ)
    (P : Measure X) (r : ℝ) (D : A→L[ℝ]X) (z : T) : ℝ :=
  let f := obs E (raw (k (max 10 z.2.2)) (coef ζ z))
  let L := fun y=>Real.log (f y/ref P r D y)
  ∫y,f y*(∑i : Fin d, dir L (Xdir N i) y*dir L (α ζ z • Sdir N i) y) ∂vol d (M p h)

theorem mean_meas (ζ : Reduction p (h+1)) (E : S≃S) (hE : ContDiff ℝ 3 E)
    (hI : ContDiff ℝ 3 E.symm) (k : ℝ→Joint X→ℝ) (hk : Measurable k.uncurry)
    (hK : ∀v,10≤v→ContDiff ℝ 2 (k v) ∧ ∀ y,0<k v y)
    (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r) (D : A→L[ℝ]X) :
    Measurable (mean ζ E k P r D) := by
  let m := vol d (M p h)
  let f := fun z : T=>obs E (raw (k (max 10 z.2.2)) (coef ζ z))
  let L := fun z (y : S)=>Real.log (f z y/ref P r D y)
  let : m.IsAddHaarMeasure := by unfold m vol; infer_instance
  obtain ⟨mc,ma⟩ := coeffs ζ
  have mf : Measurable f.uncurry :=
    V0808MixedT4NativeDensityBorelCore.obs_raw_meas E hI k hk ((coef ζ) ∘ Prod.fst)
      (fun i=>(mc i).comp measurable_fst) (fun z : T×S=>max 10 z.1.2.2)
      (measurable_const.max measurable_fst.snd.snd) Prod.snd measurable_snd
  have hR := (reference_density P hr D).2
  have mL : Measurable L.uncurry :=
    (mf.div (hR.1.continuous.measurable.comp measurable_snd)).log
  have dL (z : T) : Differentiable ℝ (L z) := by
    obtain ⟨hC,hP⟩ := hK (max 10 z.2.2) (le_max_left _ _)
    obtain ⟨hRaw,hpos⟩ := raw_jets _ hC hP (coef ζ z)
    have hj := (positive_C2_density_of_chart m E hE hI _ hRaw hpos).2
    exact ((hj.1.div hR.1 (fun y=>(hR.2 y).ne')).log
      (fun y=>(div_pos (hj.2 y) (hR.2 y)).ne')).differentiable (by norm_num)
  have dirs (w : S) : Measurable (fun z : T×S=>dir (L z.1) w z.2) :=
    V0808BorelSpatialJets.directional L mL dL w
  have row (i : Fin d) : Measurable (fun z : T×S=>
      dir (L z.1) (Xdir N i) z.2*dir (L z.1) (α ζ z.1 • Sdir N i) z.2) := by
    have mh := (dirs (Xdir N i)).mul ((ma.comp measurable_fst).mul (dirs (Sdir N i)))
    change Measurable (fun z : T×S=>dir (L z.1) (Xdir N i) z.2 *
      (α ζ z.1 * dir (L z.1) (Sdir N i) z.2)) at mh
    simpa only [dir,map_smul,smul_eq_mul] using mh
  have g : Measurable (fun z : T×S=>f z.1 z.2*
      ∑i : Fin d,dir (L z.1) (Xdir N i) z.2*dir (L z.1) (α ζ z.1 • Sdir N i) z.2) :=
    mf.mul (Finset.measurable_sum _ (fun i _=>row i))
  exact (g.stronglyMeasurable.integral_prod_right (ν:=m)).measurable

theorem mean_eq (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hg : 1≤p)
    (ζ : Reduction p (h+1)) {s v θ : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hv : 10≤v)
    (hθ : θ∈Icc (0:ℝ) 1)
    (E : S≃S) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hS : ∀y,peek sp (E y)=peek sp y) (hShift : ∀y z,E (y+atom sp z)=E y+atom sp z)
    (k : ℝ→Joint X→ℝ) (hk : ContDiff ℝ 2 (k v)) (hkP : ∀y,0<k v y)
    (hK : (momentumObservedLaw Λ (precisionGain v) (Real.sqrt (1-(precisionGain v)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k v))
    (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r) (D : A→L[ℝ]X)
    (hD : ∀ z,D (atom sp z).2=0) :
    mean ζ E k P r D (θ,(s,v))=expected Λ ζ s v E (k v) P r D θ := by
  let a := uniformRetained ζ s
  let c := compactPath (h:=h) v a θ
  let f := obs E (raw (k v) c)
  let L := fun y=>Real.log (f y/ref P r D y)
  let u := normalization (h:=h) v a θ
  let ν := observed Λ (scaledReduction ζ (allowed θ)) s v rfl E
  let m := vol d (M p h)
  let : m.IsAddHaarMeasure := by unfold m vol; infer_instance
  have hLaw : ν=densityLaw m f := by
    have hh := (V0808AuxUniformExactDensity.actual Λ hg ζ hs hv (allowed θ) E hE hI _ hk hkP hK).2.1
    simpa only [allowed_eq hθ] using hh
  have hraw := raw_jets _ hk hkP c
  have hf := (positive_C2_density_of_chart m E hE hI _ hraw.1 hraw.2).2
  have heq (y : S) :
      ⟪pos L y,(precisionGain v)⁻¹ • Z (k v) c E y⟫_ℝ=
      ∑i : Fin d,dir L (Xdir N i) y*dir L (u • Sdir N i) y := by
    rw [←spatial_read L y,←spare_read P hr D (k v) hk hkP c E hE hI hD hS hShift u
      (precisionGain v) (V0808StarCompactGainInputs.spare_product hg ζ hs hv hθ) y]
    exact VisitFiniteSparePair.pairing L u y
  unfold mean coef α
  simp only [max_eq_right hv]
  change (∫y,f y*(∑i : Fin d,dir L (Xdir N i) y*dir L (u • Sdir N i) y) ∂m)=
    ∫y,⟪pos L y,(precisionGain v)⁻¹ • Z (k v) c E y⟫_ℝ ∂ν
  have mF : Measurable f := hf.1.continuous.measurable
  have nF (y : S) : 0≤f y := (hf.2 y).le
  rw [hLaw,VisitNativeDensityIBP.integral_density m f
    (fun y=>⟪pos L y,(precisionGain v)⁻¹ • Z (k v) c E y⟫_ℝ) mF nF]
  exact integral_congr_ae (ae_of_all _ (fun y=>congrArg (fun z=>f y*z) (heq y).symm))

def domain : Set T := {z|z.1∈Ioo (0:ℝ) 1 ∧ z.2.1∈Icc (0:ℝ) (1/16) ∧ 10≤z.2.2}

private theorem domain_meas : MeasurableSet domain :=
  (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd.fst measurableSet_Icc).inter (measurable_snd.snd measurableSet_Ici))

/-- On the domain carrying the angle and original length/precision law, the actual
signed rate of the physical star is jointly measurable, with no joint-Borel premise. -/
theorem actual (C : Data d) (H : C.H=h+1) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (step : ℕ) (ζ : Reduction C.p (h+1))
    (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (hm : StarMaterial C H E c) (hX : ∀ y,(E y).1=y.1) :
    let Λ := phaseLaw C.frame h ξ history (step+1)
    letI := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (history step).1 (history step).2)
    let k := canonical P ℓ ξ
    let μ := gibbs (scaledPotential C.U C.a)
    let r := 1-(1/2:ℝ)^2
    let D := (lift (d:=d) c).adjoint
    Measurable (domain.indicator (fun z : T=>∫y,signedRate ζ z.2.1 z.2.2 z.1 E (k z.2.2) μ r D y
      ∂observed Λ (scaledReduction ζ (allowed z.1)) z.2.1 z.2.2 rfl E)) := by
  intro Λ ℓ P k μ r D
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
      C.hsc C.hU.continuous C.x₀ C.hmode))
  have hm' : StarMaterial C H E c := hm
  obtain ⟨E₀,hN,hc,he,hi,_⟩ := hm'
  obtain ⟨hE,hI,_,hS,hShift⟩ := VisitTerminalFullArrayPack.actual E₀ he hi
  rw [←hN] at hE hI hS hShift
  have hD (z : X) : D (atom (Fin.last (physicalCount C.p h+size C.p h)) z).2=0 := by
    change c=V0808GainStarPreshearPayoff.starCoeff C.p h at hc
    change (lift c).adjoint (atom (Fin.last (physicalCount C.p h+size C.p h)) z).2=0
    rw [hc,V0808GainStarPreshearPayoff.adjoint,peek_atom,ite_eq_right (not_spare none),smul_zero]
  have hK := V0808CanonicalOldLikelihood.actual C.frame h hξ history step
  have mk : Measurable k.uncurry := hK.1
  have mJ : Measurable (mean ζ E k μ r D) := mean_meas ζ E hE hI k mk
    (fun p hp=>⟨(hK.2 p hp).1,(hK.2 p hp).2.1⟩) μ (by norm_num : 0<r) D
  apply V0808MeasuredClockDerivative.actual _ _ mJ domain domain_meas
  rintro ⟨θ,s,v⟩ ⟨ht,hs,hv⟩
  have hder := (V0808StarCompactGainDerivative.actual C H hξ history step ζ hs hv ht E c hm hI hX hS hShift).1
  apply hder.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact mean_eq Λ C.p1 ζ hs hv ⟨hu.1.le,hu.2.le⟩ E hE hI hS hShift k
    (hK.2 v hv).1 (hK.2 v hv).2.1 (hK.2 v hv).2.2 μ (by norm_num : 0<r) D hD

end
end ColdStartV13.V0808StarCompactGainRateBorel
#assert_standard_axioms ColdStartV13.V0808StarCompactGainRateBorel.mean_meas
#assert_standard_axioms ColdStartV13.V0808StarCompactGainRateBorel.mean_eq
#assert_standard_axioms ColdStartV13.V0808StarCompactGainRateBorel.actual
#print axioms ColdStartV13.V0808StarCompactGainRateBorel.actual
