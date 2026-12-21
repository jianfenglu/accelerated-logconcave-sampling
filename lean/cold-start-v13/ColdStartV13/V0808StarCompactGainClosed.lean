import ColdStartV13.V0808StarCompactGainDerivative
import ColdStartV13.VisitChartGainPairDCT
import ColdStartV13.StandardAxiomAudit

/-! Continuity of the original full-tree gain pairing on the closed auxiliary
gain interval. The analytic extension preserves the same compact normalized
column on both sides of either endpoint; no off-interval physical law is used. -/
namespace ColdStartV13.V0808StarCompactGainClosed
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open VisitArrayConditioning VisitNativeAncestralDensity VisitNativeTraceRead
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (M size not_spare)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryTreeRestriction (select select_spare coeff_support)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitCoefficientPhysicalPath (full mass fixed_norm)
open V0808UniformGainColumn (uniformRetained scaledReduction)
open V0808GainNativeTangents (compactPath normalization)
open V0808StarCompactGainInputs (allowed allowed_eq)
open V0808StarCompactGainDerivative (expected spatial_read spare_read)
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

private theorem affine (ζ : Reduction p (h+1)) (s u : ℝ) (i : Fin (Total p (h+1))) :
    uniformRetained ζ s u i=
      uniformRetained ζ s 0 i+u*(uniformRetained ζ s 1 i-uniformRetained ζ s 0 i) := by
  refine Fin.cases ?_ (fun k=>?_) i
  · simp only [uniformRetained,Fin.cases_zero,sub_self,mul_zero,add_zero]
  · simp only [uniformRetained,Fin.cases_succ,zero_mul,one_mul,sub_zero,zero_add]

/-- The same kept coordinates remain isometric on the analytic extension,
as soon as the physical spare mass is nonnegative. -/
theorem iso_of_radius (ζ : Reduction p (h+1)) (s v u : ℝ) (hv : 10≤v)
    (hr : mass (uniformRetained ζ s u)≤(precisionGain v)^2) :
    let c := compactPath (h:=h) v (uniformRetained ζ s) u
    (lift (d:=d) c).adjoint.comp (lift c)=ContinuousLinearMap.id ℝ X := by
  intro c
  let β := precisionGain v
  let a := uniformRetained ζ s
  let f := full β (a u)
  let σ := select (p:=p) (h:=h)
  let z₀ : I := ⟨0,by norm_num⟩
  let z₁ : I := ⟨1,by norm_num⟩
  have hZero (j : Fin (Total p (h+1)+1)) (hj : j∉Finset.univ.map σ) : f j=0 := by
    induction j using Fin.lastCases with
    | last =>
      exact False.elim (hj (Finset.mem_map.mpr ⟨sp,Finset.mem_univ _,select_spare⟩))
    | cast j =>
      have h0 := coeff_support (scaledReduction ζ z₀) s β j.castSucc hj
      have h1 := coeff_support (scaledReduction ζ z₁) s β j.castSucc hj
      rw [←V0808UniformGainColumn.literal ζ s z₀,full,Fin.lastCases_castSucc] at h0
      rw [←V0808UniformGainColumn.literal ζ s z₁,full,Fin.lastCases_castSucc] at h1
      change full β (a u) j.castSucc=0
      rw [full,Fin.lastCases_castSucc]
      rw [show a u j=a 0 j+u*(a 1 j-a 0 j) from affine ζ s u j]
      simp only [show a 0 j=0 from h0,show a 1 j=0 from h1,sub_self,mul_zero,add_zero]
  have hf : mass f=β^2 := fixed_norm β (a u) hr
  have hsum : (∑ i,(f (σ i))^2)=mass f := by
    calc
      _=∑ j ∈ Finset.univ.map σ,(f j)^2 := (Finset.sum_map _ _ _).symm
      _=_ := Finset.sum_subset (Finset.subset_univ _) (fun j _ hj=>by
        rw [hZero j hj,zero_pow (by decide : (2:ℕ)≠0)])
  apply lift_isometry
  change (∑ i, (f (σ i)/β)^2)=1
  simp only [div_pow,←Finset.sum_div,hsum,hf]
  have hβ : β≠0 := (precisionGain_bounds hv).1.ne'
  exact div_self (pow_ne_zero 2 hβ)

theorem closed (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hΛ : HasMoment Λ)
    (hg : 1≤p) (ζ : Reduction p (h+1)) {s v : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hv : 10≤v)
    (k f : Joint X→ℝ) (hkF : k=fun x=>f x/stdDensity x)
    (hf : RatioTwo f) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x) (hKJ : Jet (fderiv ℝ (Real.log ∘ k)))
    (hK : (momentumObservedLaw Λ (precisionGain v) (Real.sqrt (1-(precisionGain v)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k)
    {B b₀ : ℝ} (hB : 0<B) (hb₀ : 0<b₀) (hTail : ∀x,f x≤B*Real.exp (-b₀*‖x‖^2))
    (E : S≃S) (hE : PricedThird E) (hEI : Priced E.symm) (hI : ContDiff ℝ 3 E.symm)
    (hS : ∀y,peek sp (E y)=peek sp y) (hShift : ∀y z,E (y+atom sp z)=E y+atom sp z)
    (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r) (D : A→L[ℝ]X)
    (hD : ∀z,D (atom sp z).2=0) :
    ContinuousOn (expected Λ ζ s v E k P r D) I := by
  let a := uniformRetained ζ s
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
  let ρ := fun t=>observed Λ (scaledReduction ζ (allowed t)) s v rfl E
  let f₀ := fun t=>obs E (raw k (c t))
  let L := fun t y=>Real.log (f₀ t y/q y)
  let F := fun (i : Fin d) t y=>dir (L t) (U i t) y*dir (L t) (V i t) y
  let : m.IsAddHaarMeasure := by unfold m vol; infer_instance
  have hA (i : Fin (Total p (h+1))) : Continuous (fun t=>a t i) := by
    rw [show (fun t=>a t i)=(fun t=>a 0 i+t*(a 1 i-a 0 i)) from funext (fun t=>affine ζ s t i)]
    exact continuous_const.add (continuous_id.mul continuous_const)
  have hMass : Continuous (fun t=>mass (a t)) := by
    change Continuous (fun t=>∑ i,(a t i)^2)
    exact continuous_finsetSum _ (fun i _=>(hA i).pow 2)
  have hgR : RatioTwo g :=
    ((std_ratio_two (E:=X)).comp_linear (fst ℝ X A)).prod
      ((std_ratio_two (E:=A)).comp_linear (snd ℝ X A))
  have hRef : RatioTwo q := reference_ratio P hr D
  obtain ⟨K,k₀,hK₀,hk₀,hTop⟩ := VisitUniformGainTail.uniform_tail (E:=A) f hB hb₀ hTail
  have hEach (i : Fin d) : ContinuousOn (fun t=>∫ y,F i t y ∂μ t) I := by
    intro θ hθ
    have hR : mass (a θ)<β^2 := sub_pos.mp (V0808StarCompactGainInputs.radius hg ζ hs hv hθ)
    have hNear : ∀ᶠ t in 𝓝 θ,mass (a t)<β^2 := hMass.continuousAt (Iio_mem_nhds hR)
    have hEnv : ∀ᶠ t in 𝓝 θ,∀x,g x*k (Q t x)≤K*Real.exp (-k₀*‖x‖^2) :=
      hNear.mono (fun t ht x=>by
        rw [hkF]
        exact hTop (lift (c t)) (iso_of_radius ζ s v t hv ht.le) x)
    obtain ⟨_,hα,hQ⟩ := V0808StarCompactGainInputs.coefficients (d:=d) hg ζ hs hv hθ
    have hV : ContDiffAt ℝ 1 (V i) θ := (hα.of_le (by norm_num)).smul contDiffAt_const
    have hd := VisitChartGainPairDCT.differentiates m E hE hEI hI g q hgR hRef k hk hkP hKJ
      Q (U i) (V i) θ (hQ.of_le (by norm_num)) contDiffAt_const hV hK₀.le hk₀ hEnv
    exact hd.continuousAt.continuousWithinAt
  have hSum : ContinuousOn (fun t=>∑i,∫y,F i t y ∂μ t) I :=
    continuousOn_finsetSum _ (fun i _=>hEach i)
  apply hSum.congr
  intro θ hθ
  have hRad : mass (a θ)≤β^2 := (sub_pos.mp (V0808StarCompactGainInputs.radius hg ζ hs hv hθ)).le
  have hfθ : RatioTwo (raw k (c θ)) := by
    rw [hkF]
    exact V0808StarCompactGainInputs.raw_ratio f hf (c θ) (iso_of_radius ζ s v θ hv hRad)
  have hmθ : HasMoment (densityLaw m (raw k (c θ))) :=
    V0808StarCompactGainInputs.raw_moment Λ hΛ k hk hkP (c θ) (iso_of_radius ζ s v θ hv hRad) β hK
  have hInt (i : Fin d) : Integrable (F i θ) (μ θ) :=
    VisitObservedPairIntegrable.score_pair m E hE hEI hI _ q hfθ hRef hmθ (U i θ) (V i θ)
  have hρ : ρ θ=densityLaw m (f₀ θ) := by
    have h := (V0808AuxUniformExactDensity.actual Λ hg ζ hs hv (allowed θ) E hE.smooth hI k hk hkP hK).2.1
    simpa only [allowed_eq hθ] using h
  obtain ⟨hRaw,hPos⟩ := raw_jets k hk hkP (c θ)
  have hμρ : μ θ=ρ θ :=
    (VisitFullArrayChart.positive_C2_density_of_chart m E hE.smooth hI _ hRaw hPos).1.trans hρ.symm
  change (∫y,⟪pos (L θ) y,β⁻¹ • Z k (c θ) E y⟫_ℝ ∂ρ θ)=∑i,∫y,F i θ y ∂μ θ
  rw [←hμρ,←integral_finsetSum _ (fun i _=>hInt i)]
  apply integral_congr_ae
  refine ae_of_all _ fun y=>?_
  change ⟪pos (L θ) y,β⁻¹ • Z k (c θ) E y⟫_ℝ=∑i,F i θ y
  rw [←spatial_read (L θ) y,←spare_read P hr D k hk hkP (c θ) E hE.smooth hI hD hS hShift
    (α θ) β (V0808StarCompactGainInputs.spare_product hg ζ hs hv hθ) y]
  exact VisitFiniteSparePair.pairing (L θ) (α θ) y

/-- The scheduled old phase and exact chosen full-tree star, at every
physical length and finite precision. No domination or endpoint premise. -/
theorem actual (C : Data d) (H : C.H=h+1) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (step : ℕ) (ζ : Reduction C.p (h+1))
    {s v : ℝ} (hs : s∈Icc 0 (1/16)) (hv : 10≤v)
    (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (hm : StarMaterial C H E c) :
    let Λ := phaseLaw C.frame h ξ history (step+1)
    letI := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (history step).1 (history step).2)
    let k := canonical P ℓ ξ v
    let μ := gibbs (scaledPotential C.U C.a)
    let r := 1-(1/2:ℝ)^2
    let D := (lift (d:=d) c).adjoint
    ContinuousOn (expected Λ ζ s v E k μ r D) I := by
  intro Λ ℓ P k μ r D
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
      C.hsc C.hU.continuous C.x₀ C.hmode))
  obtain ⟨E₀,rfl,hc,hE,hI,hRows⟩ := hm
  obtain ⟨_,hi,_,hS,hShift⟩ := VisitTerminalFullArrayPack.actual E₀ hE hI
  have hEP := V0808GainEndpointPricedNative.actual C E₀
    (fun a b z=>⟨(hRows a b z).1,(hRows a b z).2.1,(hRows a b z).2.2.2⟩)
  obtain ⟨f,hEq,hf,hLaw,hk,hkp,hkJ,B,b₀,hB,hb₀,hTop⟩ :=
    V0808StarCompactGainInputs.phase C.frame h hξ history step hv
  have hD (z : X) : D (atom (Fin.last (physicalCount C.p h+size C.p h)) z).2=0 := by
    change c=V0808GainStarPreshearPayoff.starCoeff C.p h at hc
    change (lift c).adjoint (atom (Fin.last (physicalCount C.p h+size C.p h)) z).2=0
    rw [hc,V0808GainStarPreshearPayoff.adjoint,peek_atom,ite_eq_right (not_spare none),smul_zero]
  exact closed Λ (phaseLaw_hasMoment C.frame h ξ history (step+1)).2 C.p1 ζ hs hv
    k f hEq hf hk hkp hkJ hLaw hB hb₀ hTop _ hEP.1 hEP.2 hi hS hShift μ
    (by norm_num : 0<r) D hD

end
end ColdStartV13.V0808StarCompactGainClosed
#assert_standard_axioms ColdStartV13.V0808StarCompactGainClosed.iso_of_radius
#assert_standard_axioms ColdStartV13.V0808StarCompactGainClosed.closed
#assert_standard_axioms ColdStartV13.V0808StarCompactGainClosed.actual
#print axioms ColdStartV13.V0808StarCompactGainClosed.actual
