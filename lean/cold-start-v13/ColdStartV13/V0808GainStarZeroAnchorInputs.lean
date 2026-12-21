import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarZeroAnchor
import ColdStartV13.V0808GainEndpointPricedNative
import ColdStartV13.V0806InitialAllDensityJets
import ColdStartV13.VisitGainTimeCanonicalMomentumWindow
import ColdStartV13.VisitActualCanonicalPhaseLikelihood
import ColdStartV13.VisitNativeObservedMoment
import ColdStartV13.VisitMovingGainMoment
import ColdStartV13.VisitPostChartAbsoluteCompletion
import ColdStartV13.VisitActualCurvePositive

/-! These are analytic providers for the exact zero-reduction anchor.
No integrability at an artificial comparison law is used. -/
namespace ColdStartV13.V0808GainStarZeroAnchorInputs
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitRankOneGaussian (replaceProjection remainder)
open ColdStartV13.VisitObservedPhaseWhite (observeMomentum momentumObservedLaw)
open ColdStartV13.VisitSparePhysical (precisionGain)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitAmbientGainPDE (mid raw)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitGainNativeSpare (momentum)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitActualAngularMixed (Z)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.V0808GainStarPreshearPayoff (pos)
open ColdStartV13.V0808UniformGainColumn (scaledReduction)
open ColdStartV13.GibbsCurvature
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length length_pos baseLaw)
open ColdStartV13.ComparisonMomentStep (beforeNoiseLaw beforeNoiseLaw_probability)
open ColdStartV13.ComparisonPhysicalDraws (frozenImpulse frozenImpulse_lipschitz)
open ColdStartV13.VisitActualPhaseMomentumL2 (score)
open ColdStartV13.VisitInitialRawMarkDerivative (vec)
open ColdStartV13.VisitHardPolynomialInputs (Poly C1Poly c1poly_linear)
open ColdStartV13.V0808GainStarZeroAnchor (poly_pre)
open ColdStartV13.V0808GainStarZeroRootRead (markFun zeroScale)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryFullLabels (size)
open ColdStartV13.VisitActualCanonicalPhaseLikelihood (canonical)
open ColdStartV13.ExponentialSquareMoment (HasMoment map_lipschitz)
open ColdStartV13.ComparisonMomentStep (prod_hasMoment std_hasMoment)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808GainEndpointStarMaterial (StarMaterial)
open ColdStartV13.V0808GainLiteralRootBook (RootMaterial)
open ColdStartV13.VisitNativeTraceRead (peek)
open scoped Gradient RealInnerProductSpace
noncomputable section
variable {d p h : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (M p h) d
local notation "S" => State d (M p h)
local notation "K" => (X×X)×X
local notation "rootRow" => slot (p:=p) (h:=h) none
local notation "sp" => Fin.last (physicalCount p h+size p h)

/-- Exponential-square moments on the actual compact draw, separately
for each priced original chart. The compact complement is the exact
linear fill of the original momentum and independently drawn bank. -/
theorem observed_moment (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hΛ : HasMoment Λ)
    (hg : 1≤p) (ζ : Reduction p (h+1)) {s q : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (hq : 10≤q) (E : S≃S) (hE : Priced E) :
    HasMoment (observed Λ ζ s q rfl E) := by
  obtain ⟨_,_,hE⟩ := hE
  let β := precisionGain q
  let b := column ζ s q
  let I := lift (d:=d) b
  let σ := Real.sqrt (1-β^2)
  let U := X×X
  let P := fst ℝ U X
  let Q := snd ℝ U X
  let P₁ := fst ℝ X X
  let P₂ := snd ℝ X X
  let G : U×X→L[ℝ]U := (P₁.comp P).prod (β • P₂.comp P+σ • Q)
  have hMom : HasMoment (momentumObservedLaw Λ β σ) :=
    map_lipschitz G.lipschitzWith (prod_hasMoment hΛ std_hasMoment)
  -- Adapted from chewisinho/accelerated_log_concave_lean, GaussianChannel/TC1Reduction.lean
  -- (revision 784875a; Apache-2.0): prove mass one on the actual mapped law.
  let : IsProbabilityMeasure (momentumObservedLaw Λ β σ) := by
    have ho : Measurable (observeMomentum (E:=X) β σ) := by
      unfold observeMomentum
      fun_prop
    refine ⟨?_⟩
    change ((Λ.prod (stdGaussian X)).map (observeMomentum β σ)) Set.univ = 1
    rw [Measure.map_apply ho MeasurableSet.univ]
    simp
  let P₃ := fst ℝ U A
  let P₄ := snd ℝ U A
  let F : U×A→L[ℝ]S := (P₁.comp P₃).prod ((remainder I).comp P₄+I.comp (P₂.comp P₃))
  have hFill : V0808GainNativeSplitOrigin.Draw.fill I=F := by
    funext z
    exact Prod.ext rfl (VisitRankOneGaussian.replaceProjection_split I z.1.2 z.2)
  have hBase := V0808GainNativeSplitOrigin.Draw.actual Λ hg ζ rfl hs hq
  change observed Λ ζ s q rfl (id : S→S)=
    ((momentumObservedLaw Λ β σ).prod (stdGaussian A)).map (V0808GainNativeSplitOrigin.Draw.fill I) at hBase
  rw [hFill] at hBase
  have hRaw : HasMoment (observed Λ ζ s q rfl (id : S→S)) := by
    rw [hBase]
    exact map_lipschitz F.lipschitzWith (prod_hasMoment hMom std_hasMoment)
  have hEq : (observed Λ ζ s q rfl (id : S→S)).map E=observed Λ ζ s q rfl E := by
    change ((wide Λ ζ s q).map (take rfl)).map (E : S→S)=_
    exact Measure.map_map hE.lip.continuous.measurable (measurable_take (grid:=p) rfl)
  exact hEq ▸ map_lipschitz hE.lip hRaw

theorem star_priced (C : Data d) (H : C.H=h+1)
    (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (hm : StarMaterial C H E c) : Priced E ∧ Priced E.symm := by
  obtain ⟨E₀,rfl,_,_,_,hS⟩ := hm
  obtain ⟨hP,hPI⟩ := V0808GainEndpointPricedNative.actual C E₀
    (fun g₁ g₂ z=>⟨(hS g₁ g₂ z).1,(hS g₁ g₂ z).2.1,(hS g₁ g₂ z).2.2.2⟩)
  exact ⟨hP.price,hPI⟩

/-- Read the root chart while its indices remain general; specializing the
indices first makes dependent elimination fragile. -/
private theorem root_book_coords {μ : Measure X} {t ρ : ℝ} {f : X×X→X}
    {e : VisitTriangularTrace.Tape X 0 ≃ VisitTriangularTrace.Tape X 0}
    {J : Fin 1 → VisitTriangularTrace.Tape X 0 → ℝ}
    (hJ : VisitStackActualReferenceProduct.Book μ VisitStackScaleConjugacy.Radii.root
      (.root t f) ρ e J) : ∀ u : X×X, e u = (u.1,f u) := by
  cases hJ with
  | root _ _ _ _ hr _ _ => exact fun u => Prod.ext rfl (hr u)

/-- The kept equivalence is the very tape used to fit the selected root
material. It carries a genuine priced inverse, not an abstract lookup. -/
theorem root_priced (C : Data d) (E : State d (M C.p h)≃State d (M C.p h))
    (c : Fin (M C.p h)→ℝ) (hm : RootMaterial C E c (1/2)) :
    ∃ e : X×X≃X×X,
      (∀ x z,e (x,z)=(x,VisitRootMomentumInverse.initialMomentumAt C.frame C.p1 ((1,x),z))) ∧
      ContDiff ℝ 3 e.symm ∧ Priced e.symm ∧ Priced E ∧ Priced E.symm := by
  obtain ⟨f,e,rfl,_,_,hτ,hf,_,hBook⟩ := hm
  let a := slot (p:=C.p) (h:=h) none
  obtain ⟨J,hJ⟩ := hBook (Measure.dirac (0:X))
  have he (x z : X) : e (x,z)=(x,VisitRootMomentumInverse.initialMomentumAt C.frame C.p1 ((1,x),z)) := by
    have htape : ∀ u : X×X,e u=(u.1,f u) := root_book_coords hJ
    refine (htape (x,z)).trans (Prod.ext rfl ?_)
    change f (x,z)=VisitRootMomentumInverse.initialMomentumAt C.frame C.p1 ((1,x),z)
    rw [hf]
    simp only [VisitRootMomentumInverse.initialMomentumAt,show 2*(1/2:ℝ)=1 by norm_num]
  have hA : 90≤C.A := by have := C.hA; omega
  obtain ⟨g,hg,_,_,hI,_,hPI⟩ :=
    VisitRootMomentumInverse.actual_initial_momentum_diffeomorphism_three_third_price (depth:=h)
      hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode 1 (by constructor <;> norm_num)
  let G := VisitTriangularTrace.extend (Equiv.refl X) (id:X→X) g
  have hEq : e=G := by
    apply Equiv.ext
    intro y
    exact (he y.1 y.2).trans (Prod.ext rfl (hg y.1 y.2).symm)
  have hLift := V0806InitialAllDensityJets.chart_jets C a hτ e
    (fun x z=>by simpa only [show 2*(1/2:ℝ)=1 by norm_num] using he x z) 2
  refine ⟨e,he,?_,?_,VisitTerminalSameDensityTame.priced _ hLift.1,
    VisitTerminalSameDensityTame.priced _ hLift.2⟩
  · rw [hEq]
    exact contDiff_fst.prodMk hI
  · rw [hEq]
    exact (Priced.linear (fst ℝ X X)).pair hPI

/-- First polynomial jet of the original kept ζ=0 mark. Its norm and
first derivative are just the canonical normalized phase jet, composed
with the literal kept inverse and multiplied by its physical β. -/
theorem mark_canonical (P : Measure (X×X)) [IsProbabilityMeasure P]
    {ℓ ξ q : ℝ} (hℓ : 0<ℓ) (hξ : 0<ξ) (hq : 10≤q)
    (b : Fin (M p h)→ℝ) (e : X×X≃X×X)
    (he : ContDiff ℝ 3 e.symm) (hP : Priced e.symm) :
    C1Poly (markFun b (canonical P ℓ ξ q) e) := by
  let k := canonical P ℓ ξ q
  let β := precisionGain q
  let P₀ := fst ℝ (X×X) X
  let P₁ := fst ℝ X X
  let P₂ := snd ℝ X X
  let P₃ := snd ℝ (X×X) X
  let T : K→X×X := fun u => ((e.symm u.1).1,b rootRow • (e.symm u.1).2+b sp • u.2)
  have hc : ContDiff ℝ 1 (e.symm ∘ P₀) := (he.of_le (by norm_num)).comp P₀.contDiff
  have hT : ContDiff ℝ 1 T := (P₁.contDiff.comp hc).prodMk
    (((b rootRow • P₂).contDiff.comp hc).add ((b sp • P₃).contDiff))
  have hP₀ := hP.comp (Priced.linear P₀)
  have hTP : Priced T := ((Priced.linear P₁).comp hP₀).pair
    (((Priced.linear (b rootRow • P₂)).comp hP₀).add (Priced.linear (b sp • P₃)))
  obtain ⟨L,_,hTL⟩ := hTP
  obtain ⟨D,hD,hV⟩ := VisitGainTimeCanonicalMomentumWindow.actual P hℓ hξ hq (v:=q) 1
  obtain ⟨hVc,hVG⟩ := hV q ⟨le_rfl,le_rfl⟩
  change ContDiff ℝ 1 (vec k q) at hVc
  have hV₀ : Poly (vec k q) := ⟨D,le_trans (by norm_num) hD,7,fun z=>by
    simpa only [norm_iteratedFDeriv_zero] using hVG 0 (by decide) z⟩
  have hV₁ : Poly (fderiv ℝ (vec k q)) := ⟨D,le_trans (by norm_num) hD,7,fun z=>by
    simpa only [norm_iteratedFDeriv_one] using hVG 1 (by decide) z⟩
  have hβ : 0<β := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  let B := β • ContinuousLinearMap.id ℝ X
  have hMark : markFun b k e=fun u=>B (vec k q (T u)) := by
    funext u
    change (toDual ℝ X).symm (fderiv ℝ (fun t=>mid k ((e.symm u.1).1,t)) (T u).2)=
      β • (toDual ℝ X).symm (β⁻¹ • fderiv ℝ (fun t=>mid k ((e.symm u.1).1,t)) (T u).2)
    rw [←map_smul,smul_smul,mul_inv_cancel₀ hβ.ne',one_smul]
  rw [hMark]
  apply c1poly_linear B
  refine ⟨hVc.comp hT,poly_pre hV₀ hTL.lip,?_⟩
  obtain ⟨D',hD',n,hG⟩ := poly_pre hV₁ hTL.lip
  refine ⟨D'*(L:ℝ),by positivity,n,?_⟩
  intro x
  change ‖fderiv ℝ (vec k q ∘ T) x‖ ≤ (D'*(L:ℝ))*(1+‖x‖)^n
  rw [((hVc.differentiable_one (T x)).hasFDerivAt.comp x
    (hT.differentiable_one x).hasFDerivAt).fderiv]
  calc
    _ ≤ ‖fderiv ℝ (vec k q) (T x)‖*‖fderiv ℝ T x‖ := opNorm_comp_le _ _
    _ ≤ (D'*(1+‖x‖)^n)*(L:ℝ) := mul_le_mul (hG x)
        (norm_fderiv_le_of_lipschitz ℝ hTL.lip) (norm_nonneg _) (by positivity)
    _ = _ := by ring


/-- Exact original half-clock anchor on a positive scheduled history.
The two charts are the original selected ones. Their densities, score
growth, observed moments and kept inverse are all built by named
providers; there is no extra IBP, pairing or approximation hypothesis. -/
theorem canonical_anchor (C : Data d) (H : C.H=h+1)
    {ξ : ℝ} (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (step : ℕ) (ζ : Reduction C.p (h+1))
    {s q : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hq : 10≤q)
    (E₁ E₂ : State d (M C.p h)≃State d (M C.p h)) (c₁ c₂ : Fin (M C.p h)→ℝ)
    (hm₁ : StarMaterial C H E₁ c₁) (hm₂ : RootMaterial C E₂ c₂ (1/2))
    (hE₁ : ContDiff ℝ 3 E₁) (hI₁ : ContDiff ℝ 3 E₁.symm)
    (hE₂ : ContDiff ℝ 3 E₂) (hI₂ : ContDiff ℝ 3 E₂.symm)
    (hX₁ : ∀x,(E₁ x).1=x.1) (hX₂ : ∀x,(E₂ x).1=x.1)
    (hSp₁ : ∀x,peek (Fin.last (physicalCount C.p h+size C.p h)) (E₁ x)=
      peek (Fin.last (physicalCount C.p h+size C.p h)) x)
    (hSp₂ : ∀x,peek (Fin.last (physicalCount C.p h+size C.p h)) (E₂ x)=
      peek (Fin.last (physicalCount C.p h+size C.p h)) x) :
    let Λ := phaseLaw C.frame h ξ history (step+1)
    letI := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (history step).1 (history step).2)
    let k := canonical P ℓ ξ q
    let ζ₀ := scaledReduction ζ zeroScale
    let b := column ζ₀ s q
    let ν₁ := observed Λ ζ₀ s q rfl E₁
    let ν₂ := observed Λ ζ₀ s q rfl E₂
    let μ := gibbs (scaledPotential C.U C.a)
    let v := 1-(1/2:ℝ)^2
    let L₁ := fun x=>Real.log (obs E₁ (raw k b) x/ref μ v (lift c₁).adjoint x)
    let L₂ := fun x=>Real.log (obs E₂ (raw k b) x/ref μ v (lift c₂).adjoint x)
    let β := precisionGain q
    (∫ x,⟪pos L₁ x,β⁻¹ • Z k b E₁ x⟫_ℝ ∂ν₁)=∫ x,⟪pos L₂ x,β⁻¹ • Z k b E₂ x⟫_ℝ ∂ν₂ := by
  intro Λ ℓ P k ζ₀ b ν₁ ν₂ μ v L₁ L₂ β
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  let : IsProbabilityMeasure (phaseLaw C.frame h ξ history step) :=
    (phaseLaw_hasMoment C.frame h ξ history step).1
  obtain ⟨_,hLip⟩ := frozenImpulse_lipschitz C.frame h (history step).1 (history step).2
  let : IsProbabilityMeasure P := beforeNoiseLaw_probability _ _ ℓ hLip
  obtain ⟨p₁,i₁⟩ := star_priced C H E₁ c₁ hm₁
  obtain ⟨e,he,heC,heP,p₂,i₂⟩ := root_priced C E₂ c₂ hm₂
  have hD₁ := V0808GainNativeHaarOrigin.finite C.frame h hξ history step C.p1 ζ₀ rfl
    hs hq E₁ hE₁ hI₁ p₁ i₁
  have hD₂ := V0808GainNativeHaarOrigin.finite C.frame h hξ history step C.p1 ζ₀ rfl
    hs hq E₂ hE₂ hI₂ p₂ i₂
  have hΛ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).2
  have hM₁ := observed_moment Λ hΛ C.p1 ζ₀ hs hq E₁ p₁
  have hM₂ := observed_moment Λ hΛ C.p1 ζ₀ hs hq E₂ p₂
  have hMark := mark_canonical P (length_pos (history step).1 (history step).2) hξ hq b e heC heP
  have h := V0808GainStarZeroAnchor.actual C H Λ ζ hs hq k E₁ E₂ c₁ c₂ hm₁ hm₂
    hE₁.continuous.measurable hE₂.continuous.measurable hX₁ hX₂ hSp₁ hSp₂ e he hD₁ hD₂ hM₁ hM₂ hMark
  simp_rw [real_inner_smul_right]
  rw [integral_const_mul,integral_const_mul]
  exact congrArg (fun x : ℝ=>β⁻¹*x) h


/-- The original seed's constant likelihood on the actual Gaussian
phase, not a different choice of history or a comparison measure. -/
theorem seed_density (C : Data d) (ξ : ℝ) (history : ℕ→ℝ×ℝ) {q : ℝ} (hq : 10≤q) :
    let β := precisionGain q
    let Λ := phaseLaw C.frame h ξ history 0
    (momentumObservedLaw Λ β (Real.sqrt (1-β^2))).map (WithLp.toLp 2)=
      densityLaw (stdGaussian (Joint X)) (fun _=>1) := by
  intro β Λ
  have hβ : β^2≤1 := (precisionGain_bounds hq).2.2
  have hb : β^2+(Real.sqrt (1-β^2))^2=1 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hβ),add_sub_cancel]
  have hΛ : Λ=(stdGaussian X).prod (stdGaussian X) := rfl
  rw [hΛ,VisitPostChartInitialPhase.observed hb,VisitJointPhaseWhite.stdGaussian_product_toL2]
  simp [densityLaw]

theorem seed_pair (b : Fin (M p h)→ℝ) (q : ℝ)
    (E : S≃S) (L : S→ℝ) (ν : Measure S) :
    (∫ x,⟪pos L x,(precisionGain q)⁻¹ • Z (fun _=>1) b E x⟫_ℝ ∂ν)=0 := by
  have hm (x : S) : Z (fun _=>1) b E x=0 := by
    change gradient (fun _ : X=>Real.log (1:ℝ)) ((lift b).adjoint (E.symm x).2)=0
    exact gradient_fun_const _ _
  simp_rw [hm,smul_zero,inner_zero_right,integral_zero]

/-- Lifting the native fixed-precision equality uses precisely the
published bracket support; no exterior precision is introduced. -/
theorem bracket (L : ℝ) (F₁ F₂ : ℝ→ℝ) (hf : ∀ p≥10,F₁ p=F₂ p) :
    (∫ p,F₁ p ∂bracketMeasure L)=∫ p,F₂ p ∂bracketMeasure L := by
  apply integral_congr_ae
  filter_upwards [VisitActualCurvePositive.bracket_support L] with p hp
  exact hf p hp.1.le

end
end ColdStartV13.V0808GainStarZeroAnchorInputs
#assert_standard_axioms ColdStartV13.V0808GainStarZeroAnchorInputs.observed_moment
#assert_standard_axioms ColdStartV13.V0808GainStarZeroAnchorInputs.star_priced
#assert_standard_axioms ColdStartV13.V0808GainStarZeroAnchorInputs.root_priced
#assert_standard_axioms ColdStartV13.V0808GainStarZeroAnchorInputs.mark_canonical
#print axioms ColdStartV13.V0808GainStarZeroAnchorInputs.mark_canonical
#assert_standard_axioms ColdStartV13.V0808GainStarZeroAnchorInputs.canonical_anchor
#print axioms ColdStartV13.V0808GainStarZeroAnchorInputs.canonical_anchor
#assert_standard_axioms ColdStartV13.V0808GainStarZeroAnchorInputs.seed_density
#assert_standard_axioms ColdStartV13.V0808GainStarZeroAnchorInputs.seed_pair
#assert_standard_axioms ColdStartV13.V0808GainStarZeroAnchorInputs.bracket
