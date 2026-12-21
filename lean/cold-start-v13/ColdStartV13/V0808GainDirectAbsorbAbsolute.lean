import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainVelocityBorel
import ColdStartV13.V0808GainSquareBills
import ColdStartV13.V0808GainDirectCauchyAbsolute
import ColdStartV13.V0808GainTableMaximumFinite

/-! Exact direct gain price from native physical chart geometry.
The tested controller factor is on the retained curvature score
before Cauchy--Schwarz, not on the deformation. -/
namespace ColdStartV13.V0808GainDirectAbsorbAbsolute
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (take measurable_take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.VisitCoefficientSplitArray (keep)
open ColdStartV13.VisitActualPathHessianPrice (pathRadius pathRead)
open ColdStartV13.V0808PaidGainHessian (root root_geometry)
open ColdStartV13.V0808GainRawJoint (Tape score measurable_score)
open ColdStartV13.V0808GainRawCosts (state perturb average average_meas)
open ColdStartV13.V0808GainSquareBills (τ P A)
open ColdStartV13.V0808GainAvTail (bill)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open scoped ENNReal RealInnerProductSpace ContDiff BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

private abbrev center {m : ℕ} (D : ArraySpace m d →L[ℝ] X) : State d m →L[ℝ] X :=
  ContinuousLinearMap.fst ℝ _ _ + D.comp (ContinuousLinearMap.snd ℝ _ _)

theorem actual (C : Data d) (H : C.H=h+1) (step : ℕ) {t : ℝ} (ht : t∈Icc 0 (1/2))
    (u : C.ClockChoice) (j : C.Idx) (ζ : Reduction C.p C.H)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (hIp : Ipos≠⊤)
    (E : State d (M C.p h)≃State d (M C.p h)) (hE : ContDiff ℝ 3 E)
    (D : ArraySpace (M C.p h) d→L[ℝ]X) (hD : ‖D‖≤1)
    {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (hR : r=pathRadius (C.w t u j).d)
    (hC : ∀ x y,center D (E (take H (x,y)))=
      pathRead x (C.w t u j).d (C.obs t u j x) (keep y))
    (w : ℝ→ℝ→Fin (M C.p h)→ℝ) (hw : ∀i,Measurable (fun q : ℝ×ℝ=>w q.1 q.2 i))
    (hMass : ∀ ℓ∈Icc (0:ℝ) (1/16),∀ p,10≤p→∑ i,(w ℓ p i)^2≤4)
    (hW : ∀ (x z : X) (y : ArraySpace (Total C.p C.H+1) d)
      (b : Fin (M C.p h)→ℝ), (∑ i,(b i)^2≤4) →
      ENNReal.ofReal (‖displacement E b (take H (x,y)) z‖^2)≤
        ENNReal.ofReal (C.q⁻¹^100*C.a)*
          weighted t (fun i=>ENNReal.ofReal (VisitCoefficientRetainedRows.row C t u x i y z))) :
    let B := fun y=>root C r hr (center D (E (state C H y)))
    let V := fun y=>D (perturb C H Λ ζ E w y)
    let F := fun y=>⟪B y ((τ C t j) • score C Λ ζ y),B y (V y)⟫_ℝ
    let T := (bill C step Λ ν Ipos).toReal
    (∫⁻ s,average C Λ ζ (fun y=>ENNReal.ofReal |F y|) s ∂survivalMeasure d step)≤
      ENNReal.ofReal ((P C).toReal*Real.sqrt C.a*T) ∧
    (∫⁻ s,average C Λ ζ (fun y=>ENNReal.ofReal |F y|) s ∂law d step)≤
      ENNReal.ofReal ((A C).toReal*Real.sqrt C.a*T) := by
  intro B V F T
  let w₀ := τ C t j
  let Q := perturb C H Λ ζ E w
  let Z := score C Λ ζ
  let Z₀ := fun y=>w₀ • Z y
  let W := average C Λ ζ (fun y=>ENNReal.ofReal (‖Q y‖^2))
  let K := average C Λ ζ (fun y=>ENNReal.ofReal (‖B y (Z₀ y)‖^2))
  have hState : Measurable (state C H) := (measurable_take H).comp
    (measurable_fst.fst.snd.prodMk measurable_snd)
  have hB : Measurable B := (root_geometry C hr hr₁).1.measurable.comp
    ((center D).continuous.measurable.comp (hE.continuous.measurable.comp hState))
  have hZ₀ : Measurable Z₀ := by
    exact (show Measurable (fun _ : Tape C => w₀) from measurable_const).smul (measurable_score C Λ ζ)
  have hQ : Measurable Q := V0808GainVelocityBorel.perturb_meas C H Λ ζ E hE w hw
  have hV : Measurable V := D.continuous.measurable.comp hQ
  have hWm : Measurable W := average_meas C Λ ζ _ (hQ.norm.pow_const 2).ennreal_ofReal
  have hEval : Continuous (fun a : (X→L[ℝ]X) × X => a.1 a.2) := continuous_fst.clm_apply continuous_snd
  have hBZ : Measurable (fun y=>B y (Z₀ y)) := hEval.measurable.comp (hB.prodMk hZ₀)
  have hKm : Measurable K := average_meas C Λ ζ _ (hBZ.norm.pow_const 2).ennreal_ofReal
  have hSq (y : Tape C) :
      ENNReal.ofReal (‖B y (Z₀ y)‖^2)=ENNReal.ofReal (w₀^2)*ENNReal.ofReal (‖B y (Z y)‖^2) := by
    rw [show Z₀ y=w₀ • Z y from rfl,map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      ENNReal.ofReal_mul (sq_nonneg w₀)]
  have hPtK (ℓ : ℝ) (h : ℓ∈Icc (0:ℝ) (1/16)) :
      K ℓ=ENNReal.ofReal (w₀^2)*C.Z ht u Λ ζ j ℓ := by
    unfold K
    simp_rw [hSq]
    have hκ : ENNReal.ofReal (w₀^2)≠⊤ := ENNReal.ofReal_ne_top
    unfold V0808GainRawCosts.average
    simp_rw [lintegral_const_mul' _ _ hκ]
    exact congrArg (fun x=>ENNReal.ofReal (w₀^2)*x) (V0808GainRawCosts.K C H ht u j h Λ ζ E D hr hR hC)
  have hPtW (ℓ : ℝ) (h : ℓ∈Icc (0:ℝ) (1/16)) :=
    V0808GainRawCosts.W C H ht u h Λ ζ E w (hMass ℓ h) hW
  obtain ⟨hWΩ,hKΩ,hWAv,hKAv⟩ :=
    V0808GainSquareBills.actual C step ht u j ζ Λ ν hKL Ipos W K hWm hKm hPtW hPtK
  have hWgood (νlen : Measure ℝ) :
      (∫⁻ s,average C Λ ζ (fun y=>ENNReal.ofReal (‖V y‖^2)) s ∂νlen)≤∫⁻ s,W s ∂νlen := by
    unfold W V0808GainRawCosts.average
    apply lintegral_mono;intro s
    apply lintegral_mono;intro x
    apply lintegral_mono;intro p
    apply lintegral_mono;intro y
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (D.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hD (norm_nonneg _)).trans_eq (one_mul _))
  have hBop (y : Tape C) : ‖B y‖≤Real.sqrt C.a := (root_geometry C hr hr₁).2.1 _
  have hPf : P C≠⊤ := by
    unfold P Data.pricePolynomial
    finiteness
  have hAf : A C≠⊤ := by
    unfold A V0808GainTailNumerics.coeff
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPf,ENNReal.ofReal_ne_top⟩
  have hTf : bill C step Λ ν Ipos≠⊤ := by
    unfold bill
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨
      ENNReal.add_ne_top.mpr ⟨V0808GainTableMaximumFinite.fin C step Λ ν hKL,hIp⟩,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩,
      ENNReal.pow_ne_top ENNReal.ofReal_ne_top⟩
  have hDrop (N : ℝ≥0∞) : N*ENNReal.ofReal C.a*bill C step Λ ν Ipos≤N*bill C step Λ ν Ipos := by
    have hb := ENNReal.ofReal_le_one.mpr C.pars.2.1
    exact (mul_le_mul' (mul_le_mul' le_rfl hb) le_rfl).trans_eq (by rw [mul_one])
  have hKΩ' : (∫⁻ s,K s ∂survivalMeasure d step)≤P C*bill C step Λ ν Ipos := by
    simpa only [mul_one] using hKΩ
  have hKAv' : (∫⁻ s,K s ∂law d step)≤A C*bill C step Λ ν Ipos := by
    simpa only [mul_one] using hKAv
  refine ⟨?_,?_⟩
  · let : IsFiniteMeasure (survivalMeasure d step) :=
      ⟨(ClockSurvivalTablePrice.survivalMeasure_mass_le_one d step).trans_lt (by norm_num)⟩
    exact V0808GainDirectCauchyAbsolute.actual C (survivalMeasure d step) Λ ζ B Z₀ V hB hZ₀ hV hBop
      (P C) (bill C step Λ ν Ipos) hPf hTf
      ((hWgood _).trans (hWΩ.trans (hDrop _))) hKΩ'
  · let : SFinite (law d step) := by unfold law;infer_instance
    exact V0808GainDirectCauchyAbsolute.actual C (law d step) Λ ζ B Z₀ V hB hZ₀ hV hBop
      (A C) (bill C step Λ ν Ipos) hAf hTf
      ((hWgood _).trans (hWAv.trans (hDrop _))) hKAv'

#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainDirectAbsorbAbsolute.actual
end
end ColdStartV13.V0808GainDirectAbsorbAbsolute
