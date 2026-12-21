import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalZeroReductionBorel
import ColdStartV13.VisitInitialLengthAvPrimitive

/-! Price the exact positive-length chronological zero-weight comparison
on the original precision bracket and sampled length. The measurable
profile concerns the literal analytic marked pairing, not a chosen book. -/
namespace ColdStartV13.V0808GainChronologicalZeroReductionPaid

open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M N)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.V0808GainLiteralLocalAddress (box)
open ColdStartV13.V0808GainLiteralLocalBookAddress (LocalMaterial)
open ColdStartV13.V0808GainLiteralRootBook (RootMaterial)
open ColdStartV13.VisitGrid (Cube time tilt)
open ColdStartV13.Quadrature (node)
open ColdStartV13.ComparisonTableTree (radius)
open ColdStartV13.GaussianObservationTwo (noiseScale)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.V0808UniformGainColumn (scaledReduction)
open ColdStartV13.V0808GainChronologicalAnchorRead (zeroReduction)
open ColdStartV13.V0808GainChronologicalZeroReductionEnergy (difference)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitLengthDensity (law hi)
open ColdStartV13.VisitTerminalCharts (clip clip_eq)
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section

variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)

private theorem cast_back {p m n : ℕ} (e : m=n) (ζ : Reduction p n) :
    (e ▸ (e.symm ▸ ζ : Reduction p m) : Reduction p n)=ζ := by
  subst m
  rfl

private theorem observed_cast {p n : ℕ} (H : n=h+1)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction p (h+1))
    (s q : ℝ) (E : State d (M p h)≃State d (M p h)) :
    observed Λ (H.symm ▸ ζ : Reduction p n) s q H E=observed Λ ζ s q rfl E := by
  subst n
  rfl

set_option maxHeartbeats 1600000 in
theorem actual_uniform :
    ∃ Amin : ℕ,∀ {h d : ℕ} (C : Data d),Amin≤C.A →
      ∀ (H : C.H=h+1) (w : N C.p h) (u : C.ClockChoice) (j : Option (Cube C.p))
        (E R : State d (M C.p h)≃State d (M C.p h)) (c c₀ : Fin (M C.p h)→ℝ),
      LocalMaterial C H w u j E c → ContDiff ℝ 3 E → ContDiff ℝ 3 E.symm →
      ContDiff ℝ 3 R → ContDiff ℝ 3 R.symm →
      RootMaterial C R c₀ (node ((2^C.p)^2) (root C w).val/2) →
      ∀ (step : ℕ) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
        (ν : Measure (Space d)) [IsProbabilityMeasure ν],
      klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
      ∀ (ζ : Reduction C.p (h+1)) (k : ℝ→Joint (Space d)→ℝ),Measurable k.uncurry →
      (∀ q,10≤q→ContDiff ℝ 2 (k q) ∧ (∀ y,0<k q y) ∧
        (momentumObservedLaw Λ (precisionGain q) (√(1-(precisionGain q)^2))).map
          (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) (k q)) →
      ∀ (I M₀ : ℝ),0≤I → 0≤M₀ →
      let i := root C w
      let l := List.ofFn (branch C H w).2
      let τ := box C H w u j
      let t := node ((2^C.p)^2) i.val/2
      let ρ := radius C.q i.val l*
        noiseScale (time C.p (C.q^2) τ.2.1) (tilt (C.q^2) C.L τ.2.2)
      let ζ₀ := scaledReduction ζ zeroReduction
      let T := M₀+I+Precision.ξ C.A C.k C.κ*(Data.excess Λ ν).toReal+(Precision.ε₀ C.A C.k)^2
      let P := fun s p=>
        let q := max 10 p
        let b := column ζ₀ s q
        ∫ y,⟪difference C E R c c₀ ρ t (k q) b y,observedMark (k q) q b E y⟫_ℝ
          ∂observed Λ ζ₀ s q rfl E
      let A := fun s=>∫ p,P s p ∂bracketMeasure C.L
      (∀ s∈Icc (0:ℝ) (1/16),Integrable (P s) (bracketMeasure C.L) ∧ |A s|≤C.a*T) ∧
      Integrable A (law d step) ∧
      |t*(∫ s,A s ∂law d step)|≤(t*C.a)*T := by
  obtain ⟨Amin,hPay⟩ := V0808GainChronologicalZeroReductionEnergy.actual_uniform
  refine ⟨Amin,?_⟩
  intro h d C hA H w u j E R c c₀ hMat hE hInv hRoot hRootInv hR step Λ _ ν _ hKL ζ k mk hk I M₀ hI₀ hM₀
    i l τ t ρ ζ₀ T P A
  let ζ' : Reduction C.p C.H := H.symm ▸ ζ₀
  have hζ : (H ▸ ζ' : Reduction C.p (h+1))=ζ₀ := cast_back H ζ₀
  have hΓ (s q : ℝ) : observed Λ ζ' s q H E=observed Λ ζ₀ s q rfl E :=
    observed_cast H Λ ζ₀ s q E
  have hT₀ : t∈Icc (0:ℝ) (1/2) := by
    have h := QuadratureError.node_mem_unitInterval ((2^C.p)^2) i.val
    exact ⟨by dsimp only [t]; linarith [h.1],by dsimp only [t]; linarith [h.2]⟩
  have hρ : 0<ρ :=
    (V0806PhysicalHeatSplit.signed C.frame.q_pos C.frame.q_ceil C.frame.L_floor C.p1
      i.val l τ.2.1 τ.2.2).2.1
  let Q := fun z : ℝ×ℝ=>P (clip (1/16) z.1) z.2
  have mQ : Measurable Q :=
    V0808GainChronologicalZeroReductionBorel.actual C Λ ζ₀ E R hE hInv hRoot hRootInv
      c c₀ hρ hT₀ k mk (fun q hq=>⟨(hk q hq).1,(hk q hq).2.1⟩)
  have mP (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) :
      AEStronglyMeasurable (P s) (bracketMeasure C.L) := by
    have h : Measurable (fun q=>Q (s,q)) := mQ.comp (measurable_const.prodMk measurable_id)
    simpa only [Q,clip_eq hs] using h.aestronglyMeasurable (μ:=bracketMeasure C.L)
  have hPoint (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) :
      Integrable (P s) (bracketMeasure C.L) ∧ |A s|≤C.a*T := by
    let V := fun q=>difference C E R c c₀ ρ t (k (max 10 q)) (column ζ₀ s (max 10 q))
    have hV (p : ℝ) := hPay C hA H w u j E R c c₀ hMat hE.continuous.measurable hR Λ ζ hs (le_max_left 10 p)
      (k (max 10 p)) (hk (max 10 p) (le_max_left 10 p)).1 (hk (max 10 p) (le_max_left 10 p)).2.1
    have hVm (p : ℝ) : Measurable (V p) := (hV p).1.measurable
    have hSq (p : ℝ) (hp : 10≤p) :
        (∫⁻ y,ENNReal.ofReal (‖V p y‖^2) ∂observed Λ ζ' s p H E)≤
          ENNReal.ofReal (4*(Precision.ε₀ C.A C.k)^4) := by
      have he := (hV p).2
      rw [hΓ]
      have he' : (∫⁻ y,ENNReal.ofReal (‖V p y‖^2) ∂observed Λ ζ₀ s p rfl E)≤
          ENNReal.ofReal ((Precision.ε₀ C.A C.k)^4) := by
        simpa only [V,max_eq_right hp] using he
      refine he'.trans ?_
      exact ENNReal.ofReal_le_ofReal (by nlinarith only [pow_nonneg (sq_nonneg (Precision.ε₀ C.A C.k)) 2])
    have hpM := mP s hs
    have hPP : AEStronglyMeasurable (fun p=>
        ∫ y,⟪V (max 10 p) y,observedMark (k (max 10 p)) (max 10 p)
          (column (H ▸ ζ' : Reduction C.p (h+1)) s (max 10 p)) E y⟫_ℝ
          ∂observed Λ ζ' s (max 10 p) H E) (bracketMeasure C.L) := by
      simpa only [P,V,hζ,hΓ,max_eq_right (le_max_left (10:ℝ) _)] using hpM
    have h := V0808GainChronologicalActualBracket.actual C H Λ ν hKL ζ' hs E hE.continuous.measurable hInv.continuous.measurable k hk V hVm
      hI₀ hM₀ hSq hPP
    simpa only [P,A,T,V,hζ,hΓ,max_eq_right (le_max_left (10:ℝ) _)] using h
  have hS : ∀ᵐ s ∂law d step,s∈Icc (0:ℝ) (1/16) := by
    simpa only [hi] using VisitInitialLengthAvPrimitive.length_support d step
  let : SFinite (bracketMeasure C.L) := by unfold bracketMeasure; infer_instance
  let A' := fun s : ℝ=>∫ q,Q (s,q) ∂bracketMeasure C.L
  have mA' : Measurable A' := mQ.stronglyMeasurable.integral_prod_right.measurable
  have mA : AEStronglyMeasurable A (law d step) :=
    mA'.aestronglyMeasurable.congr (hS.mono (fun s hs=>by simp only [A',Q,A,clip_eq hs]))
  have hB : ∀ᵐ s ∂law d step,|A s|≤C.a*T := hS.mono (fun s hs=>(hPoint s hs).2)
  have hAI : Integrable A (law d step) :=
    (integrable_const (C.a*T)).mono' mA (by simpa only [Real.norm_eq_abs] using hB)
  have ht : 0≤t := div_nonneg (QuadratureError.node_mem_unitInterval ((2^C.p)^2) i.val).1 (by norm_num)
  refine ⟨hPoint,hAI,?_⟩
  rw [abs_mul,abs_of_nonneg ht]
  calc
    _ ≤ t*(∫ s,|A s| ∂law d step) :=
      mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) ht
    _ ≤ t*(∫ _ : ℝ,C.a*T ∂law d step) :=
      mul_le_mul_of_nonneg_left (integral_mono_ae hAI.abs (integrable_const _) hB) ht
    _ = _ := by rw [integral_const,probReal_univ,one_smul]; ring

theorem actual :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
      ∀ (H : C.H=h+1) (w : N C.p h) (u : C.ClockChoice) (j : Option (Cube C.p))
        (E R : State d (M C.p h)≃State d (M C.p h)) (c c₀ : Fin (M C.p h)→ℝ),
      LocalMaterial C H w u j E c → ContDiff ℝ 3 E → ContDiff ℝ 3 E.symm →
      ContDiff ℝ 3 R → ContDiff ℝ 3 R.symm →
      RootMaterial C R c₀ (node ((2^C.p)^2) (root C w).val/2) →
      ∀ (step : ℕ) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
        (ν : Measure (Space d)) [IsProbabilityMeasure ν],
      klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
      ∀ (ζ : Reduction C.p (h+1)) (k : ℝ→Joint (Space d)→ℝ),Measurable k.uncurry →
      (∀ q,10≤q→ContDiff ℝ 2 (k q) ∧ (∀ y,0<k q y) ∧
        (momentumObservedLaw Λ (precisionGain q) (√(1-(precisionGain q)^2))).map
          (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) (k q)) →
      ∀ (I M₀ : ℝ),0≤I → 0≤M₀ →
      let i := root C w
      let l := List.ofFn (branch C H w).2
      let τ := box C H w u j
      let t := node ((2^C.p)^2) i.val/2
      let ρ := radius C.q i.val l*
        noiseScale (time C.p (C.q^2) τ.2.1) (tilt (C.q^2) C.L τ.2.2)
      let ζ₀ := scaledReduction ζ zeroReduction
      let T := M₀+I+Precision.ξ C.A C.k C.κ*(Data.excess Λ ν).toReal+(Precision.ε₀ C.A C.k)^2
      let P := fun s p=>
        let q := max 10 p
        let b := column ζ₀ s q
        ∫ y,⟪difference C E R c c₀ ρ t (k q) b y,observedMark (k q) q b E y⟫_ℝ
          ∂observed Λ ζ₀ s q rfl E
      let A := fun s=>∫ p,P s p ∂bracketMeasure C.L
      (∀ s∈Icc (0:ℝ) (1/16),Integrable (P s) (bracketMeasure C.L) ∧ |A s|≤C.a*T) ∧
      Integrable A (law d step) ∧
      |t*(∫ s,A s ∂law d step)|≤(t*C.a)*T := by
  obtain ⟨A,hA⟩ := actual_uniform
  exact ⟨A,fun C hC=>hA (h:=h) C hC⟩

end
end ColdStartV13.V0808GainChronologicalZeroReductionPaid
#assert_standard_axioms ColdStartV13.V0808GainChronologicalZeroReductionPaid.actual

#assert_standard_axioms ColdStartV13.V0808GainChronologicalZeroReductionPaid.actual_uniform
