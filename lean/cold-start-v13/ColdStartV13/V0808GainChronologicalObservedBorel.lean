import ColdStartV13.V0808MixedT4NativeDensityBorelCore
import ColdStartV13.V0808GainChronologicalColumnBorel
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0806NativeFixedLengthDensity
import ColdStartV13.V0808GainStockScoreChronological

/-! Joint Borel integration on the actual chronological observed law
for length/precision and additional outer parameters. Only inputs
outside the admitted length and precision support are clamped. -/
namespace ColdStartV13.V0808GainChronologicalObservedBorel
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (M)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitJointPhaseWhite (Joint)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open VisitTerminalCharts (clip clip_meas clip_mem)
open VisitCoefficientPhysicalPath (retained)
open V0808GainNativeTangents (compactPath)
open V0808GainStockScoreChronological (Admissible)
open RelativeDeBruijn (densityLaw)
open scoped ContDiff ENNReal
noncomputable section
set_option maxHeartbeats 900000
variable {d h : ℕ} {T : Type*} [MeasurableSpace T]
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)
open V0808GainChronologicalJointPayBorel (column_meas)

theorem density (C : Data d) (H : C.H=h+1) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (s p : T→ℝ) (ms : Measurable s) (mp : Measurable p)
    (E : S C≃S C) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (k : ℝ→Joint X→ℝ) (mk : Measurable k.uncurry) (hk : Admissible Λ k) :
    let s' := fun q=>clip (1/16) (s q)
    let p' := fun q=>max 10 (p q)
    let b := fun q=>column (H ▸ ζ : Reduction C.p (h+1)) (s' q) (p' q)
    let g := fun q=>obs E (raw (k (p' q)) (b q))
    Measurable g.uncurry ∧ (∀q,∀y,0<g q y) ∧
      (∀q,observed Λ ζ (s' q) (p' q) H E=densityLaw (vol d (M C.p h)) (g q)) := by
  intro s' p' b g
  let ζ₀ := (H ▸ ζ : Reduction C.p (h+1))
  let a := fun q=>retained C.p (h+1) ζ₀ (s' q)
  have ms' : Measurable s' := (clip_meas _).comp ms
  have mp' : Measurable p' := measurable_const.max mp
  have hp (q : T) : 10≤p' q := le_max_left _ _
  have hs (q : T) : s' q∈Icc (0:ℝ) (1/16) := clip_mem (by norm_num) _
  have ma (i : Fin (Total C.p (h+1))) : Measurable (fun q=>a q i) := ms'.mul_const _
  obtain ⟨mb,_⟩ := column_meas (h:=h) p' mp' a (fun _ _=>0) ma (fun _=>measurable_const)
  have hCol (q : T) : compactPath (h:=h) (p' q) (fun _=>a q) 0=b q :=
    (V0808GainNativeTangents.physical C.p1 ζ₀ (hs q) (hp q)).2.1
  simp_rw [hCol] at mb
  have mg : Measurable g.uncurry :=
    V0808MixedT4NativeDensityBorelCore.obs_raw_meas E hI k mk (b ∘ Prod.fst)
      (fun i=>(mb i).comp measurable_fst) (p' ∘ Prod.fst) (mp'.comp measurable_fst) Prod.snd measurable_snd
  have hG (q : T) := V0806NativeFixedLengthDensity.actual Λ C.p1 ζ H (hs q) (hp q)
    (k (p' q)) (hk _ (hp q)).1 (hk _ (hp q)).2.1 (hk _ (hp q)).2.2 E hE hI
  exact ⟨mg,fun q=>(hG q).2.2,fun q=>(hG q).1⟩

theorem actual (C : Data d) (H : C.H=h+1) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (s p : T→ℝ) (ms : Measurable s) (mp : Measurable p)
    (E : S C≃S C) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (k : ℝ→Joint X→ℝ) (mk : Measurable k.uncurry) (hk : Admissible Λ k)
    (F : T×S C→ℝ) (mF : Measurable F) (G : T×S C→ℝ≥0∞) (mG : Measurable G) :
    let Γ := fun q=>observed Λ ζ (clip (1/16) (s q)) (max 10 (p q)) H E
    Measurable (fun q=>∫y,F (q,y) ∂Γ q) ∧ Measurable (fun q=>∫⁻y,G (q,y) ∂Γ q) := by
  intro Γ
  let g := fun q=>obs E (raw (k (max 10 (p q)))
    (column (H ▸ ζ : Reduction C.p (h+1)) (clip (1/16) (s q)) (max 10 (p q))))
  obtain ⟨mg,hPos,hΓ⟩ := density C H Λ ζ s p ms mp E hE hI k mk hk
  let : SFinite (vol d (M C.p h)) := by unfold vol; infer_instance
  have hDensity (q : T) :
      Γ q=(vol d (M C.p h)).withDensity (fun y=>ENNReal.ofReal (g q y)) := hΓ q
  have mgq (q : T) : Measurable (fun y=>ENNReal.ofReal (g q y)) :=
    (mg.comp measurable_prodMk_left).ennreal_ofReal
  constructor
  · have hM : Measurable (fun q=>∫y,g q y*F (q,y) ∂vol d (M C.p h)) :=
      (mg.mul mF).stronglyMeasurable.integral_prod_right'.measurable
    convert hM using 1
    funext q
    calc
      (∫y,F (q,y) ∂Γ q) =
          ∫y,F (q,y) ∂((vol d (M C.p h)).withDensity (fun y=>ENNReal.ofReal (g q y))) :=
        congrArg (fun μ : Measure (S C)=>∫y,F (q,y) ∂μ) (hDensity q)
      _ = ∫y,g q y*F (q,y) ∂vol d (M C.p h) := by
        rw [integral_withDensity_eq_integral_toReal_smul (mgq q)
          (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
        apply integral_congr_ae
        exact ae_of_all _ fun y=>by
          change ENNReal.toReal (ENNReal.ofReal (g q y))*F (q,y)=_
          rw [ENNReal.toReal_ofReal (hPos q y).le]
  · have hM : Measurable (fun q=>∫⁻y,ENNReal.ofReal (g q y)*G (q,y) ∂vol d (M C.p h)) :=
      (mg.ennreal_ofReal.mul mG).lintegral_prod_right'
    convert hM using 1
    funext q
    calc
      (∫⁻y,G (q,y) ∂Γ q) =
          ∫⁻y,G (q,y) ∂((vol d (M C.p h)).withDensity (fun y=>ENNReal.ofReal (g q y))) :=
        congrArg (fun μ : Measure (S C)=>∫⁻y,G (q,y) ∂μ) (hDensity q)
      _ = ∫⁻y,ENNReal.ofReal (g q y)*G (q,y) ∂vol d (M C.p h) :=
        lintegral_withDensity_eq_lintegral_mul _ (mgq q) (mG.comp measurable_prodMk_left)

#assert_standard_axioms ColdStartV13.V0808GainChronologicalObservedBorel.density
#assert_standard_axioms ColdStartV13.V0808GainChronologicalObservedBorel.actual
end
end ColdStartV13.V0808GainChronologicalObservedBorel
