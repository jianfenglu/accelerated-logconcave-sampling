import ColdStartV13.V0808MixedT4NativeLowerBlockTape
import ColdStartV13.V0808BorelSpatialJets

/-! The literal normalized lower clock score on the original erased
side. The only extension is p↦max 10 p, already used by the native tape.
Joint measurability never differentiates the side or the precision. -/
namespace ColdStartV13.V0808DirectT4ClockLowerNativeBorel
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ContDiff
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_contDiff)
open ColdStartV13.VisitPositionMixedScore (siteGradient momScore momScore_smooth)
open ColdStartV13.VisitRelativeScoreSlots (right)
open ColdStartV13.HeatEquation (gaussian_density_contDiff_pos)
open ColdStartV13.V0808InitialHeldSideHaar (restore restore_meas)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808MixedHeldCanonicalToFace (heatRef)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized sideMass)
open ColdStartV13.V0808MixedT4PhysicalLower (loLog log_smooth)
open ColdStartV13.V0808MixedT4NativeQ (f joint_f w)
open ColdStartV13.V0808MixedT4NativeLowerSections (pinned_factor)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Z" => X × X

def G (D : Inputs d) (E : D.Ambient≃D.Ambient) (t : ℝ) (q : ℝ×D.Erased) : Z→ℝ :=
  loLog D t (f D E q.1) q.2

set_option maxHeartbeats 900000 in
theorem log_borel (D : Inputs d) (hξ : 0<D.ξ) (E : D.Ambient≃D.Ambient)
    (hEi : ContDiff ℝ 3 E.symm) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    Measurable (Function.uncurry (G D E t)) := by
  let A := ℝ×D.Erased
  let r : A×Z→D.Ambient := fun q=>restore D.spare (q.1.2,q.2)
  let g : A×Z→ℝ := fun q=>f D E q.1.1 (r q)
  let m : A→ℝ := fun q=>sideMass D.spare (f D E q.1) q.2
  have hr : Measurable r := (restore_meas D.spare).comp
    (measurable_fst.snd.prodMk measurable_snd)
  have hg : Measurable g := (joint_f D hξ E hEi).comp (measurable_fst.fst.prodMk hr)
  have hm : Measurable m :=
    (hg.stronglyMeasurable.integral_prod_right'
      (ν:=((volume : Measure X).prod volume))).measurable
  let : IsProbabilityMeasure D.reference := D.reference_probability
  have hν : 0<1-t^2 := by
    nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hHeat : Measurable (fun q : A×Z=>D.heatField t q.1.2 q.2.1) := by
    have hAdj : Measurable (fun q : A×Z=>D.rootMap.adjoint q.1.2) :=
      D.rootMap.adjoint.continuous.measurable.comp measurable_fst.snd
    have hSc : Measurable (fun q : A×Z=>t • D.rootMap.adjoint q.1.2) :=
      hAdj.const_smul t
    have hTranslate : Measurable (fun q : A×Z=>q.2.1+t • D.rootMap.adjoint q.1.2) :=
      measurable_snd.fst.add hSc
    have hD : Measurable (HeatEquation.density D.reference (1-t^2)) :=
      (gaussian_density_contDiff_pos D.reference hν).1.continuous.measurable
    change Measurable (fun q : A×Z=>
      -Real.log (HeatEquation.density D.reference (1-t^2) (q.2.1+t • D.rootMap.adjoint q.1.2)))
    exact (Real.measurable_log.comp (hD.comp hTranslate)).neg
  change Measurable (fun q : A×Z=> Real.log (g q/m q.1) +
    D.heatField t q.1.2 q.2.1-Real.log (stdDensity q.2.2))
  exact ((Real.measurable_log.comp (hg.div (hm.comp measurable_fst))).add hHeat).sub
    (Real.measurable_log.comp (stdDensity_contDiff.continuous.measurable.comp measurable_snd.snd))

theorem log_C2 (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    (E : D.Ambient≃D.Ambient) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm) (q : ℝ×D.Erased) :
    ContDiff ℝ 2 (G D E t q) := by
  let p := max 10 q.1
  have hp : 10≤p := le_max_left _ _
  obtain ⟨rp,hf⟩ := pinned_factor D hξ hpaths ht hp E he hE hEi
  have heq : f D E q.1=f D E p := by
    unfold f
    rw [max_eq_right hp]
  change ContDiff ℝ 2 (loLog D t (f D E q.1) q.2)
  rw [heq,←hf]
  exact log_smooth D ht rp q.2

theorem first_jets_borel (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    (E : D.Ambient≃D.Ambient) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm) :
    let W := fun q : ℝ×D.Erased=>w D E t q.2 q.1
    Measurable (Function.uncurry W) ∧
      Measurable (fun z : (ℝ×D.Erased)×Z=>fderiv ℝ (W z.1) z.2) := by
  intro W
  have hC := log_C2 D hξ hpaths E ht he hE hEi
  have hF := V0808BorelSpatialJets.fderiv_joint (G D E t) (log_borel D hξ E hEi ht)
    (fun q=>(hC q).differentiable (by norm_num))
  let T : (Z→L[ℝ]ℝ)→L[ℝ]X := siteGradient right
  have hW : Measurable (Function.uncurry W) := T.continuous.measurable.comp hF
  refine ⟨hW,V0808BorelSpatialJets.fderiv_joint W hW (fun q=>?_ )⟩
  exact (momScore_smooth (G D E t q) (hC q)).differentiable_one

/-- Full second-jet Borel once the literal w has spatial C² from the
separate physical old-read proof. No jointly-C² side hypothesis. -/
theorem second_jet_borel (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    (E : D.Ambient≃D.Ambient) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm)
    (hW : ∀ (q : ℝ×D.Erased),ContDiff ℝ 2 (w D E t q.2 q.1)) :
    Measurable (fun z : (ℝ×D.Erased)×Z=>
      fderiv ℝ (fderiv ℝ (w D E t z.1.2 z.1.1)) z.2) := by
  let W₁ := fun q : ℝ×D.Erased=>fderiv ℝ (w D E t q.2 q.1)
  exact V0808BorelSpatialJets.fderiv_joint W₁
    (first_jets_borel D hξ hpaths E ht he hE hEi).2
    (fun q=>((hW q).fderiv_right (m:=1) (by norm_num)).differentiable_one)

end
end ColdStartV13.V0808DirectT4ClockLowerNativeBorel
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockLowerNativeBorel.log_borel
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockLowerNativeBorel.log_C2
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockLowerNativeBorel.first_jets_borel
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockLowerNativeBorel.second_jet_borel
