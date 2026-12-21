import ColdStartV13.TwoNoiseScoreLaws
import ColdStartV13.PositionFisherRefresh
import Mathlib.Analysis.Calculus.Gradient.Basic

namespace ColdStartV13.VisitRetainedPositionProjection

open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open ColdStartV13.TwoNoiseScoreLaws ColdStartV13.HeatNoiseScore ColdStartV13.OUMarkov
open scoped ProbabilityTheory MeasureTheory

noncomputable section
variable {A B F E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "Γ" => stdGaussian E
local notation "T" => A×E
local notation "Ω" => (T×E)×F

def upperRead (v : ℝ) (z : T×E) : A×E :=
  (z.1.1,heatObservation v (z.1.2,z.2))

def lowerRead (r : A×F → B) (z : (A×E)×F) : B×E :=
  (r (z.1.1,z.2),z.1.2)

def lowerPriorRead (r : A×F → B) (z : T×F) : B×E :=
  (r (z.1.1,z.2),z.1.2)

private theorem upper_measurable (v : ℝ) : Measurable (upperRead (A:=A) (E:=E) v) := by
  apply (measurable_fst.comp measurable_fst).prodMk
  have h : Continuous (heatObservation (E:=E) v) := by unfold heatObservation; fun_prop
  exact h.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem lower_measurable {r : A×F → B} (hr : Measurable r) :
    Measurable (lowerRead (E:=E) r) :=
  (hr.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    (measurable_snd.comp measurable_fst)

/-- Fresh innovation need not be a scalar Gaussian in this identity.
The actual spare OU update, kept array, and any selected subarray all
fit as one measurable observation of the retained data and innovation. -/
theorem position_mark_projection (ρ : Measure T) [IsProbabilityMeasure ρ]
    (ν : Measure F) [IsProbabilityMeasure ν] (v : ℝ)
    {r : A×F → B} (hr : Measurable r) {f : T×E → E} (hf : Integrable f (ρ.prod Γ)) :
    let μ := (ρ.prod Γ).prod ν
    let m := (inferInstance : MeasurableSpace (A×E)).comap (upperRead v ∘ Prod.fst)
    let m' := (inferInstance : MeasurableSpace (B×E)).comap
      (fun z : Ω => lowerRead r (upperRead v z.1,z.2))
    μ[μ[f ∘ Prod.fst | m] | m'] =ᵐ[μ] μ[f ∘ Prod.fst | m'] := by
  dsimp only
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 : Measurable (upperRead (A:=A) (E:=E) v ∘ (Prod.fst : Ω → T×E)) :=
    (upper_measurable v).comp measurable_fst
  have h2 : Measurable (fun z : Ω => lowerRead r (upperRead v z.1,z.2)) :=
    (lower_measurable hr).comp (h1.prodMk measurable_snd)
  have hm := markov_sufficiency_prod (μ:=ρ.prod Γ) (ν:=ν)
    (upper_measurable v) (lower_measurable hr) hf
  exact (condExp_congr_ae hm.symm).trans
    (condExp_condExp_of_le le_sup_right (sup_le h1.comap_le h2.comap_le))

omit [BorelSpace E] in
private theorem map_interchange (ρ : Measure T) [IsProbabilityMeasure ρ] (ν : Measure F) [IsProbabilityMeasure ν] :
    ((ρ.prod Γ).prod ν).map (fun z : Ω => ((z.1.1,z.2),z.1.2)) = (ρ.prod ν).prod Γ := by
  let ψ : Ω → (T×F)×E :=
    (MeasurableEquiv.prodAssoc (α:=T) (β:=F) (γ:=E)).symm ∘
      Prod.map id Prod.swap ∘ MeasurableEquiv.prodAssoc
  change ((ρ.prod Γ).prod ν).map ψ = _
  have hM : Measurable (Prod.map (id : T → T) (Prod.swap : E×F → F×E)) :=
    measurable_fst.prodMk (measurable_swap.comp measurable_snd)
  change Measure.map (((MeasurableEquiv.prodAssoc (α:=T) (β:=F) (γ:=E)).symm ∘
      Prod.map id Prod.swap) ∘ MeasurableEquiv.prodAssoc) ((ρ.prod Γ).prod ν) = _
  rw [← Measure.map_map (MeasurableEquiv.prodAssoc.symm.measurable.comp hM)
      MeasurableEquiv.prodAssoc.measurable,(measurePreserving_prodAssoc ρ Γ ν).map_eq,
    ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable hM,
    ← Measure.map_prod_map ρ ((Γ).prod ν) measurable_id measurable_swap,
    Measure.map_id,Measure.prod_swap,(measurePreserving_prodAssoc ρ ν Γ).symm.map_eq]

omit [BorelSpace E] in
/-- The untouched position Gaussian is still independent of the
post-refresh latent prior including retained and lower spare data. -/
theorem lower_position_realization_law (ρ : Measure T) [IsProbabilityMeasure ρ] (ν : Measure F)
    [IsProbabilityMeasure ν] {r : A×F → B} (hr : Measurable r) :
    ((ρ.prod Γ).prod ν).map (fun z : Ω => (r (z.1.1.1,z.2),z.1.1.2,z.1.2)) =
      (((ρ.prod ν).map (lowerPriorRead (E:=E) r)).prod Γ).map MeasurableEquiv.prodAssoc := by
  have hσ : Measurable (fun z : Ω => ((z.1.1,z.2),z.1.2)) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst)
  have hr' : Measurable (lowerPriorRead (E:=E) r) := lower_measurable hr
  have hM : Measurable (Prod.map (lowerPriorRead (E:=E) r) (id : E→E)) :=
    (hr'.comp measurable_fst).prodMk measurable_snd
  change Measure.map (((MeasurableEquiv.prodAssoc : (B×E)×E ≃ᵐ B×E×E) ∘
      Prod.map (lowerPriorRead (E:=E) r) id) ∘ (fun z : Ω => ((z.1.1,z.2),z.1.2))) _ = _
  rw [← Measure.map_map (MeasurableEquiv.prodAssoc.measurable.comp hM) hσ,
    map_interchange,← Measure.map_map MeasurableEquiv.prodAssoc.measurable hM,
    ← Measure.map_prod_map (ρ.prod ν) Γ hr' measurable_id,Measure.map_id]

def lowerLatentLaw (ρ : Measure T) (ν : Measure F) (r : A×F → B) : Measure (B×E) :=
  (ρ.prod ν).map (lowerPriorRead (E:=E) r)

/-- Absolute upper/lower scores of the actual conditional Gaussian
densities, with the *same* raw position increment regressed at both levels. -/
theorem position_absolute_conditionals (ρ : Measure T) [IsProbabilityMeasure ρ]
    (ν : Measure F) [IsProbabilityMeasure ν] {v : ℝ} (hv : 0<v)
    {r : A×F → B} (hr : Measurable r) (hX : Integrable (Prod.snd : T → E) ρ) :
    let μ := (ρ.prod Γ).prod ν
    let p := lowerLatentLaw ρ ν r
    letI : IsProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff
      (lower_measurable (E:=E) hr).aemeasurable).2 inferInstance
    let U := upperRead v ∘ (Prod.fst : Ω → T×E)
    let D := fun z : Ω => lowerRead r (U z,z.2)
    let f := fun z : Ω => -(Real.sqrt v)⁻¹ • z.1.2
    (μ[f | (inferInstance : MeasurableSpace (A×E)).comap U] =ᵐ[μ]
      fun z => logDensityScore (ρ.condKernel (U z).1) v (U z).2) ∧
    (μ[f | (inferInstance : MeasurableSpace (B×E)).comap D] =ᵐ[μ]
      fun z => logDensityScore (p.condKernel (D z).1) v (D z).2) := by
  intro μ p U D f
  let : IsProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff
    (lower_measurable (E:=E) hr).aemeasurable).2 inferInstance
  let φ := fun z : Ω => (z.1.1.1,z.1.1.2,z.1.2)
  let ψ := fun z : Ω => (r (z.1.1.1,z.2),z.1.1.2,z.1.2)
  have hφ : Measurable φ := MeasurableEquiv.prodAssoc.measurable.comp measurable_fst
  have hψ : Measurable ψ :=
    ((hr.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)).prodMk
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)))
  have hφmap : μ.map φ = ρ.fst ⊗ₘ (ρ.condKernel ×ₖ Kernel.const A Γ) := by
    change μ.map (MeasurableEquiv.prodAssoc ∘ Prod.fst) = _
    rw [← Measure.map_map MeasurableEquiv.prodAssoc.measurable measurable_fst,
      Measure.map_fst_prod,measure_univ,one_smul,← compProd_prod_gaussian,
      ρ.disintegrate ρ.condKernel]
  have hψmap : μ.map ψ = p.fst ⊗ₘ (p.condKernel ×ₖ Kernel.const B Γ) := by
    change μ.map (fun z : Ω => (r (z.1.1.1,z.2),z.1.1.2,z.1.2)) = _
    rw [lower_position_realization_law ρ ν hr,← compProd_prod_gaussian,
      p.disintegrate p.condKernel]
    rfl
  have hUp : Integrable (fun z : T => z.2) (ρ.fst ⊗ₘ ρ.condKernel) := by
    rwa [ρ.disintegrate ρ.condKernel]
  have hLow : Integrable (fun z : B×E => z.2) (p.fst ⊗ₘ p.condKernel) := by
    rw [p.disintegrate p.condKernel]
    exact (integrable_map_measure measurable_snd.stronglyMeasurable.aestronglyMeasurable
      (lower_measurable (E:=E) hr).aemeasurable).2 (hX.comp_fst ν)
  exact ⟨heatScore_from_realization μ ρ.fst ρ.condKernel hφ hφmap hUp hv,
    heatScore_from_realization μ p.fst p.condKernel hψ hψmap hLow hv⟩


/-- Normalized position score projection, retaining the reference
spatial score in both observations. The reference can be the physical
`μ` score, or any integrable score depending only on that same position. -/
theorem position_relative_conditional_projection (ρ : Measure T) [IsProbabilityMeasure ρ]
    (ν : Measure F) [IsProbabilityMeasure ν] {v : ℝ} (hv : 0<v)
    {r : A×F → B} (hr : Measurable r) (hX : Integrable (Prod.snd : T → E) ρ)
    {s : E → E} (hs : StronglyMeasurable s)
    (hsi : Integrable (fun z : T×E => s (upperRead v z).2) (ρ.prod Γ)) :
    let μ := (ρ.prod Γ).prod ν
    let p := lowerLatentLaw ρ ν r
    letI : IsProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff
      (lower_measurable (E:=E) hr).aemeasurable).2 inferInstance
    let U := upperRead v ∘ (Prod.fst : Ω → T×E)
    let D := fun z : Ω => lowerRead r (U z,z.2)
    μ[fun z => logDensityScore (ρ.condKernel (U z).1) v (U z).2-s (U z).2 |
        (inferInstance : MeasurableSpace (B×E)).comap D] =ᵐ[μ]
      fun z => logDensityScore (p.condKernel (D z).1) v (D z).2-s (D z).2 := by
  intro μ p U D
  let : IsProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff
    (lower_measurable (E:=E) hr).aemeasurable).2 inferInstance
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hD : Measurable D :=
    (lower_measurable hr).comp (((upper_measurable v).comp measurable_fst).prodMk measurable_snd)
  let m' := (inferInstance : MeasurableSpace (B×E)).comap D
  let f : T×E → E := fun z => -(Real.sqrt v)⁻¹ • z.2
  have hG : Integrable (id : E → E) Γ := IsGaussian.integrable_id
  have hfi : Integrable f (ρ.prod Γ) := (hG.comp_snd ρ).smul _
  obtain ⟨hU,hL⟩ := position_absolute_conditionals ρ ν hv hr hX
  have hT := position_mark_projection ρ ν v hr hfi
  let fU := fun z : Ω => logDensityScore (ρ.condKernel (U z).1) v (U z).2
  let fL := fun z : Ω => logDensityScore (p.condKernel (D z).1) v (D z).2
  have hP : μ[fU | m'] =ᵐ[μ] fL :=
    (condExp_congr_ae hU.symm).trans (hT.trans hL)
  have hUi : Integrable fU μ := integrable_condExp.congr hU
  let g : Ω → E := fun z => s (D z).2
  have hgi : Integrable g μ := hsi.comp_fst ν
  have hgM : StronglyMeasurable[m'] g :=
    (hs.comp_measurable measurable_snd).comp_measurable
      (measurable_iff_comap_le.mpr le_rfl :
        @Measurable _ _ m' _ D)
  have hGCe := condExp_of_stronglyMeasurable hD.comap_le hgM hgi
  have hSub := condExp_sub hUi hgi m'
  rw [hGCe] at hSub
  exact hSub.trans (hP.sub (ae_eq_refl _))



set_option maxHeartbeats 600000 in
/-- The independent standard complement of a sufficient moving-column
readout contributes no position score. This is an equality of canonical
heat-fibre scores, not an assumed factorization of derivatives. -/
theorem independent_complement_position_score
    (ρ : Measure T) [IsProbabilityMeasure ρ] (ν : Measure F) [IsProbabilityMeasure ν]
    {v : ℝ} (hv : 0<v) (hX : Integrable (Prod.snd : T → E) ρ) :
    let μ := (ρ.prod Γ).prod ν
    let p := lowerLatentLaw ρ ν (id : A×F → A×F)
    letI : IsProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff
      (lower_measurable (E:=E) (measurable_id : Measurable (id : A×F → A×F))).aemeasurable).2 inferInstance
    ∀ᵐ z : Ω ∂μ,
      logDensityScore (p.condKernel (z.1.1.1,z.2)) v (upperRead v z.1).2 =
      logDensityScore (ρ.condKernel z.1.1.1) v (upperRead v z.1).2 := by
  intro μ p
  let : IsProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff
    (lower_measurable (E:=E) (measurable_id : Measurable (id : A×F → A×F))).aemeasurable).2 inferInstance
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let U := upperRead v ∘ (Prod.fst : Ω → T×E)
  let D' : Ω → (A×F)×E := fun z => (((U z).1,z.2),(U z).2)
  have hm : Measurable D' :=
    (lower_measurable (E:=E) (measurable_id : Measurable (id : A×F → A×F))).comp
      (((upper_measurable v).comp measurable_fst).prodMk measurable_snd)
  let m := (inferInstance : MeasurableSpace ((A×F)×E)).comap D'
  let f : T×E → E := fun z => -(Real.sqrt v)⁻¹ • z.2
  have hG : Integrable (id : E → E) Γ := IsGaussian.integrable_id
  have hfi : Integrable f (ρ.prod Γ) := (hG.comp_snd ρ).smul _
  obtain ⟨hU,hL⟩ := position_absolute_conditionals ρ ν hv
    (measurable_id : Measurable (id : A×F → A×F)) hX
  have hT := position_mark_projection ρ ν v
    (measurable_id : Measurable (id : A×F → A×F)) hfi
  let fU := fun z : Ω => logDensityScore (ρ.condKernel (U z).1) v (U z).2
  let fL := fun z : Ω => logDensityScore (p.condKernel (D' z).1) v (D' z).2
  have hP : μ[fU | m] =ᵐ[μ] fL :=
    (condExp_congr_ae hU.symm).trans (hT.trans hL)
  have hUi : Integrable fU μ := integrable_condExp.congr hU
  have hR : Measurable (fun z : (A×F)×E => (z.1.1,z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hM : StronglyMeasurable[m] fU :=
    ((ColdStartV13.RetainedHeatNoiseScore.measurable_conditional_logScore ρ.condKernel hv).comp_measurable hR).comp_measurable
      (measurable_iff_comap_le.mpr le_rfl : @Measurable _ _ m _ D')
  have hC := condExp_of_stronglyMeasurable hm.comap_le hM hUi
  exact hP.symm.trans (Filter.Eventually.of_forall fun z => congrFun hC z)

/-- Literal spare-only observation from the manuscript: keep all retained
data, attenuate the spare with gain θ and an independent standard row. -/
def spareAttenuated (θ : ℝ) (z : (A×E)×E) : A×E :=
  (z.1.1,θ • z.1.2+Real.sqrt (1-θ^2) • z.2)

theorem spareAttenuated_measurable (θ : ℝ) :
    Measurable (spareAttenuated (A:=A) (E:=E) θ) := by
  refine (measurable_fst.comp measurable_fst).prodMk ?_
  have h : Continuous (fun z : E×E => θ • z.1+Real.sqrt (1-θ^2) • z.2) := by fun_prop
  exact h.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

theorem spare_relative_conditional_projection
    (ρ : Measure ((A×E)×E)) [IsProbabilityMeasure ρ]
    {v : ℝ} (hv : 0<v) (θ : ℝ) (hX : Integrable (Prod.snd : (A×E)×E → E) ρ)
    {s : E → E} (hs : StronglyMeasurable s)
    (hsi : Integrable (fun z : ((A×E)×E)×E => s (upperRead v z).2) (ρ.prod Γ)) :
    let μ := (ρ.prod Γ).prod Γ
    let p := lowerLatentLaw ρ Γ (spareAttenuated θ)
    letI : IsProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff
      (lower_measurable (E:=E) (spareAttenuated_measurable (A:=A) (E:=E) θ)).aemeasurable).2 inferInstance
    let U := upperRead v ∘ (Prod.fst : (((A×E)×E)×E)×E → ((A×E)×E)×E)
    let D := fun z : (((A×E)×E)×E)×E => lowerRead (spareAttenuated θ) (U z,z.2)
    μ[fun z => logDensityScore (ρ.condKernel (U z).1) v (U z).2-s (U z).2 |
        (inferInstance : MeasurableSpace ((A×E)×E)).comap D] =ᵐ[μ]
      fun z => logDensityScore (p.condKernel (D z).1) v (D z).2-s (D z).2 :=
  position_relative_conditional_projection ρ Γ hv (spareAttenuated_measurable θ) hX hs hsi

open ColdStartV13.HeatEquation in
/-- In a canonical heat-fibre joint density every retained marginal or
independent complement density is constant along the spatial derivative.
Thus the heat-fibre relative score is the position derivative of the
same joint density against its normalized spatial reference. -/
theorem relative_position_score_factor (κ : Measure E) [IsProbabilityMeasure κ]
    {v c : ℝ} (hv : 0<v) (hc : 0<c) {q : E → ℝ}
    (hq : Differentiable ℝ q) (hqPos : ∀ x, 0<q x) (x : E) :
    letI : CompleteSpace E := FiniteDimensional.complete ℝ E
    gradient (fun x' => Real.log (c*density κ v x'/q x')) x =
      logDensityScore κ v x-gradient (fun x' => Real.log (q x')) x := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hd := gaussian_density_contDiff_pos κ hv
  have hs : DifferentiableAt ℝ (fun y => Real.log (density κ v y)) x :=
    (Real.differentiableAt_log (hd.2 x).ne').comp x
      ((hd.1.differentiable (by simp)) x)
  have hs' : DifferentiableAt ℝ (fun y => Real.log (q y)) x :=
    (Real.differentiableAt_log (hqPos x).ne').comp x (hq x)
  have he : (fun y => Real.log (c*density κ v y/q y)) =
      ((fun _ : E => Real.log c)+(fun y => Real.log (density κ v y))) -
        (fun y => Real.log (q y)) := by
    funext y
    rw [Real.log_div (mul_ne_zero hc.ne' (hd.2 y).ne') (hqPos y).ne',
      Real.log_mul hc.ne' (hd.2 y).ne']
    rfl
  change (toDual ℝ E).symm (fderiv ℝ _ x) =
    (toDual ℝ E).symm (fderiv ℝ (fun y => Real.log (density κ v y)) x)-
      (toDual ℝ E).symm (fderiv ℝ (fun y => Real.log (q y)) x)
  rw [he, fderiv_sub ((differentiableAt_const _).add hs) hs', fderiv_add (differentiableAt_const _) hs,
    (hasFDerivAt_const (Real.log c) x).fderiv, zero_add, map_sub]


end
end ColdStartV13.VisitRetainedPositionProjection
