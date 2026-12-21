import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Monotone quantile transport for one scalar conditional fiber -/
namespace ColdStartV13.PositiveQuantile

open Filter Set MeasureTheory
open scoped Topology ENNReal

noncomputable section

def cumulative (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Iic x, f y ∂volume

theorem cumulative_hasDerivAt {f : ℝ → ℝ} (hi : Integrable f volume)
    (hc : Continuous f) (x : ℝ) : HasDerivAt (cumulative f) (f x) x := by
  have h := intervalIntegral.integral_hasDerivAt_right (a:=0)
    (hi.intervalIntegrable (a:=0) (b:=x)) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  convert h.const_add (cumulative f 0) using 1
  funext y
  have he := intervalIntegral.integral_Iic_sub_Iic
    (a:=0) (b:=y) hi.integrableOn hi.integrableOn
  change cumulative f y - cumulative f 0 = _ at he
  linarith only [he]

theorem cumulative_strictMono {f : ℝ → ℝ} (hi : Integrable f volume)
    (hc : Continuous f) (hn : ∀ x, 0 < f x) : StrictMono (cumulative f) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(cumulative_hasDerivAt hi hc x).deriv]
  exact hn x

theorem cumulative_continuous {f : ℝ → ℝ} (hi : Integrable f volume)
    (hc : Continuous f) : Continuous (cumulative f) :=
  continuous_iff_continuousAt.mpr fun x => (cumulative_hasDerivAt hi hc x).continuousAt

theorem cumulative_atBot (f : ℝ → ℝ) : Tendsto (cumulative f) atBot (𝓝 0) :=
  tendsto_integral_Iic_zero tendsto_id

theorem cumulative_atTop {f : ℝ → ℝ} (hi : Integrable f volume)
    (hz : ∫ x, f x ∂volume = 1) : Tendsto (cumulative f) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => ∫ y in Ioi x, f y ∂volume) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  convert h.const_sub (1:ℝ) using 1
  · funext x
    have he := integral_add_compl (s:=Iic x) measurableSet_Iic hi
    rw [Set.compl_Iic, hz] at he
    unfold cumulative
    linarith only [he]
  · simp

theorem cumulative_mem {f : ℝ → ℝ} (hi : Integrable f volume) (hc : Continuous f)
    (hn : ∀ x, 0 < f x) (hz : ∫ x, f x ∂volume = 1) (x : ℝ) :
    cumulative f x ∈ Ioo (0:ℝ) 1 := by
  have hf₀ (y : ℝ) : 0 ≤ cumulative f y :=
    integral_nonneg (fun z => (hn z).le)
  have hf₁ (y : ℝ) : cumulative f y ≤ 1 := by
    have h := integral_add_compl (s:=Iic y) measurableSet_Iic hi
    rw [Set.compl_Iic,hz] at h
    have hp : 0 ≤ ∫ z in Ioi y, f z ∂volume := integral_nonneg fun z => (hn z).le
    unfold cumulative
    linarith only [h,hp]
  have hm := cumulative_strictMono hi hc hn
  refine ⟨(hf₀ (x-1)).trans_lt (hm (by linarith)),(hm (show x < x+1 by linarith)).trans_le (hf₁ (x+1))⟩

theorem cumulative_surj {f : ℝ → ℝ} (hi : Integrable f volume) (hc : Continuous f)
    (hn : ∀ x, 0 < f x) (hz : ∫ x, f x ∂volume = 1) :
    Function.Surjective (fun x => (⟨cumulative f x,cumulative_mem hi hc hn hz x⟩ : Ioo (0:ℝ) 1)) := by
  intro y
  obtain ⟨a,ha⟩ := ((cumulative_atBot f).eventually_lt_const y.prop.1).exists
  obtain ⟨b,hb⟩ := ((cumulative_atTop hi hz).eventually_const_lt y.prop.2).exists
  have hm := cumulative_strictMono hi hc hn
  have hab := hm.le_iff_le.mp (ha.le.trans hb.le)
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc hab
    (cumulative_continuous hi hc).continuousOn (show y.val ∈ Icc (cumulative f a) (cumulative f b) from ⟨ha.le,hb.le⟩)
  exact ⟨x,Subtype.ext hx⟩

def coordinateIso {f : ℝ → ℝ} (hi : Integrable f volume) (hc : Continuous f)
    (hn : ∀ x, 0 < f x) (hz : ∫ x, f x ∂volume = 1) : ℝ ≃o Ioo (0:ℝ) 1 :=
  StrictMono.orderIsoOfSurjective _ (cumulative_strictMono hi hc hn) (cumulative_surj hi hc hn hz)

variable {f g : ℝ → ℝ}

def rearrange
    (hf : Integrable f volume) (hfc : Continuous f) (hfp : ∀ x, 0 < f x)
    (hfz : ∫ x, f x ∂volume = 1)
    (hg : Integrable g volume) (hgc : Continuous g) (hgp : ∀ x, 0 < g x)
    (hgz : ∫ x, g x ∂volume = 1) : ℝ ≃o ℝ :=
  (coordinateIso hf hfc hfp hfz).trans ((coordinateIso hg hgc hgp hgz).symm)

theorem rearrange_cumulative
    (hf : Integrable f volume) (hfc : Continuous f) (hfp : ∀ x, 0 < f x)
    (hfz : ∫ x, f x ∂volume = 1)
    (hg : Integrable g volume) (hgc : Continuous g) (hgp : ∀ x, 0 < g x)
    (hgz : ∫ x, g x ∂volume = 1) (x : ℝ) :
    cumulative g (rearrange hf hfc hfp hfz hg hgc hgp hgz x) = cumulative f x := by
  let F := coordinateIso hf hfc hfp hfz
  let G := coordinateIso hg hgc hgp hgz
  exact congrArg Subtype.val (G.apply_symm_apply (F x))

theorem rearrange_derivative
    (hf : Integrable f volume) (hfc : Continuous f) (hfp : ∀ x, 0 < f x)
    (hfz : ∫ x, f x ∂volume = 1)
    (hg : Integrable g volume) (hgc : Continuous g) (hgp : ∀ x, 0 < g x)
    (hgz : ∫ x, g x ∂volume = 1) (x : ℝ) :
    let T := rearrange hf hfc hfp hfz hg hgc hgp hgz
    HasDerivAt (T : ℝ → ℝ) (f x / g (T x)) x := by
  intro T
  apply HasDerivAt.of_comp_left T.continuous.continuousAt
    (cumulative_hasDerivAt hg hgc (T x)) (cumulative_hasDerivAt hf hfc x) (hgp _).ne'
  exact Filter.Eventually.of_forall (rearrange_cumulative hf hfc hfp hfz hg hgc hgp hgz)

theorem rearrange_map
    (hf : Integrable f volume) (hfc : Continuous f) (hfp : ∀ x, 0 < f x)
    (hfz : ∫ x, f x ∂volume = 1)
    (hg : Integrable g volume) (hgc : Continuous g) (hgp : ∀ x, 0 < g x)
    (hgz : ∫ x, g x ∂volume = 1) :
    let T := rearrange hf hfc hfp hfz hg hgc hgp hgz
    ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f x))).map T =
      (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (g x)) := by
  intro T
  let μ := (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f x))
  let ν := (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (g x))
  have hμ : IsProbabilityMeasure μ := by
    constructor
    dsimp only [μ]
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall fun x => (hfp x).le),
      hfz,ENNReal.ofReal_one]
  have hT : Measurable (T : ℝ → ℝ) := T.continuous.measurable
  change μ.map T = ν
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply hT measurableSet_Iic,T.preimage_Iic]
  dsimp only [μ,ν]
  rw [withDensity_apply _ measurableSet_Iic,
    withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn
      (Filter.Eventually.of_forall fun y => (hfp y).le),
    ← ofReal_integral_eq_lintegral_ofReal hg.integrableOn
      (Filter.Eventually.of_forall fun y => (hgp y).le)]
  congr 1
  change cumulative f (T.symm x) = cumulative g x
  rw [← rearrange_cumulative hf hfc hfp hfz hg hgc hgp hgz (T.symm x)]
  change cumulative g (T (T.symm x)) = _
  rw [T.apply_symm_apply]

end
end ColdStartV13.PositiveQuantile
