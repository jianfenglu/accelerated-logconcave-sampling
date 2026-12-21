import ColdStartV13.FreshReadoutLoss
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! Actual path evaluation of Bochner primitives in L². Evaluation at
an individual tape is not a bounded operator on L²; instead test
against every measurable subset of the tape space. The bounded
set-integral operators commute with the time integral and Fubini
identifies their values on the original joint measurable path. -/
namespace ColdStartV13.FreshBanachPrimitive
open MeasureTheory Set Filter Function
open scoped ENNReal Interval
noncomputable section

variable {Ω α E : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩

omit [NormedSpace ℝ E] in
private theorem integral_norm_le_norm_L2 (H : Measure Ω) [IsProbabilityMeasure H]
    (x : Lp E 2 H) : (∫ ω, ‖x ω‖ ∂H)≤‖x‖ := by
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable x),
    ← eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable x),Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top x) (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

/-- Testing on a measurable event has operator norm at most one. -/
def tapeSetIntegral (H : Measure Ω) [IsProbabilityMeasure H] (S : Set Ω) :
    Lp E 2 H →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ ω in S, f ω ∂H
      map_add' := fun x y => by
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add x y))]
        exact integral_add ((Lp.memLp x).integrable (by norm_num)).integrableOn
          ((Lp.memLp y).integrable (by norm_num)).integrableOn
      map_smul' := fun c x => by
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c x))]
        exact integral_smul c (fun ω => x ω) }
    1 (fun f => calc
      _ ≤ ∫ ω in S, ‖f ω‖ ∂H := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, ‖f ω‖ ∂H := setIntegral_le_integral
        ((Lp.memLp f).integrable (by norm_num)).norm (Eventually.of_forall (fun _ => norm_nonneg _))
      _ ≤ 1*‖f‖ := by simpa only [one_mul] using integral_norm_le_norm_L2 H f)

theorem norm_tapeSetIntegral (H : Measure Ω) [IsProbabilityMeasure H] (S : Set Ω) :
    ‖tapeSetIntegral (E:=E) H S‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

variable [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The L²-valued curve controls the joint L¹ norm of its original representatives. -/
theorem integrable_actual_path (H : Measure Ω) [IsProbabilityMeasure H]
    (ν : Measure α) [SFinite ν] (F : α→Lp E 2 H) (f : α→Ω→E)
    (hF : Integrable F ν) (hf : AEStronglyMeasurable (uncurry f) (ν.prod H))
    (hrepr : ∀ᵐ t ∂ν, ⇑(F t) =ᵐ[H] f t) :
    Integrable (uncurry f) (ν.prod H) := by
  apply (integrable_prod_iff hf).mpr
  constructor
  · filter_upwards [hrepr] with t ht
    exact ((Lp.memLp (F t)).integrable (by norm_num)).congr ht
  · refine hF.norm.mono' hf.norm.integral_prod_right' ?_
    filter_upwards [hrepr] with t ht
    change ‖∫ y, ‖f t y‖ ∂H‖ ≤ ‖F t‖
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    have hEq : (∫ y, ‖f t y‖ ∂H) = ∫ y, ‖F t y‖ ∂H :=
      integral_congr_ae (ht.symm.mono (fun _ h => congrArg norm h))
    rw [hEq]
    exact integral_norm_le_norm_L2 H (F t)

/-- Joint multiplication or a change of the clock law may already be
incorporated in f and ν. An L²-valued integrable curve plus joint
measurability of its actual representatives gives the pathwise
primitive, as an almost-everywhere identity on the original tape. -/
theorem coe_integral_ae (H : Measure Ω) [IsProbabilityMeasure H]
    (ν : Measure α) [SFinite ν] (F : α→Lp E 2 H) (f : α→Ω→E)
    (hF : Integrable F ν) (hf : AEStronglyMeasurable (uncurry f) (ν.prod H))
    (hrepr : ∀ᵐ t ∂ν, ⇑(F t) =ᵐ[H] f t) :
    ⇑(∫ t, F t ∂ν) =ᵐ[H] fun ω => ∫ t, f t ω ∂ν := by
  have hProd := integrable_actual_path H ν F f hF hf hrepr
  have hL : Integrable (⇑(∫ t, F t ∂ν)) H := (Lp.memLp _).integrable (by norm_num)
  have hR : Integrable (fun ω => ∫ t, f t ω ∂ν) H := hProd.integral_prod_right
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hL hR fun S _ _ => ?_
  have hSub : Integrable (uncurry f) (ν.prod (H.restrict S)) := by
    have hh := (Measure.prod_restrict (μ:=ν) (ν:=H) univ S)
    rw [Measure.restrict_univ] at hh
    rw [hh]
    exact hProd.restrict
  change tapeSetIntegral H S (∫ t, F t ∂ν) = _
  rw [← (tapeSetIntegral H S).integral_comp_comm hF,← integral_integral_swap hSub]
  apply integral_congr_ae
  filter_upwards [hrepr] with t ht
  exact integral_congr_ae (ae_restrict_of_ae ht)

/-- The original signed interval orientation is preserved. -/
theorem coe_interval_ae (H : Measure Ω) [IsProbabilityMeasure H]
    (a b : ℝ) (F : ℝ→Lp E 2 H) (f : ℝ→Ω→E)
    (hF : IntervalIntegrable F volume a b)
    (hf : AEStronglyMeasurable (uncurry f) ((volume.restrict (uIoc a b)).prod H))
    (hrepr : ∀ᵐ t ∂volume.restrict (uIoc a b), ⇑(F t) =ᵐ[H] f t) :
    ⇑(∫ t in a..b, F t) =ᵐ[H] fun ω => ∫ t in a..b, f t ω := by
  have hh := coe_integral_ae H _ F f (intervalIntegrable_iff.mp hF) hf hrepr
  rcases le_or_gt a b with hab | hba
  · simp only [uIoc_of_le hab,intervalIntegral.integral_of_le hab] at hh ⊢
    exact hh
  · simp only [uIoc_of_ge hba.le] at hh
    simp only [intervalIntegral.integral_of_ge hba.le]
    exact (Lp.coeFn_neg _).trans hh.neg

/-- Integrate two clock coordinates jointly, so no choice of time-wise
representatives has to hold on a single full-measure tape set. -/
theorem coe_iterated_integral_ae {β : Type*} [MeasurableSpace β]
    (H : Measure Ω) [IsProbabilityMeasure H] (ν : Measure α) (η : Measure β)
    [SFinite ν] [SFinite η] (F : α→β→Lp E 2 H) (f : α→β→Ω→E)
    (hF : Integrable (uncurry F) (ν.prod η))
    (hf : AEStronglyMeasurable (uncurry (uncurry f)) ((ν.prod η).prod H))
    (hrepr : ∀ᵐ z ∂ν.prod η, ⇑(F z.1 z.2) =ᵐ[H] f z.1 z.2) :
    ⇑(∫ t, ∫ y, F t y ∂η ∂ν) =ᵐ[H] fun ω => ∫ t, ∫ y, f t y ω ∂η ∂ν := by
  have hProd := integrable_actual_path H (ν.prod η) (uncurry F) (uncurry f) hF hf hrepr
  rw [integral_integral hF]
  filter_upwards [coe_integral_ae H (ν.prod η) (uncurry F) (uncurry f) hF hf hrepr,
    hProd.prod_left_ae] with ω hω hS
  have hi : Integrable (uncurry (fun t y => f t y ω)) (ν.prod η) := hS
  exact hω.trans (integral_integral hi).symm

/-- Weighted continuous one-coordinate source primitive, including
the reverse interval needed below the angular midpoint. -/
theorem coe_weighted_interval_ae (H : Measure Ω) [IsProbabilityMeasure H]
    (a b : ℝ) (w : ℝ→ℝ) (F : ℝ→Lp E 2 H) (f : ℝ→Ω→E)
    (hw : ContinuousOn w (uIcc a b)) (hF : ContinuousOn F (uIcc a b))
    (hf : AEStronglyMeasurable (uncurry f) ((volume.restrict (uIoc a b)).prod H))
    (hrepr : ∀ᵐ t ∂volume.restrict (uIoc a b), ⇑(F t) =ᵐ[H] f t) :
    ⇑(∫ t in a..b, w t • F t) =ᵐ[H] fun ω => ∫ t in a..b, w t • f t ω := by
  refine coe_interval_ae H a b _ _ ((hw.smul hF).intervalIntegrable) ?_ ?_
  · exact ((hw.aestronglyMeasurable measurableSet_uIcc).mono_measure
      (Measure.restrict_mono uIoc_subset_uIcc le_rfl) |>.comp_fst).smul hf
  · filter_upwards [hrepr] with t ht
    exact (Lp.coeFn_smul (w t) (F t)).trans
      (ht.mono (fun _ h => congrArg (fun x : E => w t • x) h))

/-- Weighted two-clock primitive over [0,u] × [0,v], in particular the
angular derivative primitive for the first exact skew row. -/
theorem coe_weighted_two_clock_ae (H : Measure Ω) [IsProbabilityMeasure H]
    {u v : ℝ} (hu : 0≤u) (hv : 0≤v)
    (w : ℝ→ℝ) (F : ℝ→ℝ→Lp E 2 H) (f : ℝ→ℝ→Ω→E)
    (hw : ContinuousOn w (Icc 0 v))
    (hF : ContinuousOn (uncurry F) (Icc 0 u ×ˢ Icc 0 v))
    (hf : AEStronglyMeasurable (uncurry (uncurry f))
      (((volume.restrict (Ioc 0 u)).prod (volume.restrict (Ioc 0 v))).prod H))
    (hrepr : ∀ᵐ z ∂(volume.restrict (Ioc 0 u)).prod (volume.restrict (Ioc 0 v)),
      ⇑(F z.1 z.2) =ᵐ[H] f z.1 z.2) :
    ⇑(∫ t in (0:ℝ)..u, ∫ y in (0:ℝ)..v, w y • F t y) =ᵐ[H]
      fun ω => ∫ t in (0:ℝ)..u, ∫ y in (0:ℝ)..v, w y • f t y ω := by
  let ν := volume.restrict (Ioc (0:ℝ) u)
  let η := volume.restrict (Ioc (0:ℝ) v)
  simp only [intervalIntegral.integral_of_le hu,intervalIntegral.integral_of_le hv]
  refine coe_iterated_integral_ae H ν η (fun t y => w y • F t y)
    (fun t y ω => w y • f t y ω) ?_ ?_ ?_
  · have hw' : ContinuousOn (fun q : ℝ×ℝ => w q.2) (Icc 0 u ×ˢ Icc 0 v) :=
      hw.comp continuous_snd.continuousOn (fun _ h => h.2)
    have hi := (hw'.smul hF).integrableOn_compact (μ:=volume.prod volume)
      (isCompact_Icc.prod isCompact_Icc)
    rw [show ν.prod η = (volume.prod volume).restrict (Ioc 0 u ×ˢ Ioc 0 v) from
      Measure.prod_restrict _ _]
    exact hi.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  · have hwm : AEStronglyMeasurable w η :=
      (hw.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    exact hwm.comp_snd.comp_fst.smul hf
  · filter_upwards [hrepr] with z hz
    exact (Lp.coeFn_smul (w z.2) (F z.1 z.2)).trans
      (hz.mono (fun _ h => congrArg (fun x : E => w z.2 • x) h))

section Readout
open ColdStartV13.FreshReadoutLoss
omit [CompleteSpace E] [NormedSpace ℝ E] in
private theorem eval_add (H : Measure Ω) (f g : Lp E 2 H) {a b : Ω→E}
    (hf : ⇑f=ᵐ[H] a) (hg : ⇑g=ᵐ[H] b) : ⇑(f+g)=ᵐ[H] fun ω => a ω+b ω :=
  (Lp.coeFn_add f g).trans (hf.add hg)

omit [CompleteSpace E] [NormedSpace ℝ E] in
private theorem eval_sub (H : Measure Ω) (f g : Lp E 2 H) {a b : Ω→E}
    (hf : ⇑f=ᵐ[H] a) (hg : ⇑g=ᵐ[H] b) : ⇑(f-g)=ᵐ[H] fun ω => a ω-b ω :=
  (Lp.coeFn_sub f g).trans (hf.sub hg)

omit [CompleteSpace E] in
private theorem eval_smul (H : Measure Ω) (c : ℝ) (f : Lp E 2 H) {a : Ω→E}
    (hf : ⇑f=ᵐ[H] a) : ⇑(c • f)=ᵐ[H] fun ω => c • a ω :=
  (Lp.coeFn_smul c f).trans (hf.mono (fun _ h => congrArg (fun x : E => c • x) h))

omit [CompleteSpace E] in
/-- The actual affine source row commutes with the finite family of
primitive representatives. This is a statement about genuine L²
elements, not a bounded point-evaluation map. -/
theorem coe_localRead_ae (H : Measure Ω) (r t θ δ ψ : ℝ)
    (X W G D₀ D₁ Dv Du Gd Zv : Lp E 2 H)
    (X' W' G' D₀' D₁' Dv' Du' Gd' Zv' : Ω→E)
    (hX : ⇑X=ᵐ[H] X') (hW : ⇑W=ᵐ[H] W') (hG : ⇑G=ᵐ[H] G')
    (h₀ : ⇑D₀=ᵐ[H] D₀') (h₁ : ⇑D₁=ᵐ[H] D₁') (hv : ⇑Dv=ᵐ[H] Dv')
    (hu : ⇑Du=ᵐ[H] Du') (hg : ⇑Gd=ᵐ[H] Gd') (hz : ⇑Zv=ᵐ[H] Zv') :
    ⇑(localRead r t θ δ ψ X W G D₀ D₁ Dv Du Gd Zv) =ᵐ[H] fun ω =>
      localRead r t θ δ ψ (X' ω) (W' ω) (G' ω) (D₀' ω) (D₁' ω) (Dv' ω) (Du' ω) (Gd' ω) (Zv' ω) := by
  unfold localRead
  refine eval_add H _ _ (eval_add H _ _ hX (eval_smul H _ _ ?_)) (eval_smul H _ _ ?_)
  · exact eval_sub H _ _ (eval_add H _ _ hW (eval_smul H _ _
      (eval_sub H _ _ (eval_sub H _ _ h₁ h₀) hv))) (eval_smul H _ _ hu)
  · exact eval_add H _ _ (eval_add H _ _ hG (eval_smul H _ _ hg)) (eval_smul H _ _ hz)

end Readout

end
end ColdStartV13.FreshBanachPrimitive

#print axioms ColdStartV13.FreshBanachPrimitive.coe_integral_ae
#print axioms ColdStartV13.FreshBanachPrimitive.coe_interval_ae
#print axioms ColdStartV13.FreshBanachPrimitive.coe_weighted_interval_ae
#print axioms ColdStartV13.FreshBanachPrimitive.coe_weighted_two_clock_ae
#print axioms ColdStartV13.FreshBanachPrimitive.coe_localRead_ae
