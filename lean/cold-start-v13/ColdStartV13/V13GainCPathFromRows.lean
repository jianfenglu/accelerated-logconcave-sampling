import ColdStartV13.V13GainCPathPaddedIdentity
import ColdStartV13.V13GainCPathRowTypes
import ColdStartV13.V13GainCFirstIntegrand
import ColdStartV13.V13GainCPadding
import ColdStartV13.V13GainCAngularPath

/-! Exact angular C spatial derivative from its actual B and H rows. -/
namespace ColdStartV13.V13GainCPathFromRows

open Set MeasureTheory Filter ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.V13GainPhysicalC
open ColdStartV13.V13GainCOrderedPhysical ColdStartV13.V13GainCAngularPath
open ColdStartV13.V13GainCPadding ColdStartV13.V13GainCFirstCalculus
open ColdStartV13.V13GainCFirstPrefix ColdStartV13.V13GainCFirstMeas
open ColdStartV13.V13GainCFirstIntegrand ColdStartV13.V13GainCFirstAssemble
open ColdStartV13.V13GainBoundedInverse ColdStartV13.VisitGrid ColdStartV13.VisitShift
open private ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator from ColdStartV13.V13GainCOrderedPhysical
open private ColdStartV13.V13GainCOrderedPhysical.prefix_stronglyMeasurable from ColdStartV13.V13GainCOrderedPhysical
open private ColdStartV13.V13GainCOrderedPhysical.ordered_dg_meas from ColdStartV13.V13GainCOrderedPhysical

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 750000 in
theorem originalAngularC_first {r R L t θ a : ℝ}
    (hr : 0≤r) (hr₁ : r≤1) (hρ : 0<radial t θ) (ha : 0≤a) (ha₁ : a≤1/128)
    (hL : 2≤L) (geom : Geometry R L t θ)
    (B₀ : Joint (ι:=ι)→ℝ→Joint (ι:=ι)→L[ℝ]V ι)
    (H₀ : Joint (ι:=ι)→ℝ→V ι→L[ℝ]V ι)
    (hh : AngularRows a r (radial t θ) B₀ H₀) (x : Joint (ι:=ι)) :
    DifferentiableAt ℝ (originalAngularC r R L t θ B₀ H₀) x ∧
      firstCuts (radial t θ) (originalAngularC r R L t θ B₀ H₀) x (L^10) := by
  let ρ := radial t θ
  let μ := observationMeasure
  let dg := orderedDg (ι:=ι) t θ
  let Dg := fun s=>padGain (dg s)
  let B := fun s y=>padRead (B₀ y s)
  let H := fun s y=>padPhysical (H₀ y s)
  let J := fun s (y : Joint (ι:=ι))=>prefixInverse μ r Dg (fun t=>B t y) s
  let h := (ρ^2)⁻¹ • angularTangent (ι:=ι) R L
  let M := (inj (ι:=ι)).comp h.adjoint
  have hhn : ‖h‖≤2/L := angularTangent_norm geom
  have hM : ‖M‖≤2/L := calc
    _ ≤ ‖inj (ι:=ι)‖*‖h.adjoint‖ := opNorm_comp_le _ _
    _ ≤ 1*(2/L) := mul_le_mul inj_norm_le
      (by simpa only [LinearIsometryEquiv.norm_map] using hhn) (norm_nonneg _) zero_le_one
    _ = _ := by ring
  have hhP : ‖padGain h‖≤2/L :=
    (opNorm_comp_le _ _).trans ((mul_le_mul hhn proj_norm_le (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
  have hdg : StronglyMeasurable dg := ColdStartV13.V13GainCOrderedPhysical.ordered_dg_meas t θ
  have hDg : StronglyMeasurable Dg :=
    ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator hdg stronglyMeasurable_const
  have ht : |t|≤1 := by rw [abs_of_nonneg geom.time_lo]; exact geom.time_hi.trans geom.endpoint_bounds.2.1
  have hθ : |θ|≤1 := geom.angle.trans (by
    apply (div_le_one (by linarith : 0<L)).mpr
    nlinarith [geom.ratio_pos,geom.ratio_hi,geom.precision])
  obtain ⟨hdgI,hdgMass⟩ := ordered_dg_mass (ι:=ι) t θ ht hθ
  have hdle (s : ℝ) : ‖Dg s‖≤‖dg s‖ :=
    (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) proj_norm_le)
  have hi : Integrable (fun t=>‖Dg t‖) μ :=
    hdgI.mono' hDg.norm.aestronglyMeasurable (Eventually.of_forall fun s=>by simpa using hdle s)
  have hm : (∫ t,‖Dg t‖ ∂μ)≤2 := (integral_mono hi hdgI hdle).trans hdgMass
  let _ : SFinite μ := by unfold μ observationMeasure; infer_instance
  have hU (s : ℝ) (y : Joint (ι:=ι)) : ‖prefixOperator μ r Dg (fun t=>B t y) s‖≤1/2 := calc
    _ ≤ r*(32*a*r)*2 := prefixOperator_norm_le hr (by positivity) Dg (fun t=>B t y)
      s hi hm (fun t=>hh.b_norm t y)
        (ColdStartV13.V13GainCOrderedPhysical.sm_comp_operator hDg (hh.b_meas y)).aestronglyMeasurable
    _ ≤ 1*(32*(1/128:ℝ)*1)*2 := by gcongr
    _ = _ := by norm_num
  have hJm (y : Joint (ι:=ι)) : StronglyMeasurable (fun t=>J t y) :=
    ColdStartV13.V13GainCOrderedPhysical.prefix_stronglyMeasurable r Dg
      (fun t=>B t y) hDg (hh.b_meas y) (fun s=>(hU s y).trans_lt (by norm_num))
  have hJD (y : Joint (ι:=ι)) : StronglyMeasurable (fun t=>fderiv ℝ (J t) y) :=
    sm_fderiv_prefixInverse (by positivity : 0≤32*a*r)
      (by positivity : 0≤2048*a*r/ρ) Dg B hDg hi hh.b_diff hh.b_norm
      (fun y s=>hh.b_derivative s y) hh.b_meas hh.b_derivative_meas
      (fun s y=>(hU s y).trans_lt (by norm_num)) y
  have hJ0 (s : ℝ) (y : Joint (ι:=ι)) : ‖J s y‖≤2 :=
    J_norm_le_two (fun z=>prefixOperator μ r Dg (fun t=>B t z) s)
      y (hU s y) norm_id_le
  have hJcut (s : ℝ) (y : Joint (ι:=ι)) :
      Differentiable ℝ (J s) ∧ firstCuts ρ (J s) y 128 := by
    obtain ⟨hD,hCut⟩ := firstCuts_prefixInverse hr hr₁ ha ha₁
      (show 0≤2048*a*r by positivity) (show 0≤2048*a*r/ρ by positivity)
      Dg B s hDg hi hm hh.b_norm hh.b_diff (fun y t=>hh.b_cut t y)
      (fun y t=>hh.b_derivative t y) hh.b_meas hh.b_derivative_meas y
    refine ⟨hD,twoCuts_mono ?_ hCut⟩
    calc
      _ ≤ 8*(2048*(1/128:ℝ)*1) := by gcongr
      _ = _ := by norm_num
  have hEqC : assembly μ r M (padGain h) Dg J H=originalAngularC r R L t θ B₀ H₀ :=
    padded_angular_identification (r:=r) (R:=R) (L:=L) (t:=t) (θ:=θ) B₀ H₀
  have h := angular_assembly_with_primitive_paths hr hr₁ hρ ha ha₁ hL M
    (padGain h) Dg J H hM hhP (fun s=>(hJcut s x).1) hh.h_diff
    hJ0 (fun s y=>(hJcut s y).2) hh.h_norm hh.h_cut
    hDg hJm hJD hh.h_meas hh.h_derivative_meas hi hm x
  rw [hEqC] at h
  exact h

end
end ColdStartV13.V13GainCPathFromRows
