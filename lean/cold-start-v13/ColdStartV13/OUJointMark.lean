import ColdStartV13.HeatEquation
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Joint positive-time Gaussian smoothing for an arbitrary integrable mark. -/
namespace ColdStartV13.OUJointMark

open MeasureTheory Filter Set InnerProductSpace ProbabilityTheory
open ColdStartV13.HeatEquation (weight normalizer)
open ColdStartV13.GaussianConvolution (posterior)
open scoped Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

local notation "A" => ℝ × E
local notation "P₁" => ContinuousLinearMap.fst ℝ ℝ E
local notation "P₂" => ContinuousLinearMap.snd ℝ ℝ E

open Lean Elab Term Meta in
local elab "ou_heat_atom%" nm:ident : term => do
  let mod := `ColdStartV13.HeatEquation
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ nm.getId))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private def WJet (z : A) (x : E) : A →L[ℝ] ℝ :=
  weight z.1 z.2 x • ((‖x-z.2‖^2/(2*z.1^2)) • P₁ +
    z.1⁻¹ • (innerSL ℝ (x-z.2)).comp P₂)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem WJet_hasFDerivAt (z : A) (x : E) (hz : 0 < z.1) :
    HasFDerivAt (fun z : A => weight z.1 z.2 x) (WJet z x) z := by
  have h₁ : HasFDerivAt (fun z : A => z.1) P₁ z := hasFDerivAt_fst
  have h₂ : HasFDerivAt (fun z : A => z.2) P₂ z := hasFDerivAt_snd
  have hN := ((h₂.const_sub x).norm_sq).neg
  have hD := h₁.const_mul 2
  have hInv := (hasFDerivAt_inv (show (2:ℝ)*z.1 ≠ 0 from by positivity)).comp z hD
  convert (hN.mul hInv).exp using 1
  · funext u
    unfold weight
    rw [div_eq_mul_inv]
    rfl
  · apply ContinuousLinearMap.ext
    intro u
    simp [WJet,weight,div_eq_mul_inv,innerSL_apply_apply,Pi.neg_apply,Function.comp_apply]
    field_simp [hz.ne']
    ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem WJet_bound {a b : ℝ} (ha : 0 < a) {z : A}
    (hza : a ≤ z.1) (hzb : z.1 ≤ b) (x : E) :
    ‖WJet z x‖ ≤ (2*b)/(2*a^2)+(1+2*b)/a := by
  have hp : 0 < z.1 := ha.trans_le hza
  let K := weight z.1 z.2 x
  let R := ‖x-z.2‖
  have hK : 0 ≤ K := Real.exp_nonneg _
  have hR : 0 ≤ R := norm_nonneg _
  have hK1 : K ≤ 1 := (ou_heat_atom% weight_le_one) hp _ _
  have hK2 : K*R^2 ≤ 2*z.1 := (ou_heat_atom% weight_mul_norm_sq_le) hp _ _
  have hKR : K*R ≤ 1+2*b := by
    have h := mul_le_mul_of_nonneg_left (show R ≤ 1+R^2 by nlinarith [sq_nonneg (R-1/2)]) hK
    rw [mul_add,mul_one] at h
    linarith
  have hB1 : ‖(R^2/(2*z.1^2)) • (P₁ : A →L[ℝ] ℝ)‖ ≤ R^2/(2*z.1^2) := by
    refine (ContinuousLinearMap.opNorm_smul_le (R^2/(2*z.1^2)) (P₁ : A →L[ℝ] ℝ)).trans ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_fst_le ℝ ℝ E)
  have hB2 : ‖z.1⁻¹ • (innerSL ℝ (x-z.2)).comp P₂‖ ≤ R/z.1 := by
    refine (ContinuousLinearMap.opNorm_smul_le z.1⁻¹ ((innerSL ℝ (x-z.2)).comp P₂)).trans ?_
    rw [Real.norm_of_nonneg (by positivity),div_eq_mul_inv,mul_comm R]
    gcongr
    refine ((innerSL ℝ (x-z.2)).opNorm_comp_le P₂).trans ?_
    rw [innerSL_apply_norm]
    exact mul_le_of_le_one_right hR (ContinuousLinearMap.norm_snd_le ℝ ℝ E)
  calc
    ‖WJet z x‖ ≤ K*(R^2/(2*z.1^2)+R/z.1) := by
      change ‖K • ((R^2/(2*z.1^2)) • P₁ + z.1⁻¹ • (innerSL ℝ (x-z.2)).comp P₂)‖ ≤ _
      refine (ContinuousLinearMap.opNorm_smul_le K
        ((R^2/(2*z.1^2)) • P₁ + z.1⁻¹ • (innerSL ℝ (x-z.2)).comp P₂)).trans ?_
      rw [Real.norm_of_nonneg hK]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hB1 hB2)) hK
    _ = (K*R^2)/(2*z.1^2)+(K*R)/z.1 := by ring
    _ ≤ (2*b)/(2*a^2)+(1+2*b)/a := by
      have hB : 0 < b := hp.trans_le hzb
      have hR2 : K*R^2 ≤ 2*b := hK2.trans (by linarith)
      exact add_le_add
        ((div_le_div_of_nonneg_right hR2 (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)))
        ((div_le_div_of_nonneg_right hKR hp.le).trans
          (div_le_div_of_nonneg_left (by positivity) ha hza))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem WJet_continuous_x (z : A) : Continuous (WJet z) := by
  have hw : Continuous (weight z.1 z.2) := by unfold weight; fun_prop
  have hc : Continuous (fun x : E => (innerSL ℝ (x-z.2)).comp (P₂ : A →L[ℝ] E)) :=
    (ContinuousLinearMap.compL ℝ A E ℝ).continuous₂.comp
      (((innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)).prodMk continuous_const)
  have hA : Continuous (fun x : E => (‖x-z.2‖^2/(2*z.1^2)) • (P₁ : A →L[ℝ] ℝ)) :=
    (((continuous_id.sub continuous_const).norm.pow 2).div_const _).smul continuous_const
  have hB : Continuous (fun x : E => z.1⁻¹ • (innerSL ℝ (x-z.2)).comp P₂) :=
    (continuous_const (y := z.1⁻¹)).smul hc
  exact hw.smul (hA.add hB)

/-- The Gaussian-weighted observation numerator before its normalizer. -/
def markNumerator (p : Measure E) (f : E → F) (z : A) : F :=
  ∫ x, weight z.1 z.2 x • f x ∂p

/-- The actual positive-time posterior mean as a joint function of variance
and the observation center. No moment hypothesis on the prior is needed. -/
def heatMark (p : Measure E) (f : E → F) (z : A) : F :=
  ∫ x, f x ∂(posterior p (Real.sqrt z.1) z.2)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace F] in
private theorem markNumerator_integrable {p : Measure E} {f : E → F}
    (hf : Integrable f p) {z : A} (hz : 0 < z.1) :
    Integrable (fun x => weight z.1 z.2 x • f x) p := by
  have hw : Continuous (weight z.1 z.2) := by unfold weight; fun_prop
  refine hf.norm.mono' (hw.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ weight z.1 z.2 x from Real.exp_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((ou_heat_atom% weight_le_one) hz _ _)

omit [CompleteSpace F] in
/-- Genuine joint Fréchet derivative of the mixed Gaussian numerator,
valid even for an unbounded integrable mark. -/
theorem markNumerator_hasFDerivAt {p : Measure E} {f : E → F}
    (hf : Integrable f p) {z : A} (hz : 0 < z.1) :
    HasFDerivAt (markNumerator p f) (∫ x, (WJet z x).smulRight (f x) ∂p) z := by
  let S : Set A := {u | z.1/2 < u.1 ∧ u.1 < 2*z.1}
  have h₁ : ∀ᶠ u : A in 𝓝 z, z.1/2 < u.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds (by linarith : z.1/2 < z.1))
  have h₂ : ∀ᶠ u : A in 𝓝 z, u.1 < 2*z.1 :=
    continuous_fst.continuousAt.eventually (gt_mem_nhds (by linarith : z.1 < 2*z.1))
  have hS : S ∈ 𝓝 z := h₁.and h₂
  let C := (2*(2*z.1))/(2*(z.1/2)^2)+(1+2*(2*z.1))/(z.1/2)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun x => C*‖f x‖) hS
  · exact h₁.mono fun u hu => (markNumerator_integrable hf (z := u) (by linarith [hz])).aestronglyMeasurable
  · exact markNumerator_integrable hf hz
  · exact (ContinuousLinearMap.smulRightL ℝ A F).aestronglyMeasurable_comp₂
      (WJet_continuous_x z).aestronglyMeasurable hf.aestronglyMeasurable
  · exact Eventually.of_forall fun x u hu => by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right (WJet_bound (half_pos hz) hu.1.le hu.2.le x) (norm_nonneg _)
  · exact hf.norm.const_mul C
  · exact Eventually.of_forall fun x u hu =>
      (WJet_hasFDerivAt u x ((half_pos hz).trans hu.1)).smul_const _

omit [CompleteSpace F] in
/-- Normalizing the genuine Gaussian numerator gives joint
differentiability of the actual Gaussian posterior mean. -/
theorem heatMark_differentiableAt {p : Measure E} [IsProbabilityMeasure p]
    {f : E → F} (hf : Integrable f p) {z : A} (hz : 0 < z.1) :
    DifferentiableAt ℝ (heatMark p f) z := by
  have hn : 0 < normalizer p z.1 z.2 := (ou_heat_atom% normalizer_pos) p hz _
  have hm := (markNumerator_hasFDerivAt hf hz).differentiableAt
  have h1 : Integrable (fun _ : E => (1:ℝ)) p := integrable_const _
  have hZ : DifferentiableAt ℝ (fun u : A => normalizer p u.1 u.2) z := by
    have hEq : (fun u : A => normalizer p u.1 u.2) = markNumerator p (fun _ => (1:ℝ)) := by
      funext u
      simp [normalizer,markNumerator]
    rw [hEq]
    exact (markNumerator_hasFDerivAt h1 hz).differentiableAt
  have hfun : (fun u : A => (normalizer p u.1 u.2)⁻¹ • markNumerator p f u)
      =ᶠ[𝓝 z] heatMark p f := by
    have hp : ∀ᶠ u : A in 𝓝 z, 0 < u.1 :=
      continuous_fst.continuousAt.eventually (lt_mem_nhds hz)
    filter_upwards [hp] with u hu
    rw [heatMark,posterior,Real.sq_sqrt hu.le,integral_tilted,markNumerator,← integral_smul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change ((normalizer p u.1 u.2)⁻¹ • (weight u.1 u.2 x • f x)) =
        (weight u.1 u.2 x / normalizer p u.1 u.2) • f x
      rw [smul_smul,div_eq_mul_inv,mul_comm]
  exact ((hZ.inv hn.ne').smul hm).congr_of_eventuallyEq hfun.symm

omit [CompleteSpace F] in
/-- The genuine samplewise squared increment limit. In heat coordinates
the path r ↦ (v+r²,y+rG) has instantaneous velocity (0,G), so the
time derivative of the posterior mean makes no contribution. -/
theorem heatMark_gaussian_increment_limit {p : Measure E} [IsProbabilityMeasure p]
    {f : E → F} (hf : Integrable f p) {v : ℝ} (hv : 0 < v) (y G : E) :
    Tendsto (fun r : ℝ => ‖heatMark p f (v+r^2,y+r • G)-heatMark p f (v,y)‖^2/r^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (‖fderiv ℝ (fun x => heatMark p f (v,x)) y G‖^2)) := by
  let A₀ := heatMark p f
  let L := fderiv ℝ A₀ (v,y)
  have hD : HasFDerivAt A₀ L (v,y) :=
    (heatMark_differentiableAt hf (z := (v,y)) hv).hasFDerivAt
  have hv' : HasDerivAt (fun r : ℝ => v+r^2) 0 0 := by
    simpa [id_eq] using (((hasDerivAt_id (0:ℝ)).pow 2).const_add v)
  have hy' : HasDerivAt (fun r : ℝ => y+r • G) G 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const G).const_add y
  have hPath := hv'.prodMk hy'
  have hDpath : HasDerivAt (fun r : ℝ => A₀ (v+r^2,y+r • G)) (L (0,G)) 0 := by
    exact hD.comp_hasDerivAt_of_eq 0 hPath (by simp)
  have hY : HasFDerivAt (fun x : E => (v,x)) (ContinuousLinearMap.inr ℝ ℝ E) y := by
    have hE : ContinuousLinearMap.inr ℝ ℝ E =
        (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E) := by
      apply ContinuousLinearMap.ext
      intro z
      simp
    rw [hE]
    exact (hasFDerivAt_const v y).prodMk (hasFDerivAt_id y)
  have hSlope := hDpath.tendsto_slope_zero
  simp only [zero_add,zero_pow (by norm_num : 2 ≠ 0),zero_smul,add_zero] at hSlope
  have hPr : fderiv ℝ (fun x => A₀ (v,x)) y G = L (0,G) := by
    have hd : HasFDerivAt (fun x => A₀ (v,x)) (L.comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
      hD.comp y hY
    rw [hd.fderiv]
    rfl
  rw [hPr]
  refine (hSlope.norm.pow 2).congr' (Eventually.of_forall fun r => ?_)
  simp only [A₀,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,div_eq_mul_inv,mul_comm]

end
end ColdStartV13.OUJointMark
