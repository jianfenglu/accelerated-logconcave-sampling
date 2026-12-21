import ColdStartV13.GibbsLowerCurvatureTransport
import ColdStartV13.VisitTerminalShearReferenceLaw
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Function.L2Space

namespace ColdStartV13.VisitTerminalProjectionForce

open MeasureTheory ProbabilityTheory InformationTheory Set
open ColdStartV13.GibbsFourthMoment ColdStartV13.GibbsCurvature ColdStartV13.GibbsLowerCurvatureTransport ColdStartV13.TransportFromLSI
open ColdStartV13.VisitTerminalShearReferenceLaw ColdStartV13.VisitTerminalTwoProjectionGeometry
open scoped ENNReal
noncomputable section

variable {E V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [CompleteSpace V] in
/-- The squared force mean comparison is charged to the transport cost,
not to a separately assumed correct conditional mean. -/
theorem force_primal (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (F : E→V) {A : ℝ} (hA : 0<A)
    (hLip : ∀ x y, ‖F x-F y‖≤A*‖x-y‖)
    (hp : MemLp (id : E→E) 2 p) (hq : MemLp (id : E→E) 2 q)
    (hpF : MemLp F 2 p) (hqF : MemLp F 2 q) :
    ENNReal.ofReal (‖(∫ x,F x ∂p)-(∫ y,F y ∂q)‖^2) ≤
      ENNReal.ofReal (2*A^2)*primalHalfW2Sq p q := by
  rw [primalHalfW2Sq,ENNReal.mul_iInf_of_ne (by positivity : ENNReal.ofReal (2*A^2)≠0)
    ENNReal.ofReal_ne_top]
  apply le_iInf
  rintro ⟨π,hpπ,hqπ⟩
  let _ : IsProbabilityMeasure π := by
    constructor
    have hh := congrArg (fun m : Measure E=>m univ) hpπ
    simpa [Measure.fst,Measure.map_apply measurable_fst MeasurableSet.univ] using hh
  have hpMap : π.map Prod.fst=p := hpπ
  have hqMap : π.map Prod.snd=q := hqπ
  let g : E×E→V := fun z=>F z.1-F z.2
  let d : E×E→E := fun z=>z.1-z.2
  have hg : MemLp g 2 π :=
    ((hpMap.symm ▸ hpF).comp_of_map measurable_fst.aemeasurable).sub
      ((hqMap.symm ▸ hqF).comp_of_map measurable_snd.aemeasurable)
  have hd : MemLp d 2 π :=
    ((hpMap.symm ▸ hp).comp_of_map measurable_fst.aemeasurable).sub
      ((hqMap.symm ▸ hq).comp_of_map measurable_snd.aemeasurable)
  have hg₁ := hg.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hn := hg₁.norm
  have hgs := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hds := (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
  have hJ := (convexOn_pow (𝕜:=ℝ) 2).map_integral_le
    ((continuous_pow 2).continuousOn) isClosed_Ici
    (ae_of_all π (fun z=>norm_nonneg (g z))) hn hgs
  have hGeq : (∫ z,g z ∂π)=(∫ x,F x ∂p)-(∫ y,F y ∂q) := by
    have hf := hpF.integrable (by norm_num : (1:ℝ≥0∞)≤2)
    have ht := hqF.integrable (by norm_num : (1:ℝ≥0∞)≤2)
    change (∫ z,F z.1-F z.2 ∂π)=_
    rw [integral_sub
      ((hpMap.symm ▸ hf).comp_measurable measurable_fst)
      ((hqMap.symm ▸ ht).comp_measurable measurable_snd),
      ← integral_map measurable_fst.aemeasurable (hpMap.symm ▸ hpF.aestronglyMeasurable),
      ← integral_map measurable_snd.aemeasurable (hqMap.symm ▸ hqF.aestronglyMeasurable),hpMap,hqMap]
  have hL : ∀ z, ‖g z‖^2 ≤ A^2*‖d z‖^2 := by
    intro z
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hLip z.1 z.2) 2
  have hR : ‖(∫ x,F x ∂p)-(∫ y,F y ∂q)‖^2 ≤
      (2*A^2)*(∫ z,halfQuadraticCost z.1 z.2 ∂π) := by
    rw [←hGeq]
    have hC := pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm (μ:=π) g) 2
    have hI := integral_mono hgs (hds.const_mul (A^2)) hL
    refine hC.trans (hJ.trans (hI.trans_eq ?_))
    simp only [halfQuadraticCost,←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all π (fun z=>by dsimp [d]; ring)
  refine (ENNReal.ofReal_le_ofReal hR).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal (2*A^2)*ENNReal.ofReal (∫ z,‖d z‖^2/2 ∂π) =
    ENNReal.ofReal (2*A^2)*(∫⁻ z,ENNReal.ofReal (‖d z‖^2/2) ∂π)
  rw [ofReal_integral_eq_lintegral_ofReal (hds.div_const 2)
    (ae_of_all π (fun z=>by positivity))]

omit [CompleteSpace V] in
/-- Apply sharp T₂ to the literal discarded shear-reference conditional.
The only force regularity used is its manuscript Lipschitz constant. -/
theorem shear_force_price [Nontrivial E] (p : Measure E) [IsProbabilityMeasure p]
    (W : E→ℝ) (hW : Continuous W) (c : ℝ) (x n₀ : E)
    (hConv : ConvexOn ℝ univ W)
    (hMode : ∀ n,potential W c x n₀≤potential W c x n)
    (hM : MemLp (id : E→E) 2 p)
    (F : E→V) {A : ℝ} (hA : 0<A)
    (hL : ∀ n n',‖F n-F n'‖≤A*‖n-n'‖)
    (hFp : MemLp F 2 p) (hFr : MemLp F 2 (gibbs (potential W c x))) :
    ENNReal.ofReal (‖(∫ n,F n ∂p)-(∫ n,F n ∂gibbs (potential W c x))‖^2) ≤
      ENNReal.ofReal (2*A^2)*klDiv p (gibbs (potential W c x)) := by
  let R := potential W c x
  have hR : Continuous R := by
    change Continuous (fun n=>W (x-c • n)+(1/2)*‖n‖^2)
    fun_prop
  have hRC : StrongConvexOn univ (1:ℝ) R := discarded_reference_curvature hConv c x
  let _ : IsProbabilityMeasure (gibbs R) :=
    gibbs_probability (gibbs_integrable_of_mode zero_lt_one hRC hR n₀ hMode)
  have hM2 : MemLp (id : E→E) 2 (gibbs R) :=
    (gibbs_fourth_moment_of_mode zero_lt_one hR hRC n₀ hMode).mono_exponent (by norm_num)
  have hT := gibbs_lowerOnly_quadraticTransport p zero_lt_one hR hRC n₀ hMode hM
  simp only [ENNReal.ofReal_one,one_mul] at hT
  exact (force_primal p (gibbs R) F hA hL hM hM2 hFp hFr).trans (by gcongr)

#print axioms force_primal
#print axioms shear_force_price
end
end ColdStartV13.VisitTerminalProjectionForce
