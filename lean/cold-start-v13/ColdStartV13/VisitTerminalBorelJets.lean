import ColdStartV13.VisitCoefficientJointHessianPrice
import ColdStartV13.ParametricRetainedLikelihood
import ColdStartV13.OUIntegratedMark
import Mathlib.Analysis.Calculus.Deriv.Slope
namespace ColdStartV13.VisitTerminalBorelJets
open MeasureTheory ProbabilityTheory InformationTheory Set Filter InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.ParametricRetainedLikelihood
open ColdStartV13.VisitCoefficientJointFramePrice
open private timeStep_to_zero from ColdStartV13.OUIntegratedMark
open scoped Topology ENNReal
noncomputable section
variable {T : Type*} [MeasurableSpace T] {d : ℕ}
local notation "X" => Space d

/-- Spatial differentiation along a fixed vector preserves joint Borel
measurability for an arbitrary measurable history; no time derivative. -/
theorem jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (f : T→X→F) (hf : Measurable f.uncurry) (hd : ∀t,Differentiable ℝ (f t)) (v : X) :
    Measurable (fun q : T×X=>fderiv ℝ (f q.1) q.2 v) := by
  let h := fun n : ℕ=>((n:ℝ)+1)⁻¹
  let D := fun n (q : T×X)=>(h n)⁻¹ • (f q.1 (q.2+(h n) • v)-f q.1 q.2)
  have hD (n : ℕ) : Measurable (D n) := by
    exact measurable_const.smul ((hf.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub hf)
  have hlim (q : T×X) : Tendsto (fun n=>D n q) atTop (𝓝 (fderiv ℝ (f q.1) q.2 v)) := by
    have hR : Tendsto h atTop (𝓝[≠] (0:ℝ)) := timeStep_to_zero
    simpa only [D,Function.comp_def] using
      (((hd q.1 q.2).hasFDerivAt.hasLineDerivAt (v:=v)).tendsto_slope_zero.comp hR)
  exact measurable_of_tendsto_metrizable hD (tendsto_pi_nhds.mpr hlim)

theorem z_joint (K : Kernel T X) [IsMarkovKernel K] (β : T→ℝ)
    (hb : Measurable β) (hβ : ∀t,(β t)^2<1) :
    Measurable (fun q : T×X=>z (K q.1) (β q.1) q.2) := by
  let b := stdOrthonormalBasis ℝ X
  have hEll := parametric_ell_measurable K hb
  have hJ (v : X) := jet (fun t=>ell (K t) (β t)) hEll
    (fun t=>(ell_contDiff (K t) (hβ t)).differentiable (by norm_num)) v
  have hrepr (q : T×X) : z (K q.1) (β q.1) q.2 =
      ∑i,(fderiv ℝ (ell (K q.1) (β q.1)) q.2 (b i)/(β q.1)) • b i := by
    rw [←b.sum_repr' (z (K q.1) (β q.1) q.2)]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm,z_test]
  simp_rw [hrepr]
  exact Finset.measurable_sum _ (fun i _=>((hJ (b i)).div (hb.comp measurable_fst)).smul measurable_const)

theorem column_joint (K : Kernel T X) [IsMarkovKernel K] (β : T→ℝ)
    (hb : Measurable β) (hβ : ∀t,(β t)^2<1) (k : Option (Fin (Module.finrank ℝ X))) :
    Measurable (fun q : T×X=>column (K q.1) (β q.1) q.2 k) := by
  cases k with
  | none => exact z_joint K β hb hβ
  | some i =>
    have hz := z_joint K β hb hβ
    have hJ := jet (fun t=>z (K t) (β t)) hz (fun t=>(z_C1 (K t) (hβ t)).differentiable one_ne_zero) (stdOrthonormalBasis ℝ X i)
    exact (hb.comp measurable_fst).inv.smul hJ

end
end ColdStartV13.VisitTerminalBorelJets
#print axioms ColdStartV13.VisitTerminalBorelJets.column_joint
