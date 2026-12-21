import ColdStartV13.StandardAxiomAudit
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Measured spatial Fréchet derivatives for a Borel parameter machine.
Only the spatial slice is differentiated. This supplies the actual
side-frame's measurable first through third momentum jets, without
imposing precision differentiability. -/
namespace ColdStartV13.V0808BorelSpatialJets
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology BigOperators
noncomputable section
variable {A E F : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F]

theorem directional (f : A→E→F) (hf : Measurable (Function.uncurry f))
    (hd : ∀a,Differentiable ℝ (f a)) (v : E) :
    Measurable (fun z : A×E=>fderiv ℝ (f z.1) z.2 v) := by
  let h := fun n : ℕ=>((n:ℝ)+1)⁻¹
  let D := fun n (z : A×E)=>(h n)⁻¹ • (f z.1 (z.2+(h n) • v)-f z.1 z.2)
  have hD (n : ℕ) : Measurable (D n) :=
    measurable_const.smul ((hf.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub hf)
  have hR : Tendsto h atTop (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun n=>?_)⟩
    · unfold h
      exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
    · exact (inv_pos.mpr (by positivity : 0< (n:ℝ)+1)).ne'
  have hlim (z : A×E) : Tendsto (fun n=>D n z) atTop (𝓝 (fderiv ℝ (f z.1) z.2 v)) := by
    simpa only [D,Function.comp_def] using
      (((hd z.1 z.2).hasFDerivAt.hasLineDerivAt (v:=v)).tendsto_slope_zero.comp hR)
  exact measurable_of_tendsto_metrizable hD (tendsto_pi_nhds.mpr hlim)

variable [FiniteDimensional ℝ E]
  [MeasurableSpace (E→L[ℝ]F)] [BorelSpace (E→L[ℝ]F)]

theorem fderiv_joint (f : A→E→F) (hf : Measurable (Function.uncurry f))
    (hd : ∀a,Differentiable ℝ (f a)) :
    Measurable (fun z : A×E=>fderiv ℝ (f z.1) z.2) := by
  let b := Module.finBasis ℝ E
  let L := fun i=>(b.coord i).toContinuousLinearMap
  have hSum (z : A×E) :
      fderiv ℝ (f z.1) z.2=∑i,(L i).smulRight (fderiv ℝ (f z.1) z.2 (b i)) := by
    ext x
    let D := fderiv ℝ (f z.1) z.2
    calc
      D x = D (∑i,b.repr x i • b i) := congrArg D (b.sum_repr x).symm
      _ = ∑i,b.repr x i • D (b i) := by
        rw [map_sum]
        exact Finset.sum_congr rfl (fun i _=>D.map_smul (b.repr x i) (b i))
      _ = _ := by
        simp only [_root_.sum_apply,smulRight_apply,L]
        refine Finset.sum_congr rfl (fun i _=>?_ )
        change b.repr x i • D (b i) = (b.coord i) x • D (b i)
        rw [Module.Basis.coord_apply]
  have hFn : (fun z : A×E=>fderiv ℝ (f z.1) z.2) =
      (fun z : A×E=>∑i,(L i).smulRight (fderiv ℝ (f z.1) z.2 (b i))) := funext hSum
  rw [hFn]
  exact Finset.measurable_sum _ (fun i _=>
    ((smulRightL ℝ E F (L i)).continuous.measurable).comp (directional f hf hd (b i)))

end
end ColdStartV13.V0808BorelSpatialJets

#assert_standard_axioms ColdStartV13.V0808BorelSpatialJets.directional
#print axioms ColdStartV13.V0808BorelSpatialJets.directional
#assert_standard_axioms ColdStartV13.V0808BorelSpatialJets.fderiv_joint
#print axioms ColdStartV13.V0808BorelSpatialJets.fderiv_joint
