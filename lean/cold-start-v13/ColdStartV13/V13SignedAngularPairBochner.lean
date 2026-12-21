import ColdStartV13.V13SignedAngularClosedBochner
import ColdStartV13.V13SignedAngularProductDiv
open Set Filter Finset MeasureTheory ProbabilityTheory WithLp
open scoped Topology
open ColdStartV13.GaussianSobolev ColdStartV13.SignedAngularProductDiv
namespace ColdStartV13.SignedAngularPairBochner
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "W" => E×E
local notation "D" => V (ι⊕ι)
abbrev split (ι:Type) [Fintype ι] : V (ι⊕ι) ≃L[ℝ](V ι×V ι) := EuclideanSpace.sumEquivProd
def tag : ι⊕ι→Bool×ι := Sum.elim (fun i=>(false,i)) (fun i=>(true,i))

omit [DecidableEq ι] in
theorem split_law : MeasurePreserving (split ι) (gaussian (ι⊕ι)) (γ₂ ι) := by
  rw [gaussian_eq_stdGaussian]
  let ν (J:Type) [Fintype J]:Measure (J→ℝ):=Measure.pi fun _=>gaussianReal 0 1
  have hp (J:Type) [Fintype J] : MeasurePreserving (toLp 2) (ν J) (stdGaussian (V J)):=
    ⟨(MeasurableEquiv.toLp 2 _).measurable,map_pi_eq_stdGaussian⟩
  have h:=((hp ι).prod (hp ι)).comp (measurePreserving_sumPiEquivProdPi (fun _:ι⊕ι=>gaussianReal 0 1))
  constructor
  · exact (split ι).continuous.measurable
  · rw [←(hp (ι⊕ι)).map_eq,Measure.map_map (split ι).continuous.measurable (hp (ι⊕ι)).measurable]
    exact h.map_eq

theorem split_basis (j:ι⊕ι) : split ι (basisDir j) = ei (tag j):=by
  cases j with
  | inl a =>
    apply Prod.ext <;> apply PiLp.ext <;> intro i
    · change (Pi.single (M:=fun _:ι⊕ι=>ℝ) (Sum.inl a) (1:ℝ)) (Sum.inl i) = Pi.single (M:=fun _:ι=>ℝ) a (1:ℝ) i
      simp [Pi.single_apply]
    · change (Pi.single (M:=fun _:ι⊕ι=>ℝ) (Sum.inl a) (1:ℝ)) (Sum.inr i) = 0
      simp
  | inr a =>
    apply Prod.ext <;> apply PiLp.ext <;> intro i
    · change (Pi.single (M:=fun _:ι⊕ι=>ℝ) (Sum.inr a) (1:ℝ)) (Sum.inl i) = 0
      simp
    · change (Pi.single (M:=fun _:ι⊕ι=>ℝ) (Sum.inr a) (1:ℝ)) (Sum.inr i) = Pi.single (M:=fun _:ι=>ℝ) a (1:ℝ) i
      simp [Pi.single_apply]

def dslot (U:W→W) (i j:ι⊕ι)(p:W):ℝ:=fderiv ℝ (coord (tag i) ∘ U) p (ei (tag j))

theorem flat_partial (U:W→W)(hU:ContDiff ℝ 1 U)(i j:ι⊕ι)(z:D):
    partialD j ((coord (tag i) ∘ U) ∘ split ι) z=dslot U i j (split ι z):=by
  have h:=(((coord_contDiff (tag i)).comp hU).differentiable one_ne_zero (split ι z)).hasFDerivAt.comp z (split ι).toContinuousLinearMap.hasFDerivAt
  unfold partialD dslot
  rw [h.fderiv,ContinuousLinearMap.comp_apply]
  exact congrArg _ (split_basis j)

theorem flat_div (U:W→W)(hU:ContDiff ℝ 1 U)(z:D):
    divergence (fun j=>((coord (tag j) ∘ U) ∘ split ι)) z=div U (split ι z):=by
  have h(j:ι⊕ι):z j=coord (tag j) (split ι z):=by cases j <;> rfl
  simp only [divergence,adjoint,h,flat_partial U hU,div,dslot]
  simp only [Fintype.sum_sum_type,
    Fintype.sum_prod_type,Fintype.sum_bool,Function.comp_apply,tag,Sum.elim_inl,Sum.elim_inr]
  rw [add_comm]

/-- Sharp Bochner L² price on the two actual, unscaled physical noises. All
hypotheses and prices are genuine original-space coefficient energies. -/
theorem physical_energy (U:W→W)(hC:ContDiff ℝ 2 U)
    (h₀:∀ i:ι⊕ι, Integrable (fun p=>(coord (tag i) (U p))^2) (γ₂ ι))
    (h₁:∀ i j:ι⊕ι, Integrable (fun p=>(dslot U i j p)^2) (γ₂ ι)) :
    Integrable (fun p=>(div U p)^2) (γ₂ ι) ∧
    (∫p,(div U p)^2 ∂γ₂ ι) ≤
    ∑i:ι⊕ι,(∫p,(coord (tag i) (U p))^2 ∂γ₂ ι) + ∑i:ι⊕ι,∑j:ι⊕ι,(∫p,(dslot U i j p)^2 ∂γ₂ ι) := by
  have hU:ContDiff ℝ 1 U:=hC.of_le (by norm_num)
  let T:=fun j:ι⊕ι=>(coord (tag j) ∘ U) ∘ split ι
  have hT(j:ι⊕ι):ContDiff ℝ 2 (T j):=((coord_contDiff (tag j)).comp hC).comp (split ι).toContinuousLinearMap.contDiff
  have h:=SignedAngularClosedBochner.genuine_energy T hT (fun i=>(split_law.integrable_comp (h₀ i).aestronglyMeasurable).mpr (h₀ i))
    (fun i j=>by
      simp only [T,flat_partial U hU]
      exact (split_law.integrable_comp (h₁ i j).aestronglyMeasurable).mpr (h₁ i j))
  simp only [T,flat_partial U hU,flat_div U hU,Function.comp_apply] at h
  have hme := (split ι).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hi (f:W→ℝ) := (split_law (ι:=ι)).integral_comp hme f
  constructor
  · exact (split_law.integrable_comp (((div_cont U hU).pow 2).stronglyMeasurable.aestronglyMeasurable)).mp h.1
  · have hh:=h.2
    rw [hi (fun p=>(div U p)^2)] at hh
    have hv(i:ι⊕ι) := hi (fun p=>(coord (tag i) (U p))^2)
    have hd(i j:ι⊕ι) := hi (fun p=>(dslot U i j p)^2)
    simp only [hv,hd] at hh
    exact hh
end
end ColdStartV13.SignedAngularPairBochner
#print axioms ColdStartV13.SignedAngularPairBochner.physical_energy

