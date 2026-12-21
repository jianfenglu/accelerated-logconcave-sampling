import ColdStartV13.ImplicitRowPathExact
import ColdStartV13.ImplicitRowUniformIntegral

/-!
# Exact continuum Euclidean rows under a represented signed kernel

This covers endpoint-dependent weights and finite gain-leg sums
whenever the bounded path operator has the stated exact integral
representation. No discretization, pointwise differentiability of
the kernel, or arbitrary local Taylor coefficients are used.
-/

namespace ColdStartV13.ImplicitRowKernelExact

open Filter Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorSums ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowFinitePrimitive ColdStartV13.ImplicitRowLeastBudget
open ColdStartV13.ImplicitRowIntegralRecurrence ColdStartV13.ImplicitRowIntegralTensor
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowVolterraJet
open ColdStartV13.ImplicitRowPathOrderTerms ColdStartV13.ImplicitRowPathExact
open ColdStartV13.ImplicitRowUniformIntegral
open scoped ContDiff Topology

noncomputable section

def pathMeasure : Measure ℝ := volume.restrict (Icc 0 1)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pathMeasure_mul_integrable (a g : ℝ→ℝ)
    (ha : Integrable a pathMeasure) (hg : Continuous g) :
    Integrable (fun t=>a t*g t) pathMeasure := by
  let B : C(UnitInterval,ℝ) := ⟨fun t=>g t,hg.comp continuous_subtype_val⟩
  have hB : ∀ᵐ t ∂pathMeasure,‖g t‖≤‖B‖ := by
    unfold pathMeasure
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall (fun t ht=>B.norm_coe_le_norm ⟨t,ht⟩)
  exact ha.mul_bdd (c:=‖B‖) hg.aestronglyMeasurable hB

set_option maxHeartbeats 900000 in
/-- Scalar-coordinate and tested-control compatibility for an
arbitrary exact represented signed row operator. -/
theorem actual_kernel_ordered_row (K : ℝ→ℝ→ℝ) (hK : ∀ i, Integrable (K i) pathMeasure)
    (B : C(UnitInterval,V ι)→L[ℝ]C(UnitInterval,V ι))
    (hB : ∀ v i,B v (projIcc (0:ℝ) 1 zero_le_one i)=∫ t,K i t • extend v t ∂pathMeasure)
    (f : ℝ→V ι→V ι) (Y d Q : V ι→C(UnitInterval,V ι))
    (hY : ContDiff ℝ ω Y) (hQ : ContDiff ℝ ω Q)
    (hf : ∀ t,ContDiff ℝ ω (f t))
    (hfQ : ∀ y t,extendFamily Q y t=f t (extendFamily Y y t))
    (hEq : ∀ y,Y y-d y=B (Q y))
    (x : V ι) (hFjet : ∀ k,Continuous (fun t=>jet (f t) (extendFamily Y x t) k))
    (n : ℕ) (i : ℝ) :
    rowTensor (extendFamily Y) (extendFamily d) x n i =
      symmetrize n (linearCombination (fun _ : Composition n=>1)
        (fun γ=>integratedTensor pathMeasure (K i)
          (fun t=>orderedTensor f (extendFamily Y) x t γ))) := by
  let T := fun t=>linearCombination (fun _ : Composition n=>1)
    (orderedTensor f (extendFamily Y) x t)
  have hi (γ : Composition n) (z : PUnit.{1}⊕Fin n→ι) :
      Integrable (fun t=>K i t*orderedTensor f (extendFamily Y) x t γ z) pathMeasure :=
    pathMeasure_mul_integrable _ _ (hK i) (orderedTensor_extend_continuous f Y hY x hFjet γ z)
  have hTi (z : PUnit.{1}⊕Fin n→ι) : Integrable (fun t=>K i t*T t z) pathMeasure := by
    unfold T linearCombination
    simp_rw [one_mul,mul_sum]
    exact integrable_finsetSum _ (fun γ _=>hi γ z)
  rw [← integratedTensor_linearCombination (K i) _ _ hi,← integratedTensor_symmetrize (K i) T hTi]
  have hTiS (z : PUnit.{1}⊕Fin n→ι) :
      Integrable (fun t=>K i t*symmetrize n (T t) z) pathMeasure := by
    unfold symmetrize linearCombination
    simp_rw [mul_sum]
    apply integrable_finsetSum
    intro σ _
    simp_rw [mul_left_comm (K i _) ((n.factorial:ℝ)⁻¹)]
    exact (hTi (z ∘ Equiv.sumCongr (Equiv.refl PUnit.{1}) σ)).const_mul _
  funext z
  rw [integratedTensor_eval _ _ hTiS]
  let v := fun k : Fin n=>basisDir (z (.inr k))
  let π := PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι=>ℝ) (z (.inl PUnit.unit))
  let s := projIcc (0:ℝ) 1 zero_le_one i
  let R : C(UnitInterval,V ι)→L[ℝ]V ι := (ContinuousMap.evalCLM ℝ s).comp B
  have hg (t : ℝ) : π (extend (jet Q x n v) t) = symmetrize n (T t) z := by
    have hq : (fun y=>extendFamily Q y t)=(fun y=>f t (extendFamily Y y t)) :=
      funext (fun y=>hfQ y t)
    rw [← jet_extendFamily Q hQ, hq]
    exact congrFun (composition_coefficient_tensor f (extendFamily Y)
      (extendFamily_contDiff Y hY) hf x n t) z
  have hI : Integrable (fun t=>K i t • extend (jet Q x n v) t) pathMeasure :=
    (hK i).smul_bdd ‖jet Q x n v‖ (extend (jet Q x n v)).continuous.aestronglyMeasurable
      (Eventually.of_forall (extend_bound (jet Q x n v)))
  have he : (fun y=>Y y s-d y s)=R ∘ Q := by
    funext y
    exact congrArg (fun p : C(UnitInterval,V ι)=>p s) (hEq y)
  have hP : R (jet Q x n v)=∫ t,K i t • extend (jet Q x n v) t ∂pathMeasure := hB _ i
  change π (jet (fun y=>Y y s-d y s) x n v)=_
  rw [he,jet_clm_apply R Q hQ,hP,← π.integral_comp_comm hI]
  simp only [map_smul,smul_eq_mul,hg]

end
end ColdStartV13.ImplicitRowKernelExact
