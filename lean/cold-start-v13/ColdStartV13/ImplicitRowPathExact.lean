import ColdStartV13.ImplicitRowPathOrderTerms

/-!
# Exact continuum coefficient identity from an actual Volterra solution

The path jet commutes with finite Taylor composition,
symmetrization, and the bounded prefix integral. Boundedness of
the preliminary uniform coefficient cap comes from genuine
continuous paths and compactness.
-/

namespace ColdStartV13.ImplicitRowPathExact

open Filter Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorSums ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowIntegralRecurrence ColdStartV13.ImplicitRowIntegralTensor
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowVolterraJet
open ColdStartV13.ImplicitRowPathOrderTerms
open private ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots
open scoped ContDiff Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual preliminary simultaneous cap: every coordinate of
the true row jet is continuous in the path index. -/
theorem pathRow_uniform_hs (Y d : V ι→C(UnitInterval,V ι))
    (hY : ContDiff ℝ ω Y) (hd : ContDiff ℝ ω d) (x : V ι) (n : ℕ) :
    ∃ D : ℝ,0≤D ∧ ∀ i,hsNorm (rowTensor (extendFamily Y) (extendFamily d) x n i)≤D := by
  let J := jet (fun y=>Y y-d y) x n
  let C := fun (t : UnitInterval) (z : PUnit.{1}⊕Fin n→ι)=>
    J (fun k=>basisDir (z (.inr k))) t (z (.inl PUnit.unit))
  have hc (z : PUnit.{1}⊕Fin n→ι) : Continuous (fun t=>C t z) :=
    (PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι=>ℝ) (z (.inl PUnit.unit))).continuous.comp
      (J (fun k=>basisDir (z (.inr k)))).continuous
  have hnorm : Continuous (fun t=>hsNorm (C t)) := by
    simp_rw [hsNorm,ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm,energy]
    exact (continuous_finsetSum _ (fun z _=>(hc z).pow 2)).sqrt
  let B : C(UnitInterval,ℝ) := ⟨fun t=>hsNorm (C t),hnorm⟩
  refine ⟨‖B‖,norm_nonneg _,fun i=>?_⟩
  let t := projIcc (0:ℝ) 1 zero_le_one i
  have hC : rowTensor (extendFamily Y) (extendFamily d) x n i=C t := by
    funext z
    unfold rowTensor coeffTensor C J
    exact congrArg (fun z' : V ι=>z' (z (.inl PUnit.unit)))
      (jet_path_eval (fun y=>Y y-d y) (hY.sub hd) x n (fun k=>basisDir (z (.inr k))) t)
  rw [hC]
  exact (le_abs_self (B t)).trans (B.norm_coe_le_norm t)

set_option maxHeartbeats 600000 in
/-- The exact row-coefficient identity needed by the continuum
majorant, obtained from the true Volterra path equation without
assuming an integrand derivative envelope. -/
theorem actual_path_ordered_row (A : ℝ→ℝ) (hA : IntegrableOn A (Icc 0 1) volume)
    (f : ℝ→V ι→V ι) (Y d Q : V ι→C(UnitInterval,V ι))
    (hY : ContDiff ℝ ω Y) (hQ : ContDiff ℝ ω Q)
    (hf : ∀ t,ContDiff ℝ ω (f t))
    (hfQ : ∀ y t,extendFamily Q y t=f t (extendFamily Y y t))
    (hEq : ∀ y,Y y-d y=prefixCLM A hA (Q y))
    (x : V ι) (hFjet : ∀ k,Continuous (fun t=>jet (f t) (extendFamily Y x t) k))
    (n : ℕ) (i : ℝ) :
    rowTensor (extendFamily Y) (extendFamily d) x n i =
      symmetrize n (linearCombination (fun _ : Composition n=>1)
        (fun γ=>integratedTensor volume (prefixWeight A i)
          (fun t=>orderedTensor f (extendFamily Y) x t γ))) := by
  let T := fun t=>linearCombination (fun _ : Composition n=>1)
    (orderedTensor f (extendFamily Y) x t)
  have hi (γ : Composition n) (z : PUnit.{1}⊕Fin n→ι) :
      Integrable (fun t=>prefixWeight A i t*orderedTensor f (extendFamily Y) x t γ z) volume :=
    prefixWeight_mul_integrable A hA _
      (orderedTensor_extend_continuous f Y hY x hFjet γ z) i
  have hTi (z : PUnit.{1}⊕Fin n→ι) : Integrable (fun t=>prefixWeight A i t*T t z) volume := by
    unfold T linearCombination
    simp_rw [one_mul,mul_sum]
    exact integrable_finsetSum _ (fun γ _=>hi γ z)
  rw [← integratedTensor_linearCombination (prefixWeight A i) _ _ hi,
    ← integratedTensor_symmetrize (prefixWeight A i) T hTi]
  have hTiS (z : PUnit.{1}⊕Fin n→ι) :
      Integrable (fun t=>prefixWeight A i t*symmetrize n (T t) z) volume := by
    unfold symmetrize linearCombination
    simp_rw [mul_sum]
    apply integrable_finsetSum
    intro σ _
    simp_rw [mul_left_comm (prefixWeight A i _) ((n.factorial:ℝ)⁻¹)]
    exact (hTi (z ∘ Equiv.sumCongr (Equiv.refl PUnit.{1}) σ)).const_mul _
  funext z
  rw [integratedTensor_eval _ _ hTiS]
  let v := fun k : Fin n=>basisDir (z (.inr k))
  let π := PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι=>ℝ) (z (.inl PUnit.unit))
  let t := projIcc (0:ℝ) 1 zero_le_one i
  have hg (s : ℝ) : π (extend (jet Q x n v) s) = symmetrize n (T s) z := by
    have hq : (fun y=>extendFamily Q y s)=(fun y=>f s (extendFamily Y y s)) :=
      funext (fun y=>hfQ y s)
    rw [← jet_extendFamily Q hQ, hq]
    exact congrFun (composition_coefficient_tensor f (extendFamily Y)
      (extendFamily_contDiff Y hY) hf x n s) z
  have hI := integrable_prefix A hA (jet Q x n v) t
  change π (jet (fun y=>Y y t-d y t) x n v) = _
  rw [actual_volterra_row_jet A hA Q Y d hQ hEq x n v t,← π.integral_comp_comm hI]
  simp only [map_smul,smul_eq_mul,hg]
  let S := Icc (0:ℝ) (t:ℝ)
  have he : (fun s=>prefixWeight A i s*symmetrize n (T s) z) =
      S.indicator (fun s=>A s*symmetrize n (T s) z) := by
    funext s
    by_cases hs : s∈S <;> simp [prefixWeight,S,t,hs]
  rw [he,integral_indicator measurableSet_Icc]

end
end ColdStartV13.ImplicitRowPathExact
