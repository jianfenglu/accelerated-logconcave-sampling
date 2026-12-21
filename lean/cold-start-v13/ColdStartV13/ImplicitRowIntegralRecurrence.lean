import ColdStartV13.ImplicitRowIntegralJet
import ColdStartV13.ImplicitRowIntegralTensor
import ColdStartV13.ImplicitRowFiniteRecurrence

/-!
# Exact continuum Taylor rows and their assembled tensor estimates

A signed integral of analytic force terms gives actual normalized
jet tensors. The finite ordered-composition sum and permutation
average commute with this integral; all split and tested budgets
therefore transfer with the manuscript's exact absolute row mass.
-/

namespace ColdStartV13.ImplicitRowIntegralRecurrence

open Filter Finset MeasureTheory Polynomial
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorSums ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowMajorant
open ColdStartV13.ImplicitRowIntegralJet ColdStartV13.ImplicitRowIntegralTensor
open scoped ContDiff

noncomputable section

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}

omit [MeasurableSpace Ω] in
/-- Pointwise composition coefficients, with the exact permutation
average and no assumption that individual ordered terms are
symmetric. -/
theorem composition_coefficient_tensor (f : Ω→V ι→V ι) (Y : V ι→Ω→V ι)
    (hY : ∀ t,ContDiff ℝ ω (fun y=>Y y t)) (hf : ∀ t,ContDiff ℝ ω (f t))
    (x : V ι) (n : ℕ) (t : Ω) :
    coeffTensor (jet (fun y=>f t (Y y t)) x n) =
      symmetrize n (linearCombination (fun _ : Composition n=>1)
        (orderedTensor f Y x t)) := by
  funext z
  let v := fun k : Fin n=>basisDir (z (.inr k))
  let π := PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι=>ℝ) (z (.inl PUnit.unit))
  have hE := congrArg π (jet_comp_apply ((hY t).contDiffAt (x:=x)).analyticAt
    ((hf t).contDiffAt (x:=Y x t)).analyticAt n v)
  simp only [map_sum,map_smul,smul_eq_mul] at hE
  rw [mul_sum] at hE
  simpa only [coeffTensor,orderedTensor,linearCombination,symmetrize,
    rename,Function.comp_apply,Equiv.sumCongr_apply,Equiv.refl_apply,
    Sum.map_inl,Sum.map_inr,one_mul,π,v,PiLp.proj_apply,Function.comp_def] using hE

omit [DecidableEq ι] in
theorem integratedTensor_linearCombination {J S : Type*} [Fintype J] [Fintype S]
    (A : Ω→ℝ) (w : J→ℝ) (T : Ω→J→Tensor S ι)
    (hi : ∀ j z,Integrable (fun t=>A t*T t j z) μ) :
    integratedTensor μ A (fun t=>linearCombination w (T t)) =
      linearCombination w (fun j=>integratedTensor μ A (fun t=>T t j)) := by
  funext z
  have he (t : Ω) : A t*linearCombination w (T t) z = ∑ j,w j*(A t*T t j z) := by
    unfold linearCombination
    rw [mul_sum]
    exact sum_congr rfl (fun j _=>by ring)
  rw [integratedTensor_eval A _ (fun v=>by
    have he' (t : Ω) : A t*linearCombination w (T t) v=∑ j,w j*(A t*T t j v) := by
      unfold linearCombination
      rw [mul_sum]
      exact sum_congr rfl (fun j _=>by ring)
    simp_rw [he']
    exact integrable_finsetSum _ (fun j _=>(hi j v).const_mul (w j)))]
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _=>(hi j z).const_mul (w j))]
  simp only [linearCombination,integratedTensor_eval A _ (fun q=>hi _ q),integral_const_mul]

omit [DecidableEq ι] in
theorem integratedTensor_rename {S T : Type*} [Fintype S] [Fintype T]
    (A : Ω→ℝ) (B : Ω→Tensor S ι) (e : S≃T)
    (hi : ∀ z,Integrable (fun t=>A t*B t z) μ) :
    integratedTensor μ A (fun t=>rename e (B t)) =
      rename e (integratedTensor μ A B) := by
  funext z
  exact (integratedTensor_eval A _ (fun v=>hi (v ∘ e)) z).trans
    (integratedTensor_eval A B hi (z ∘ e)).symm

omit [DecidableEq ι] in
theorem integratedTensor_symmetrize {n : ℕ} (A : Ω→ℝ)
    (B : Ω→Tensor (PUnit.{1}⊕Fin n) ι)
    (hi : ∀ z,Integrable (fun t=>A t*B t z) μ) :
    integratedTensor μ A (fun t=>symmetrize n (B t)) =
      symmetrize n (integratedTensor μ A B) := by
  unfold symmetrize
  rw [integratedTensor_linearCombination A
    (fun _ : Equiv.Perm (Fin n)=>(n.factorial:ℝ)⁻¹)
    (fun t σ=>rename (Equiv.sumCongr (Equiv.refl PUnit.{1}) σ) (B t))
    (fun σ z=>hi (z ∘ Equiv.sumCongr (Equiv.refl PUnit.{1}) σ))]
  congr 1
  funext σ
  exact integratedTensor_rename A B _ hi

/-- Taylor identity for the physical continuum equation given a
common analytic envelope for the composed force contributions.
The derivatives in the conclusion are the actual Fréchet
derivatives and not independent formal variables. -/
theorem actual_integral_row_tensor (A : Ω→Ω→ℝ) (f : Ω→V ι→V ι)
    (Y d : V ι→Ω→V ι) (hY : ∀ t,ContDiff ℝ ω (fun y=>Y y t))
    (hf : ∀ t,ContDiff ℝ ω (f t))
    (h : ∀ y i,Y y i-d y i=∫ t,A i t • f t (Y y t) ∂μ)
    (i : Ω) (x : V ι) (n : ℕ)
    (M : Ω→ℝ) (hM : Integrable M μ) {R : NNReal} (hR : 0<R)
    (hI : ∀ k,Integrable (fun t=>jet (fun y=>A i t • f t (Y y t)) x k) μ)
    (hB : ∀ k,∀ᵐ t ∂μ,‖jet (fun y=>A i t • f t (Y y t)) x k‖*(R:ℝ)^k≤M t)
    (hAt : ∀ᵐ t ∂μ,HasFPowerSeriesOnBall
      (fun y=>A i t • f t (Y y t)) (jet (fun y=>A i t • f t (Y y t)) x) x R)
    (hi : ∀ γ : Composition n,∀ z,Integrable (fun t=>A i t*orderedTensor f Y x t γ z) μ) :
    rowTensor Y d x n i =
      symmetrize n (linearCombination (fun _ : Composition n=>1)
        (fun γ=>integratedTensor μ (A i) (fun t=>orderedTensor f Y x t γ))) := by
  let T := fun t=>linearCombination (fun _ : Composition n=>1) (orderedTensor f Y x t)
  have hTi (z : PUnit.{1}⊕Fin n→ι) : Integrable (fun t=>A i t*T t z) μ := by
    unfold T linearCombination
    simp_rw [one_mul,mul_sum]
    exact integrable_finsetSum _ (fun γ _=>hi γ z)
  rw [← integratedTensor_linearCombination (A i) _ _ hi,← integratedTensor_symmetrize (A i) T hTi]
  funext z
  let v := fun k : Fin n=>basisDir (z (.inr k))
  let π := PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι=>ℝ) (z (.inl PUnit.unit))
  have hsm (t : Ω) : jet (fun y=>A i t • f t (Y y t)) x n v =
      A i t • jet (fun y=>f t (Y y t)) x n v := by
    have hc : ContDiffAt ℝ n (fun y=>f t (Y y t)) x :=
      (((hf t).comp (hY t)).of_le (by simp)).contDiffAt
    simp only [jet,smul_apply,iteratedFDeriv_const_smul_apply' hc]
    exact smul_comm _ _ _
  have he := congrArg π (integrated_actualJet (μ:=μ) (fun t y=>A i t • f t (Y y t))
    M hM x hR hI hB hAt n v)
  have hvi : Integrable (fun t=>jet (fun y=>A i t • f t (Y y t)) x n v) μ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n=>V ι) (V ι) v).integrable_comp (hI n)
  rw [← π.integral_comp_comm hvi] at he
  simp only [hsm,map_smul,smul_eq_mul] at he
  have hTiS (q : PUnit.{1}⊕Fin n→ι) : Integrable (fun t=>A i t*symmetrize n (T t) q) μ := by
    unfold symmetrize linearCombination
    simp_rw [mul_sum]
    apply integrable_finsetSum
    intro σ _
    simp_rw [mul_left_comm (A i _) ((n.factorial:ℝ)⁻¹)]
    exact (hTi (q ∘ Equiv.sumCongr (Equiv.refl PUnit.{1}) σ)).const_mul _
  rw [integratedTensor_eval _ _ hTiS]
  have hx : (fun y=>Y y i-d y i)=(fun y=>∫ t,A i t • f t (Y y t) ∂μ) := funext (fun y=>h y i)
  have heq (t : Ω) : π (jet (fun y=>f t (Y y t)) x n v) = symmetrize n (T t) z :=
    congrFun (composition_coefficient_tensor f Y hY hf x n t) z
  simp_rw [heq] at he
  simpa only [rowTensor,coeffTensor,hx,π,v,PiLp.proj_apply] using he

end
end ColdStartV13.ImplicitRowIntegralRecurrence
