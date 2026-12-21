import ColdStartV13.VisitFreshSameTapeTaylor
import Mathlib.LinearAlgebra.Basis.Prod
namespace ColdStartV13.VisitFreshCoordinateEnergy
open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators
noncomputable section
variable {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {ι : Type*} [Fintype ι]
/-- No Hilbert structure is silently assigned to the product max norm. Fixed
coordinate directions bound the norm even for a tape-dependent inverse. -/
theorem pulled_covector_bound (b : Module.Basis ι ℝ P) (hb : ∀ z i, |b.repr z i|≤‖z‖)
    (L : P→L[ℝ]ℝ) (I : X→L[ℝ]P) {M : ℝ} (hM : ‖I‖≤M) :
    ‖L.comp I‖^2 ≤ M^2*(Fintype.card ι : ℝ)*∑ i, (L (b i))^2 := by
  classical
  have hL : ‖L‖≤∑ i, |L (b i)| := by
    apply L.opNorm_le_bound (Finset.sum_nonneg fun _ _=>abs_nonneg _)
    intro v
    calc ‖L v‖ = ‖∑ i, (b.repr v i) • L (b i)‖ := by
                    have he := congrArg (fun z=>L z) (b.sum_repr v)
                    simp only [map_sum,map_smul] at he
                    rw [he]
         _ ≤ ∑ i, ‖(b.repr v i) • L (b i)‖ := norm_sum_le ..
         _ ≤ ∑ i, ‖v‖*|L (b i)| := by
                apply Finset.sum_le_sum;intro i hi;rw [norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_right (hb v i) (abs_nonneg _)
         _ = _ := by rw [←Finset.mul_sum,mul_comm]
  have hs : (∑ i, |L (b i)|)^2 ≤ (Fintype.card ι:ℝ)*∑ i, (L (b i))^2 := by
    simpa using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι=>(1:ℝ)) (fun i=>|L (b i)|))
  have hm : 0≤M := (norm_nonneg I).trans hM
  have hi := (L.opNorm_comp_le I).trans (mul_le_mul hL hM (norm_nonneg _) (Finset.sum_nonneg fun _ _=>abs_nonneg _))
  calc ‖L.comp I‖^2 ≤ ((∑ i, |L (b i)|)*M)^2 := pow_le_pow_left₀ (norm_nonneg _) hi 2
       _ = M^2*(∑ i, |L (b i)|)^2 := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_left hs (sq_nonneg M)).trans_eq (by ring)

theorem pulled_covector_energy {Ω : Type*} [MeasurableSpace Ω] (γ : Measure Ω)
    (b : Module.Basis ι ℝ P) (hb : ∀ z i, |b.repr z i|≤‖z‖)
    (L : Ω→P→L[ℝ]ℝ) (I : Ω→X→L[ℝ]P) {M R : ℝ} (hI : ∀ a, ‖I a‖≤M)
    (hm : AEStronglyMeasurable (fun a=>‖(L a).comp (I a)‖^2) γ)
    (hi : ∀ i, Integrable (fun a=> (L a (b i))^2) γ)
    (hR : ∀ i, (∫ a, (L a (b i))^2 ∂γ)≤R) :
    (∫ a, ‖(L a).comp (I a)‖^2 ∂γ)≤M^2*(Fintype.card ι : ℝ)^2*R := by
  classical
  let N := (Fintype.card ι:ℝ)
  have hN : 0≤N := Nat.cast_nonneg _
  have hs : Integrable (fun a=>∑ i, (L a (b i))^2) γ := integrable_finsetSum _ (fun i _=>hi i)
  have hmaj := hs.const_mul (M^2*N)
  have hp (a : Ω) := pulled_covector_bound b hb (L a) (I a) (hI a)
  have hl : Integrable (fun a=>‖(L a).comp (I a)‖^2) γ := hmaj.mono' hm (by
    filter_upwards with a; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hp a)
  have ht := integral_mono hl hmaj hp
  change (∫ a, ‖(L a).comp (I a)‖^2 ∂γ) ≤ ∫ a, (M^2*N)*∑ i, (L a (b i))^2 ∂γ at ht
  rw [integral_const_mul,integral_finsetSum _ (fun i _=>hi i)] at ht
  have hsum : (∑ i, ∫ a, (L a (b i))^2 ∂γ) ≤ N*R :=
    (Finset.sum_le_sum (g:=fun _=>R) (fun i _=>hR i)).trans_eq (by simp [N])
  exact ht.trans ((mul_le_mul_of_nonneg_left hsum (mul_nonneg (sq_nonneg M) hN)).trans_eq (by unfold N;ring))
#print axioms pulled_covector_bound
#print axioms pulled_covector_energy
end
end ColdStartV13.VisitFreshCoordinateEnergy

