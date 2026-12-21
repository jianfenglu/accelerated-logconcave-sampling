import ColdStartV13.GaussianSobolev
import ColdStartV13.RelativeDeBruijn
import Mathlib.Analysis.Calculus.ContDiff.Basic
import ColdStartV13.CumulantMajorant

open MeasureTheory Set Filter InnerProductSpace Finset
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.RelativeDeBruijn
open scoped Topology ContDiff
open ColdStartV13.CumulantMajorant (energy)

namespace ColdStartV13.GainHeatCoordinateJets

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem iterated_one_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E→ℝ) (y : E) (m : Fin 1→E) :
    iteratedFDeriv ℝ 1 f y m = directional f (m 0) y := by
  exact iteratedFDeriv_one_apply m

theorem directional₂_eq_jet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E→ℝ} (hf : ContDiff ℝ 2 f) (y u v : E) :
    directional (directional f u) v y = iteratedFDeriv ℝ 2 f y (Fin.cons v (fun _ : Fin 1 => u)) := by
  have hd := ((hf.iteratedFDeriv_right (i:=1) (m:=1) (by norm_num)).differentiable_one y)
  rw [hd.iteratedFDeriv_succ_apply_left']
  simp only [Fin.cons_zero,Fin.tail_cons,iterated_one_aux]
  rfl

theorem directional₃_eq_jet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E→ℝ} (hf : ContDiff ℝ 3 f) (y u v w : E) :
    directional (directional (directional f u) v) w y =
      iteratedFDeriv ℝ 3 f y (Fin.cons w (Fin.cons v (fun _ : Fin 1 => u))) := by
  have hd := ((hf.iteratedFDeriv_right (i:=2) (m:=1) (by norm_num)).differentiable_one y)
  have h2 := hf.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  rw [hd.iteratedFDeriv_succ_apply_left']
  simp only [Fin.cons_zero,Fin.tail_cons,← directional₂_eq_jet h2]
  rfl

omit [DecidableEq ι] in
theorem energy_cons (n : ℕ) (f : (Fin (n+1)→ι)→ℝ) :
    energy f = ∑ i : ι, energy (fun k : Fin n→ι => f (Fin.cons i k)) := by
  let e : (Fin (n+1)→ι) ≃ ι × (Fin n→ι) :=
    ⟨fun k => (k 0,Fin.tail k),fun p => Fin.cons p.1 p.2,
      fun k => Fin.cons_self_tail k,fun p => by simp⟩
  unfold energy
  rw [← Fintype.sum_prod_type (f:=fun p : ι × (Fin n→ι) => (f (Fin.cons p.1 p.2))^2)]
  exact Fintype.sum_equiv e _ _ (fun k => by simp [e])

omit [DecidableEq ι] in
theorem energy_one (f : (Fin 1 → ι) → ℝ) : energy f = ∑ i : ι, f (fun _ => i)^2 := by
  unfold energy
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ ?_
  intro k
  have ht : k = fun _ => k 0 := by
    funext j
    rw [Subsingleton.elim j 0]
  exact congrArg (fun w => f w ^ 2) ht

end
end ColdStartV13.GainHeatCoordinateJets
