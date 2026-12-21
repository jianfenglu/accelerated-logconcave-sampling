import ColdStartV13.ImplicitRowAffineStars
import ColdStartV13.ImplicitRowStarCML
import ColdStartV13.ImplicitRowTaylor

/-!
# The transported affine test is the actual affine derivative

Passing a test vector through a one-input affine child in the
coordinate contraction applies the original linear derivative,
not its transpose and not an independently chosen test vector.
-/

namespace ColdStartV13.ImplicitRowAffinePush

open Finset ColdStartV13.GaussianSobolev
open ColdStartV13.ImplicitRowAffineStars ColdStartV13.ImplicitRowStarCML
open ColdStartV13.ImplicitRowTaylor ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowContractions
open private ColdStartV13.ImplicitRowStarCML.basisDir_sum from ColdStartV13.ImplicitRowStarCML
open scoped ContDiff

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Actual affine-cell Taylor coefficient is its linear part in
degree one; constant offsets do not affect the test. -/
theorem affine_jet_one_apply (L : V ι→L[ℝ] V ι) (z x : V ι) (v : Fin 1→V ι) :
    jet (fun y=>L y+z) x 1 v = L (v 0) := by
  simp [jet,iteratedFDeriv_one_apply,fderiv_add_const,L.fderiv]

omit [DecidableEq ι] in
/-- All order-two and higher coefficients of an actual affine
cell vanish. -/
theorem affine_jet_higher_zero (L : V ι→L[ℝ] V ι) (z x : V ι) (n : ℕ) (hn : 1<n) :
    jet (fun y=>L y+z) x n = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have hk : k≠0 := by omega
  ext1 v
  simp [jet,iteratedFDeriv_succ_apply_right,iteratedFDeriv_const_of_ne hk]

/-- Exactly one coordinate input means the tested array pushes the
vector by the affine derivative itself. -/
theorem affinePush_actual_jet {n : ℕ} (e : Fin n≃PUnit.{1}) (L : V ι→L[ℝ] V ι)
    (z x : V ι) (w : ι→ℝ) :
    affinePush e (fun u => jet (fun y=>L y+z) x n (fun i=>basisDir (u (.inl i))) (u (.inr PUnit.unit))) w =
      fun s=> (L (WithLp.toLp 2 w)) s := by
  have h1 : n=1 := by simpa using Fintype.card_congr e
  subst n
  funext s
  unfold affinePush
  simp only [affine_jet_one_apply,Sum.elim_inl,Sum.elim_inr]
  let π := PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι=>ℝ) s
  have hvec := ColdStartV13.ImplicitRowStarCML.basisDir_sum (WithLp.toLp 2 w)
  have h := congrArg (π.comp L) hvec
  simpa [π, ContinuousLinearMap.comp_apply, map_sum, map_smul, PiLp.proj_apply] using h

variable {I B K : Type*} [Fintype I] [Fintype B] [Fintype K]

/-- Squared form of the scalar block energy transfer for the
row-budget comparison. Block test arrays are their exact Gram
coordinates under each local force Hessian. -/
theorem affine_block_squared_row {w : I→ℝ} {L H : ℝ}
    (a : I→B→ℝ) (U : I→B×K→ℝ) (hw : ∀ i,0≤w i) (ha : ∀ i,energy (a i)≤1)
    (hH : ∑ i,w i*energy (U i)≤L*H) :
    (∑ i,w i*energy (fun k=>∑ b,a i b*U i (b,k)))≤L*H := by
  apply le_trans _ hH
  exact sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (scalar_block_gram_contraction (ha i) (U i)) (hw i))

end
end ColdStartV13.ImplicitRowAffinePush
