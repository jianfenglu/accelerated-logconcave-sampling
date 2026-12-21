import ColdStartV13.VisitSpareSubarray
import ColdStartV13.VisitSparePhysical

/-!
# Retain an arbitrary subset of physical row labels and recomplete the spare

The restriction is literally the selected rows. Its adjoint inserts
zeros, and the new spare coefficient accounts for all discarded mass.
-/

namespace ColdStartV13.VisitSubarrayCoordinates

open MeasureTheory ProbabilityTheory Finset WithLp ContinuousLinearMap InnerProductSpace
open VisitSpareSubarray VisitSpareAttenuation VisitArrayConditioning VisitSparePhysical
open scoped RealInnerProductSpace

noncomputable section

def keepLinear {n m d : ℕ} (i : Fin n ↪ Fin m) :
    ArraySpace m d →ₗ[ℝ] ArraySpace n d where
  toFun z := toLp 2 (fun jd : Fin n × Fin d => z (i jd.1,jd.2))
  map_add' x y := by ext k; rfl
  map_smul' c x := by ext k; rfl

def keep {n m d : ℕ} (i : Fin n ↪ Fin m) :
    ArraySpace m d →L[ℝ] ArraySpace n d :=
  (keepLinear i).toContinuousLinearMap

theorem keep_apply {n m d : ℕ} (i : Fin n ↪ Fin m) (z : ArraySpace m d)
    (jd : Fin n × Fin d) : keep i z jd = z (i jd.1,jd.2) := rfl

private theorem keep_adjoint_single {n m d : ℕ} (i : Fin n ↪ Fin m) (j : Fin n × Fin d) :
    (keep i).adjoint (EuclideanSpace.single j (1:ℝ)) =
      EuclideanSpace.single (i j.1,j.2) (1:ℝ) := by
  apply ext_inner_left ℝ
  intro z
  rw [adjoint_inner_right,EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_right]
  simp [keep_apply]

private theorem keep_single {n m d : ℕ} (i : Fin n ↪ Fin m) (j : Fin n × Fin d) :
    keep i (EuclideanSpace.single (i j.1,j.2) (1:ℝ)) = EuclideanSpace.single j (1:ℝ) := by
  ext k
  rw [keep_apply]
  rcases k with ⟨k₁,k₂⟩
  rcases j with ⟨j₁,j₂⟩
  simp [PiLp.single_apply,Prod.mk.injEq,i.injective.eq_iff]

theorem keep_coisometry {n m d : ℕ} (i : Fin n ↪ Fin m) :
    (keep (d:=d) i).comp (keep i).adjoint = ContinuousLinearMap.id ℝ (ArraySpace n d) := by
  ext z k
  rw [comp_apply,id_apply]
  have h : ⟪EuclideanSpace.single k (1:ℝ),keep i ((keep i).adjoint z)⟫ = ⟪EuclideanSpace.single k (1:ℝ),z⟫ := by
    rw [← (keep i).adjoint_inner_left,(keep i).adjoint_inner_right,
      keep_adjoint_single,keep_single]
  simpa only [EuclideanSpace.inner_single_left,map_one,one_mul] using h

theorem keep_lift {n m d : ℕ} (i : Fin n ↪ Fin m) (e : Fin m → ℝ) :
    (keep (d:=d) i).comp (lift e) = lift (fun k => e (i k)) := by
  ext z k
  rw [comp_apply,keep_apply,lift_apply,lift_apply]

def spareCompletion {n : ℕ} (e : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.snoc e (Real.sqrt (1-∑ k, (e k)^2))

theorem spareCompletion_unit {n : ℕ} (e : Fin n → ℝ) (he : ∑ k, (e k)^2 ≤ 1) :
    ∑ k, (spareCompletion e k)^2 = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [spareCompletion,Fin.snoc_castSucc,Fin.snoc_last,Real.sq_sqrt (sub_nonneg.mpr he)]
  ring

private theorem subset_square_mass {n m : ℕ} (i : Fin n ↪ Fin m) (e : Fin m → ℝ) :
    ∑ k, (e (i k))^2 ≤ ∑ k, (e k)^2 := by
  calc
    _ = ∑ x ∈ univ.map i, (e x)^2 := (Finset.sum_map _ _ (fun x => (e x)^2)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => sq_nonneg _)

theorem compressed_gain_read {n m d : ℕ} (i : Fin n ↪ Fin m) (e : Fin m → ℝ)
    (he : ∑ k, (e k)^2 = 1) (β σ : ℝ) (p : Space d) :
    let j := Fin.castSuccEmb (n:=n)
    let e' := spareCompletion (fun k => e (i k))
    ((stdGaussian (ArraySpace m d)).prod (stdGaussian (Space d))).map
      (readKeep (lift e) (keep i) ∘ canonicalGainSample (lift e) β σ p) =
      ((stdGaussian (ArraySpace (n+1) d)).prod (stdGaussian (Space d))).map
        (readKeep (lift e') (keep j) ∘ canonicalGainSample (lift e') β σ p) := by
  dsimp only
  let j := Fin.castSuccEmb (n:=n)
  let e' := spareCompletion (fun k => e (i k))
  have he' : ∑ k, (e' k)^2 = 1 :=
    spareCompletion_unit _ ((subset_square_mass i e).trans_eq he)
  apply subarray_gain_read_invariance (lift e) (lift e') (keep i) (keep j)
    (lift_isometry _ he) (lift_isometry _ he') (keep_coisometry i) (keep_coisometry j)
  rw [keep_lift,keep_lift]
  congr 1
  funext k
  simp [e',j,spareCompletion]

end
end ColdStartV13.VisitSubarrayCoordinates
