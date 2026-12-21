import ColdStartV13.VisitFreshCoordinateEnergy
open MeasureTheory ProbabilityTheory
namespace ColdStartV13.VisitFreshProductBasis
noncomputable section
structure BoundedBasis {ι P : Type*} [Fintype ι] [NormedAddCommGroup P] [NormedSpace ℝ P]
    (b : Module.Basis ι ℝ P) : Prop where
  point : ∀ i, ‖b i‖≤1
  coord : ∀ z i, |b.repr z i|≤‖z‖
theorem hilbert {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) : BoundedBasis b.toBasis := by
  constructor
  · intro i;exact (b.orthonormal.norm_eq_one i).le
  · intro z i
    rw [b.coe_toBasis_repr_apply,b.repr_apply_apply]
    simpa only [b.orthonormal.norm_eq_one,one_mul] using abs_real_inner_le_norm (b i) z
theorem product {E F ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] [Fintype κ]
    {b : Module.Basis ι ℝ E} {c : Module.Basis κ ℝ F}
    (hb : BoundedBasis b) (hc : BoundedBasis c) : BoundedBasis (b.prod c) := by
  constructor
  · intro i; cases i with
    | inl i =>
      rw [Prod.norm_def,Module.Basis.prod_apply_inl_fst,Module.Basis.prod_apply_inl_snd,norm_zero]
      exact max_le (hb.point i) zero_le_one
    | inr i =>
      rw [Prod.norm_def,Module.Basis.prod_apply_inr_fst,Module.Basis.prod_apply_inr_snd,norm_zero]
      exact max_le zero_le_one (hc.point i)
  · intro z i; cases i with
    | inl i => exact (hb.coord z.1 i).trans (norm_fst_le z)
    | inr i => exact (hc.coord z.2 i).trans (norm_snd_le z)

theorem scalar_size {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    let b := (stdOrthonormalBasis ℝ E).toBasis
    BoundedBasis (b.prod b) := product (hilbert (stdOrthonormalBasis ℝ E)) (hilbert (stdOrthonormalBasis ℝ E))
theorem pair_size {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    let b := (stdOrthonormalBasis ℝ E).toBasis
    BoundedBasis (b.prod (b.prod b)) := product (hilbert (stdOrthonormalBasis ℝ E)) scalar_size
#print axioms scalar_size
#print axioms pair_size
end
end ColdStartV13.VisitFreshProductBasis

