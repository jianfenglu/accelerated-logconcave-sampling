import ColdStartV13.GaussianGibbsIBP

/-! Noncompact row adjoint at a true positive Gibbs density. Only
directional moments entering the actual tests are required: no
compact-support assumptions and no full-dimensional operator cap. -/
namespace ColdStartV13.VisitTestedRowIBP
open MeasureTheory InnerProductSpace ColdStartV13.GaussianGibbsIBP
open scoped BigOperators

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype I]

omit [Fintype I] in
theorem gibbs_tested_coordinate_adjoint
    (W φ N : E → ℝ) (v : E) (hW : Differentiable ℝ W)
    (hφ : Differentiable ℝ φ) (hN : Differentiable ℝ N)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hW2 : MemLp (fun x => fderiv ℝ W x v) 2 (gibbs W))
    (hφN : MemLp (fun x => φ x * N x) 2 (gibbs W))
    (hφDN : Integrable (fun x => φ x * fderiv ℝ N x v) (gibbs W))
    (hDφN : Integrable (fun x => fderiv ℝ φ x v * N x) (gibbs W)) :
    ∫ x, φ x * (fderiv ℝ W x v * N x - fderiv ℝ N x v) ∂(gibbs W) =
      ∫ x, fderiv ℝ φ x v * N x ∂(gibbs W) := by
  let G : E → ℝ := fun x => φ x * N x
  have hProd (x : E) : fderiv ℝ G x v =
      fderiv ℝ φ x v * N x + φ x * fderiv ℝ N x v := by
    change fderiv ℝ (φ * N) x v = _
    rw [((hφ x).hasFDerivAt.mul (hN x).hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hg : Integrable (fun x => fderiv ℝ G x v) (gibbs W) := by
    exact (hDφN.add hφDN).congr (ae_of_all _ fun x => (hProd x).symm)
  have h := integral_fderiv_eq_integral_score_mul W G v hW (hφ.mul hN) hZ hW2 hφN hg
  have hY : Integrable (fun x => fderiv ℝ W x v * (φ x * N x)) (gibbs W) :=
    hW2.integrable_mul hφN
  simp only [hProd, G] at h
  rw [integral_add hDφN hφDN] at h
  calc
    _ = (∫ x, fderiv ℝ W x v * (φ x * N x) ∂(gibbs W)) -
        (∫ x, φ x * fderiv ℝ N x v ∂(gibbs W)) := by
      rw [← integral_sub hY hφDN]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    _ = _ := by linarith

/-- The full row `δN` tested against a noncompact scalar score.
Both sides use the same actual density and the same array directions. -/
theorem gibbs_tested_row_adjoint
    (W φ : E → ℝ) (N : I → E → ℝ) (v : I → E) (hW : Differentiable ℝ W)
    (hφ : Differentiable ℝ φ) (hN : ∀ i, Differentiable ℝ (N i))
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hW2 : ∀ i, MemLp (fun x => fderiv ℝ W x (v i)) 2 (gibbs W))
    (hφN : ∀ i, MemLp (fun x => φ x * N i x) 2 (gibbs W))
    (hφDN : ∀ i, Integrable (fun x => φ x * fderiv ℝ (N i) x (v i)) (gibbs W))
    (hDφN : ∀ i, Integrable (fun x => fderiv ℝ φ x (v i) * N i x) (gibbs W)) :
    ∫ x, φ x * (∑ i, (fderiv ℝ W x (v i) * N i x - fderiv ℝ (N i) x (v i))) ∂(gibbs W) =
      ∫ x, (∑ i, fderiv ℝ φ x (v i) * N i x) ∂(gibbs W) := by
  classical
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ =>
      gibbs_tested_coordinate_adjoint W φ (N i) (v i) hW hφ (hN i) hZ
        (hW2 i) (hφN i) (hφDN i) (hDφN i)
  · exact fun i _ => hDφN i
  · intro i _
    have hI := ((hW2 i).integrable_mul (hφN i)).sub (hφDN i)
    refine hI.congr (ae_of_all _ fun x => ?_)
    dsimp
    ring

end ColdStartV13.VisitTestedRowIBP
