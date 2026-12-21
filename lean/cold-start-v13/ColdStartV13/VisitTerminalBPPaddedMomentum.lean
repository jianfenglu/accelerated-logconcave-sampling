import ColdStartV13.VisitTerminalComplementLift
import ColdStartV13.VisitJointPhaseWhite

namespace ColdStartV13.VisitTerminalBPPaddedMomentum
open MeasureTheory ProbabilityTheory WithLp InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitTerminalComplementLift (vec)
open ColdStartV13.VisitJointPhaseWhite
noncomputable section
abbrev Old (m d : ℕ) := WithLp 2 (vec (Fin (m+1)×Fin d)×vec (Fin d))
abbrev New (m d : ℕ) := vec (Option (Fin (m+1))×Fin d)

/-- Full momentum packing, with every original A′/spare slot untouched
and the actual independent Gaussian inserted at the distinguished none.
It is an isometry, not just a finite-dimensional measurable bijection. -/
def pack (m d : ℕ) : Old m d ≃ₗᵢ[ℝ] New m d where
  toLinearEquiv :=
    { toFun := fun z=>toLp 2 (fun ij : Option (Fin (m+1))×Fin d=>
          ij.1.elim (z.ofLp.2 ij.2) (fun j=>z.ofLp.1 (j,ij.2)))
      invFun := fun z=>toLp 2 (toLp 2 (fun ij : Fin (m+1)×Fin d=>z (some ij.1,ij.2)),
        toLp 2 (fun k : Fin d=>z (none,k)))
      left_inv := by intro z; rfl
      right_inv := by
        intro z; ext ij
        rcases ij with ⟨i,j⟩
        cases i <;> rfl
      map_add' := by
        intro x y; ext ij; rcases ij with ⟨i,j⟩; cases i <;> rfl
      map_smul' := by
        intro c z; ext ij; rcases ij with ⟨i,j⟩; cases i <;> rfl }
  norm_map' := by
    intro z
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,←real_inner_self_eq_norm_sq (x:=z),
      WithLp.prod_inner_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    simp only [Fintype.sum_prod_type,Fintype.sum_option]
    exact add_comm _ _

theorem input {m d : ℕ} (x : vec (Fin (m+1)×Fin d)×vec (Fin d))
    (i : Option (Fin (m+1))) (j : Fin d) :
    pack m d (toLp 2 x) (i,j)=i.elim (x.2 j) (fun v=>x.1 (v,j)) := rfl

/-- Independent Gaussian whitening in the actual two Hilbert factors,
whose dimensions need not coincide. This is the direct two-character
function proof of the stock same-type identity. -/
theorem cross_gaussian_product_toL2 {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] :
    ((stdGaussian U).prod (stdGaussian V)).map (WithLp.toLp 2) =
      stdGaussian (WithLp 2 (U×V)) := by
  let : CompleteSpace (WithLp 2 (U×V)) := FiniteDimensional.complete ℝ (WithLp 2 (U×V))
  let μ := ((stdGaussian U).prod (stdGaussian V)).map (WithLp.toLp 2)
  have hm : Measurable (WithLp.toLp 2 : U×V → WithLp 2 (U×V)) := WithLp.measurable_toLp 2 _
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_stdGaussian,charFun_apply,integral_map hm.aemeasurable (by fun_prop)]
  simp only [WithLp.prod_inner_apply,Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [integral_prod_mul (fun z : U=>Complex.exp (↑⟪z,t.ofLp.1⟫_ℝ * Complex.I))
    (fun z : V=>Complex.exp (↑⟪z,t.ofLp.2⟫_ℝ * Complex.I))]
  rw [←charFun_apply,←charFun_apply,charFun_stdGaussian,charFun_stdGaussian,←Complex.exp_add]
  have hNorm : (‖t‖ : ℂ)^2=(‖t.ofLp.1‖ : ℂ)^2+(‖t.ofLp.2‖ : ℂ)^2 := by
    exact_mod_cast (WithLp.prod_norm_sq_eq_of_L2 t)
  rw [hNorm]
  congr 1
  ring

/-- The original packed product reference becomes precisely one standard
Gaussian on the native padded coordinates. -/
theorem reference (m d : ℕ) :
    ((stdGaussian (vec (Fin (m+1)×Fin d))).prod (stdGaussian (vec (Fin d)))).map
      ((pack m d) ∘ toLp 2)=stdGaussian (New m d) := by
  rw [←Measure.map_map (pack m d).continuous.measurable (WithLp.measurable_toLp 2 _),
    cross_gaussian_product_toL2,stdGaussian_map (pack m d)]

end
end ColdStartV13.VisitTerminalBPPaddedMomentum
#print axioms ColdStartV13.VisitTerminalBPPaddedMomentum.reference
#print axioms ColdStartV13.VisitTerminalBPPaddedMomentum.cross_gaussian_product_toL2
