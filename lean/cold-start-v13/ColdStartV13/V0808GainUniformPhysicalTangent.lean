import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitStackAuxiliaryColumnIdentity

/-! Literal simultaneous reduction interpolation. The root coefficient
stays one before multiplying by length, and only the original physical
reduction coefficients carry gain velocity. The last compact spare is
not fed into this triangular-array test: its analytic velocity is
handled separately by the full-column normalization. -/
namespace ColdStartV13.V0808GainUniformPhysicalTangent
open Set MeasureTheory
open ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (bodyEmb)
open scoped BigOperators
noncomputable section
variable {p H h : ℕ}

def uniform (ζ : Reduction p H) (θ : Icc (0:ℝ) 1) : Reduction p H :=
  fun i=>⟨(θ:ℝ)*(ζ i:ℝ),
    mul_nonneg θ.2.1 (ζ i).2.1,
    (mul_le_mul_of_nonneg_right θ.2.2 (ζ i).2.1).trans
      (by simpa only [one_mul] using (ζ i).2.2)⟩

def wideTest (ζ : Reduction p H) (s : ℝ) : Fin (Total p H)→ℝ :=
  Fin.cases 0 (Fin.addCases (fun i=>s*reduced p H ζ i) (fun _=>0))

theorem retained_line (ζ : Reduction p H) (θ : Icc (0:ℝ) 1)
    (s : ℝ) (j : Fin (Total p H)) :
    retained p H (uniform ζ θ) s j=
      retained p H (uniform ζ ⟨0,by norm_num⟩) s j+(θ:ℝ)*wideTest ζ s j := by
  refine Fin.cases ?_ (fun k=>?_) j
  · simp [retained,bare,wideTest]
  · refine Fin.addCases (fun i=>?_) (fun i=>?_) k
    · simp only [retained,bare,wideTest,Fin.cases_succ,Fin.addCases_left,reduced,uniform]
      ring
    · simp only [retained,bare,wideTest,Fin.cases_succ,Fin.addCases_right,mul_zero,add_zero]

/-- Use the affine real extension of the literal unit-interval
gain path before differentiating its true fixed-width column. -/
def affine (ζ : Reduction p H) (s θ : ℝ) : Fin (Total p H)→ℝ :=
  fun j=>retained p H (uniform ζ ⟨0,by norm_num⟩) s j+θ*wideTest ζ s j

theorem normalized_line (ζ : Reduction p H) (θ : Icc (0:ℝ) 1) (s β : ℝ) :
    full β (affine ζ s θ)=full β (retained p H (uniform ζ θ) s) := by
  have h : affine ζ s θ=retained p H (uniform ζ θ) s :=
    funext (fun j=>(retained_line ζ θ s j).symm)
  exact congrArg (full β) h

theorem normalized_derivative (ζ : Reduction p H) (s : ℝ) {θ β : ℝ}
    (hPos : mass (affine ζ s θ)<β^2) (j : Fin (Total p H+1)) :
    HasDerivAt (fun u : ℝ=>full β (affine ζ s u) j)
      (tangent β (affine ζ s θ) (wideTest ζ s) j) θ := by
  apply tangent_deriv _ _ hPos
  intro i
  simpa only [affine,one_mul,zero_add] using
    (((hasDerivAt_id' θ).mul_const (wideTest ζ s i)).const_add
      (retained p H (uniform ζ ⟨0,by norm_num⟩) s i))

theorem wide_mass (hp : 1≤p) (ζ : Reduction p H) (s : ℝ) :
    mass (wideTest ζ s)≤s^2 := by
  have hB := bare_mass hp ζ
  change (∑ j,(bare p H ζ j)^2)≤2 at hB
  rw [bare_sq] at hB
  have hRed : (∑ j,(reduced p H ζ j)^2)≤1 := by linarith
  have hSum : mass (wideTest ζ s)=(∑ j,(s*reduced p H ζ j)^2) := by
    unfold mass Total wideTest
    rw [Fin.sum_univ_succ,Fin.sum_univ_add]
    simp only [Fin.cases_zero,Fin.cases_succ,Fin.addCases_left,Fin.addCases_right,
      zero_pow (by decide : (2:ℕ)≠0),Finset.sum_const_zero,zero_add,add_zero]
  rw [hSum]
  simp only [mul_pow,←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hRed (sq_nonneg s)).trans_eq (mul_one _)

def test (ζ : Reduction p (h+1)) (s : ℝ) : Fin (M p h)→ℝ :=
  Fin.snoc (wideTest ζ s ∘ (bodyEmb (p:=p) (h:=h))) 0

theorem test_body (ζ : Reduction p (h+1)) (s θ β : ℝ)
    (j : Fin (ColdStartV13.VisitActualTraceSlots.physicalCount p h+
      ColdStartV13.VisitStackAuxiliaryFullLabels.size p h)) :
    test ζ s j.castSucc=
      tangent β (affine ζ s θ) (wideTest ζ s)
        (((bodyEmb (p:=p) (h:=h)) j).castSucc) := by
  simp only [test,Fin.snoc_castSucc,Function.comp_apply,tangent,Fin.lastCases_castSucc]

theorem test_mass (hp : 1≤p) (ζ : Reduction p (h+1)) (s : ℝ) :
    (∑ j,(test ζ s j)^2)≤s^2 := by
  unfold test
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,zero_pow (by decide : (2:ℕ)≠0),add_zero,
    Function.comp_apply]
  let i := bodyEmb (p:=p) (h:=h)
  change (∑ j,(wideTest ζ s (i j))^2)≤s^2
  have hSub : (∑ k ∈ Finset.univ.map i,(wideTest ζ s k)^2)≤
      ∑ k,(wideTest ζ s k)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _=>sq_nonneg _)
  rw [Finset.sum_map] at hSub
  exact hSub.trans (wide_mass hp ζ s)

end
end ColdStartV13.V0808GainUniformPhysicalTangent
#assert_standard_axioms ColdStartV13.V0808GainUniformPhysicalTangent.retained_line
#assert_standard_axioms ColdStartV13.V0808GainUniformPhysicalTangent.normalized_derivative
#assert_standard_axioms ColdStartV13.V0808GainUniformPhysicalTangent.test_body
#assert_standard_axioms ColdStartV13.V0808GainUniformPhysicalTangent.test_mass
#print axioms ColdStartV13.V0808GainUniformPhysicalTangent.test_mass
