import ColdStartV13.GaussianSobolev
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! The exact product/coordinate identification of the two independent
Gaussian blocks in the skew step. -/
namespace ColdStartV13.ClockJoinedGaussian
open MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev
noncomputable section
variable {ι : Type} [Fintype ι]
local notation "W" => V ι
local notation "X" => V (ι⊕ι)

/-- The ordinary product (with its product measurable space) and the
joined Euclidean space are identified without changing either Gaussian. -/
def split : X ≃ᵐ W × W :=
  (MeasurableEquiv.toLp 2 ((ι⊕ι)→ℝ)).symm.trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : ι⊕ι => ℝ)).trans
      ((MeasurableEquiv.toLp 2 (ι→ℝ)).prodCongr (MeasurableEquiv.toLp 2 (ι→ℝ))))

@[simp] theorem split_left (z : X) (i : ι) :
    (split z).1 i=z (.inl i) := rfl

@[simp] theorem split_right (z : X) (i : ι) :
    (split z).2 i=z (.inr i) := rfl

@[simp] theorem join_inl (p : W×W) (i : ι) :
    (split (ι:=ι)).symm p (.inl i)=p.1 i := rfl

@[simp] theorem join_inr (p : W×W) (i : ι) :
    (split (ι:=ι)).symm p (.inr i)=p.2 i := rfl

theorem split_preserving : MeasurePreserving (split (ι:=ι))
    (gaussian (ι⊕ι)) ((gaussian ι).prod (gaussian ι)) := by
  simp only [gaussian_eq_stdGaussian]
  let μ : Measure (ι→ℝ) := Measure.pi (fun _ : ι=>gaussianReal 0 1)
  let μsum : Measure ((ι⊕ι)→ℝ) := Measure.pi (fun _ : ι⊕ι=>gaussianReal 0 1)
  let elong : (ι→ℝ) ≃ᵐ W := MeasurableEquiv.toLp 2 _
  let elarge : ((ι⊕ι)→ℝ) ≃ᵐ X := MeasurableEquiv.toLp 2 _
  have helong : MeasurePreserving elong μ (stdGaussian W) :=
    ⟨elong.measurable, map_pi_eq_stdGaussian⟩
  have hlarge : MeasurePreserving elarge μsum (stdGaussian X) :=
    ⟨elarge.measurable, map_pi_eq_stdGaussian⟩
  have hsum : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι⊕ι => ℝ))
      μsum (μ.prod μ) :=
    measurePreserving_sumPiEquivProdPi (fun _ : ι⊕ι=>gaussianReal 0 1)
  exact ((helong.prod helong).comp hsum).comp hlarge.symm

theorem join_preserving : MeasurePreserving (split (ι:=ι)).symm
    ((gaussian ι).prod (gaussian ι)) (gaussian (ι⊕ι)) :=
  split_preserving.symm

end
end ColdStartV13.ClockJoinedGaussian
#print axioms ColdStartV13.ClockJoinedGaussian.split_preserving
#print axioms ColdStartV13.ClockJoinedGaussian.join_preserving
