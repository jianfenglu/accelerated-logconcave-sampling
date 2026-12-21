import ColdStartV13.VisitGaussianZeroMismatch

open Set Finset MeasureTheory
open scoped NNReal
open ColdStartV13.GaussianSobolev ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitGaussianInitialMismatch
namespace ColdStartV13.VisitGaussianNativeCenterTransfer
noncomputable section
variable {ι I Ω E:Type} [Fintype ι] [Fintype I] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In the original contraction transfer, the coordinatewise RMS bound for
the solved centers is retained, not discarded after bounding the forces. -/
theorem rows (μ:Measure Ω) (A:I→I→ℝ) (l R:ℝ≥0) (e:ℝ) (he:0≤e) (hc:l*R<1)
    (ha:∀i,∑j,|A i j|≤(R:ℝ)) (D Q B:I→Ω→E)
    (md:∀i,MemLp (D i) 2 μ) (mq:∀i,MemLp (Q i) 2 μ) (mb:∀i,MemLp (B i) 2 μ)
    (hD:∀i z,D i z=B i z+∑j,A i j • Q j z) (hQ:∀j z,‖Q j z‖ ≤ l * ‖D j z‖)
    (hB:∀i,rms μ (B i)≤e):
    ∀i,rms μ (D i)≤e/(1-(l:ℝ)*R) ∧ rms μ (Q i)≤(l:ℝ)*(e/(1-(l:ℝ)*R)):=by
  have hforce:=random_error μ A l R e he hc ha D Q B md mq mb hD hQ hB
  have hreal:(l:ℝ)*(R:ℝ)<1:=by exact_mod_cast hc
  have hden:0<1-(l:ℝ)*(R:ℝ):=sub_pos.mpr hreal
  let a:=e/(1-(l:ℝ)*R)
  have hla:0≤(l:ℝ)*a:=mul_nonneg l.coe_nonneg (div_nonneg he hden.le)
  intro i
  refine ⟨?_,hforce i⟩
  calc
    rms μ (D i)≤rms μ (B i)+∑j,|A i j| *rms μ (Q j):=
      linear_error μ (A i) Q mq (B i) (D i) (mb i) (md i) (hD i)
    _≤e+∑j,|A i j| *((l:ℝ)*a):=add_le_add (hB i)
      (sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hforce j) (abs_nonneg _)))
    _≤e+(R:ℝ)*((l:ℝ)*a):=by rw [←sum_mul];exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (ha i) hla)
    _=e/(1-(l:ℝ)*R):=by
      dsimp [a]
      apply (eq_div_iff (ne_of_gt hden)).2
      calc
        _=e*(1-(l:ℝ)*(R:ℝ))+(R:ℝ)*(l:ℝ)*((e/(1-(l:ℝ)*(R:ℝ)))*(1-(l:ℝ)*(R:ℝ))):=by ring
        _=e:=by rw [div_mul_cancel₀ e (ne_of_gt hden)];ring

variable {p:ℕ} {q L:ℝ}
local notation "X" => V ι

theorem root (F:Frame p q L X) (x:X) (Y:Clock p→X→X) (μ:Measure X) (e:ℝ) (he:0≤e)
    (md:∀i,MemLp (fun z=>F.rootSolve x z i-Y i z) 2 μ)
    (mq:∀i,MemLp (qdelta F x Y i) 2 μ) (mr:∀i,MemLp (nodeError F x Y i) 2 μ)
    (hres:∀i,rms μ (nodeError F x Y i)≤e):
    ∀i,rms μ (fun z=>F.rootSolve x z i-Y i z)≤e/(1-(F.lip:ℝ)*F.rootBound) ∧
      rms μ (qdelta F x Y i)≤(F.lip:ℝ)*(e/(1-(F.lip:ℝ)*F.rootBound)):=by
  apply rows μ (rootMatrix p) F.lip F.rootBound e he F.root_contract F.root_row _ _ _ md mq mr _ _ hres
  · intro i z
    conv_lhs => rw [F.rootSolve_eq x z i]
    unfold nodeError qdelta
    simp_rw [smul_sub,Finset.sum_sub_distrib]
    abel
  · intro j z
    exact (F.root_force_lip j).norm_sub_le _ _

end
end ColdStartV13.VisitGaussianNativeCenterTransfer
#print axioms ColdStartV13.VisitGaussianNativeCenterTransfer.root
