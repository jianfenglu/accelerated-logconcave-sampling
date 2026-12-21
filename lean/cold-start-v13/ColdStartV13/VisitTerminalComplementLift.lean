import ColdStartV13.VisitComplementCoordinates
import ColdStartV13.VisitTerminalDiscardedFrame
import Mathlib.Analysis.InnerProductSpace.ProdL2

namespace ColdStartV13.VisitTerminalComplementLift

open MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp Finset
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitTerminalDiscardedFrame
open ColdStartV13.VisitTerminalPhysicalFrame ColdStartV13.VisitTerminalRankLift
open scoped RealInnerProductSpace
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
abbrev vec (I : Type*) := EuclideanSpace ℝ I

/-- Physical row inclusion for the original finite labels, including
the auxiliary position index; no relabeling of a signed row. -/
def lift (a : vec I) : vec J→L[ℝ]vec (I×J) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => toLp 2 (fun ij => a ij.1*u ij.2)
    map_add' := by
      intro u v
      ext ij
      change a ij.1*(u ij.2+v ij.2)=a ij.1*u ij.2+a ij.1*v ij.2
      ring
    map_smul' := by
      intro c u
      ext ij
      change a ij.1*(c*u ij.2)=c*(a ij.1*u ij.2)
      ring
  }

theorem lift_inner (a b : vec I) (u v : vec J) :
    inner ℝ (lift a u) (lift b v) = inner ℝ a b*inner ℝ u v := by
  simp only [PiLp.inner_apply,Fintype.sum_prod_type,Real.inner_apply]
  change (∑ i, ∑ j, (a i*u j)*(b i*v j)) = (∑ i,a i*b i)*(∑ j,u j*v j)
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

def twoLift (a b : vec I) : WithLp 2 (vec J×vec J)→L[ℝ]vec (I×J) :=
  (lift a).comp (WithLp.fstL 2 ℝ (vec J) (vec J))+
  (lift b).comp (WithLp.sndL 2 ℝ (vec J) (vec J))

theorem twoLift_inner (a b : vec I)
    (haa : inner ℝ a a=1) (hbb : inner ℝ b b=1) (hab : inner ℝ a b=0)
    (u v : WithLp 2 (vec J×vec J)) :
    inner ℝ (twoLift a b u) (twoLift a b v) = inner ℝ u v := by
  have hba : inner ℝ b a=0 := (real_inner_comm a b).trans hab
  change inner ℝ (lift a u.ofLp.1+lift b u.ofLp.2) (lift a v.ofLp.1+lift b v.ofLp.2)=_
  simp only [inner_add_left,inner_add_right,lift_inner,haa,hbb,hab,hba,one_mul,zero_mul,zero_add,
    add_zero,WithLp.prod_inner_apply]

theorem twoLift_isometry (a b : vec I)
    (haa : inner ℝ a a=1) (hbb : inner ℝ b b=1) (hab : inner ℝ a b=0) :
    let Q := twoLift (J:=J) a b
    Q.adjoint.comp Q=ContinuousLinearMap.id ℝ (WithLp 2 (vec J×vec J)) := by
  intro Q
  ext1 u
  apply ext_inner_left ℝ
  intro v
  change inner ℝ v (Q.adjoint (Q u))=inner ℝ v u
  rw [Q.adjoint_inner_right]
  exact twoLift_inner a b haa hbb hab v u

/-- The discarded reference really is the standard Gaussian on the
orthogonal complement of the two actual noisy read axes. -/
theorem native_reference {d k H : ℕ} (hk : 1≤k) (g j p : ℝ) (hp : chi k H g j<p) :
    let n := impulse k H g j
    let v := (gain p)⁻¹ • L (ell k H g j) p (chi k H g j) (col k H g j)
    let Q := twoLift (J:=Fin d) n v
    ∃ hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ (WithLp 2 (vec (Fin d)×vec (Fin d))),
      (stdGaussian (vec (Option (Fin (VisitArrayConditioning.actualCount k H))×Fin d))).map
        (remComp Q hQ) = stdGaussian (Complement Q) := by
  intro n v Q
  obtain ⟨he,hl,hle,hln,hen,hn,hχ,_⟩ := coords hk g j
  obtain ⟨hN,hV,hVN⟩ := actual_axes (ell k H g j) (col k H g j) n hχ hp
    hl he hn hle hln hen
  have hNV : inner ℝ n v=0 := (real_inner_comm v n).trans hVN
  exact ⟨twoLift_isometry n v hN hV hNV,
    remComp_stdGaussian Q (twoLift_isometry n v hN hV hNV)⟩

#print axioms native_reference

end
end ColdStartV13.VisitTerminalComplementLift
