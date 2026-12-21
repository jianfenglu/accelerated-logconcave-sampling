import ColdStartV13.VisitTerminalComplementLift

namespace ColdStartV13.VisitTerminalBetaOriginalRowFrame
open MeasureTheory WithLp ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitComplementCoordinates
open ColdStartV13.VisitTerminalComplementLift (vec lift lift_inner)
noncomputable section
variable {I J Y : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The one retained N axis of the old original Euclidean bank is
split by its exact isometric lift. Both old momentum directions e,d₀
are orthogonal to N and therefore are literal linear reads of the
same discarded old Haar coordinates, not functions of the retained N. -/
theorem actual (n e d₀ : vec I) (hn : inner ℝ n n=1)
    (he : inner ℝ e n=0) (hd : inner ℝ d₀ n=0) :
    let Q := lift (J:=J) n
    ∃ hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ (vec J),
      let K := Complement Q
      let A : (Y×vec (I×J))≃L[ℝ]((Y×vec J)×K) :=
        ((ContinuousLinearEquiv.refl ℝ Y).prodCongr
          ((readCompIsometry Q hQ).toContinuousLinearEquiv.trans
            (WithLp.prodContinuousLinearEquiv 2 ℝ (vec J) K))).trans
          (ContinuousLinearEquiv.prodAssoc ℝ Y (vec J) K).symm
      let Z : K→L[ℝ](vec J×vec J) :=
        ((lift (J:=J) e).adjoint.comp K.subtypeL).prod
          ((lift (J:=J) d₀).adjoint.comp K.subtypeL)
      (∀ x,(A x).1=(x.1,Q.adjoint x.2)) ∧
      (∀ x,Z (A x).2=((lift (J:=J) e).adjoint x.2,(lift (J:=J) d₀).adjoint x.2)) := by
  intro Q
  have hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ (vec J) := by
    ext1 u
    apply ext_inner_left ℝ
    intro v
    change inner ℝ v (Q.adjoint (Q u))=inner ℝ v u
    rw [Q.adjoint_inner_right]
    simp only [Q,lift_inner,hn,one_mul]
  refine ⟨hQ,?_⟩
  intro K A Z
  have hCross (r : vec I) (hr : inner ℝ r n=0) (u : vec J) :
      (lift (J:=J) r).adjoint (Q u)=0 := by
    apply ext_inner_left ℝ
    intro v
    rw [inner_zero_right,(lift (J:=J) r).adjoint_inner_right]
    simp only [Q,lift_inner,hr,zero_mul]
  have hRead (r : vec I) (hr : inner ℝ r n=0) (x : vec (I×J)) :
      (lift (J:=J) r).adjoint (remComp Q hQ x : vec (I×J))=(lift (J:=J) r).adjoint x := by
    rw [remComp_apply_coe]
    change (lift (J:=J) r).adjoint (x-Q (Q.adjoint x))=_
    rw [map_sub,hCross r hr,sub_zero]
  refine ⟨fun _=>rfl,?_⟩
  intro x
  exact Prod.ext (hRead e he x.2) (hRead d₀ hd x.2)

end
end ColdStartV13.VisitTerminalBetaOriginalRowFrame
#print axioms ColdStartV13.VisitTerminalBetaOriginalRowFrame.actual
