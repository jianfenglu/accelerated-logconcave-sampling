import ColdStartV13.VisitTerminalComplementLift
import ColdStartV13.VisitTerminalPaddedFrame

namespace ColdStartV13.VisitTerminalLiteralFirstProjectionFrame
open Real MeasureTheory ProbabilityTheory WithLp ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitTerminalPaddedFrame
open ColdStartV13.VisitTerminalComplementLift (vec lift twoLift twoLift_isometry)
open ColdStartV13.VisitTerminalDiscardedFrame (actual_axes)
open ColdStartV13.VisitTerminalRankLift
noncomputable section

/-- Literal retained pair of the padded terminal lift at finite p.
The noisy direction is exactly β⁻¹ L_p e, not e or a rotated
surrogate, and the original selected impulse n is unchanged. -/
theorem actual {m d : ℕ} (η : Fin m→ℝ) (i : Fin m)
    (hη : ∑ j,(η j)^2≤1/128) {p : ℝ} (hp : 10≤p) :
    let χ := (rho η)⁻¹^2
    let n := ncol η i
    let v := (gain p)⁻¹ • L (ldir η) p χ (act η)
    let Q := twoLift (J:=Fin d) n v
    Q.adjoint.comp Q=ContinuousLinearMap.id ℝ (WithLp 2 (vec (Fin d)×vec (Fin d))) ∧
      ∀ y, (Q.adjoint y).ofLp=((lift n).adjoint y,(lift v).adjoint y) := by
  intro χ n v Q
  obtain ⟨he,hl,hle,hln,hen,hN,hχ,hχ₁⟩ := dirs η i hη
  have hlt : χ<p := by
    change (rho η)⁻¹^2 < p
    linarith [hχ₁]
  obtain ⟨hN,hV,hVN⟩ := actual_axes (ldir η) (act η) n hχ hlt hl he hN hle hln hen
  have hNV : inner ℝ n v=0 := (real_inner_comm v n).trans (show inner ℝ v n=0 from hVN)
  refine ⟨twoLift_isometry n v hN hV hNV,?_⟩
  intro y
  have hEq : Q.adjoint y = WithLp.toLp 2 ((lift n).adjoint y,(lift v).adjoint y) := by
    apply ext_inner_left ℝ
    intro z
    rw [Q.adjoint_inner_right]
    change inner ℝ (lift n z.ofLp.1+lift v z.ofLp.2) y = _
    rw [inner_add_left,←(lift (J:=Fin d) n).adjoint_inner_right z.ofLp.1 y,
      ←(lift (J:=Fin d) v).adjoint_inner_right z.ofLp.2 y]
    rfl
  rw [hEq,WithLp.ofLp_toLp]

end
end ColdStartV13.VisitTerminalLiteralFirstProjectionFrame
#print axioms ColdStartV13.VisitTerminalLiteralFirstProjectionFrame.actual
