import ColdStartV13.VisitTerminalBetaPaddedFreshRows
import ColdStartV13.VisitTerminalBetaFlatAffineReadEq

namespace ColdStartV13.VisitTerminalBetaFlatFreshRead
open Real WithLp InnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitTerminalPaddedFrame (C)
open ColdStartV13.VisitTerminalComplementLift (lift)
open ColdStartV13.VisitTerminalBPPaddedMomentum (pack)
open ColdStartV13.VisitTerminalFrozenSide (Z slot side pair)
open ColdStartV13.VisitTerminalBetaFlatWeakFrame (read)
open ColdStartV13.VisitTerminalBetaRowNormal (betaPath)
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalBetaReadVelocity (gain_mul_inv row)
noncomputable section

/-- At the sampled precision the original finite-p row and actual
moving beta row are identical on the single tape: no resampling of
the two independent Gaussians and no swap of the retained side. -/
theorem actual {m d : ℕ} (n e l : C m) (χ : ℝ) {p : ℝ} (hp : 0<p)
    (he : inner ℝ e e=1) (hd : inner ℝ (e-l) (e-l)=χ)
    (hed : inner ℝ e (e-l)=0) (z : Z m d) (G : Space d) :
    let b := gain p
    let x := ((z.1.1,pack m d (toLp 2 (z.1.2,z.2))),G)
    read n (betaPath e (e-l) b) x =
      (side n z,VisitTerminalMarkedBayes.center b (1/p) (pair e l z)+
        sqrt (VisitTerminalRowLikelihood.var b χ p (1/p)) • G) := by
  intro b x
  have hb : 0<b := sqrt_pos.mpr (div_pos hp (by linarith))
  have hK : b*(1/p)=b⁻¹-b := by
    simpa only [one_div] using gain_mul_inv hp
  have hB : 1-b^2=b^2*(1/p) := calc
    1-b^2=b*(b⁻¹-b) := by rw [mul_sub,mul_inv_cancel₀ hb.ne',pow_two]
    _=b^2*(1/p) := by rw [←hK]; ring
  have hV : VisitTerminalBetaGaussianJet.var χ b =
      VisitTerminalRowLikelihood.var b χ p (1/p) := by
    change 1-b^2-χ*(b⁻¹-b)^2=b^2*(1/p-χ*(1/p)^2)
    rw [←hK,hB]
    ring
  have hRow (r : C m) : (lift (J:=Fin d) r).adjoint x.1.2=slot r z :=
    VisitTerminalBetaPaddedFreshRows.actual r z
  rw [VisitTerminalBetaFlatAffineReadEq.actual n e (e-l) b χ he hd hed x]
  rw [hRow n,hRow e,hRow (e-l),hV]
  have hC : VisitTerminalBetaGaussianJet.center (slot e z,slot (e-l) z) b =
      VisitTerminalMarkedBayes.center b (1/p) (pair e l z) := by
    change b • slot e z+(b⁻¹-b) • slot (e-l) z=b • (slot e z+(1/p) • slot (e-l) z)
    rw [smul_add,smul_smul,hK]
  exact congrArg
    (fun a : Space d=>((z.1.1,slot n z),a+
      sqrt (VisitTerminalRowLikelihood.var b χ p (1/p)) • G)) hC

end
end ColdStartV13.VisitTerminalBetaFlatFreshRead
#print axioms ColdStartV13.VisitTerminalBetaFlatFreshRead.actual
