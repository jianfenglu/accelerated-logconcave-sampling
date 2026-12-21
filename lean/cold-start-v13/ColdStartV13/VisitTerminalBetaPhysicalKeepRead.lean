import ColdStartV13.VisitTerminalBetaPaddedFreshRows
import ColdStartV13.VisitTerminalBetaFlatAffineReadEq

namespace ColdStartV13.VisitTerminalBetaPhysicalKeepRead
open Real WithLp InnerProductSpace ContinuousLinearMap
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

def after {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) :
    ((E×E)×E)→L[ℝ](E×E) :=
  (((fst ℝ E E+c • snd ℝ E E).comp (fst ℝ (E×E) E)).prod
    (snd ℝ (E×E) E))

/-- Hkeep and Hshear both use the original O₀, the zero-offset member of
the native noisy row path. The shear changes only the retained physical
position, on the same bank and same original fresh observation noise. -/
theorem actual {m d : ℕ} (n e l : C m) (χ : ℝ) {p : ℝ} (hp : 0<p)
    (he : inner ℝ e e=1) (z : Z m d) (G : Space d) (c : ℝ) :
    let b := gain p
    let x := ((z.1.1,pack m d (toLp 2 (z.1.2,z.2))),G)
    let O := VisitTerminalMarkedBayes.center b 0 (pair e l z)+
      sqrt (VisitTerminalRowLikelihood.var b χ p 0) • G
    read n (betaPath e 0 b) x=(side n z,O) ∧
      after c (read n (betaPath e 0 b) x)=(z.1.1+c • slot n z,O) := by
  intro b x O
  have hb : 0<b := sqrt_pos.mpr (div_pos hp (by linarith))
  have hK : b*(1/p)=b⁻¹-b := by
    simpa only [one_div] using gain_mul_inv hp
  have hB : 1-b^2=b^2*(1/p) := calc
    1-b^2=b*(b⁻¹-b) := by rw [mul_sub,mul_inv_cancel₀ hb.ne',pow_two]
    _=b^2*(1/p) := by rw [←hK]; ring
  have hV : VisitTerminalBetaGaussianJet.var 0 b =
      VisitTerminalRowLikelihood.var b χ p 0 := by
    unfold VisitTerminalBetaGaussianJet.var VisitTerminalRowLikelihood.var
    rw [hB]
    ring
  have hRow (r : C m) : (lift (J:=Fin d) r).adjoint x.1.2=slot r z :=
    VisitTerminalBetaPaddedFreshRows.actual r z
  have hT : read n (betaPath e 0 b) x=(side n z,O) := by
    rw [VisitTerminalBetaFlatAffineReadEq.actual n e 0 b 0 he (by simp) (by simp) x]
    rw [hRow n,hRow e,hRow 0,hV]
    change ((z.1.1,slot n z),b • slot e z+(b⁻¹-b) • slot (0:C m) z+
      sqrt (VisitTerminalRowLikelihood.var b χ p 0) • G)=(side n z,O)
    have hZ : slot (0:C m) z=0 := by
      rw [←ColdStartV13.VisitTerminalFrozenSide.erase z (0:Space d) (0:C m),map_zero]
    rw [hZ,smul_zero,add_zero]
    change ((z.1.1,slot n z),b • slot e z+
      sqrt (VisitTerminalRowLikelihood.var b χ p 0) • G)=
      ((z.1.1,slot n z),b • (slot e z+(0:ℝ) • slot (e-l) z)+
        sqrt (VisitTerminalRowLikelihood.var b χ p 0) • G)
    rw [zero_smul,add_zero]
  exact ⟨hT,congrArg (after c) hT⟩

end
end ColdStartV13.VisitTerminalBetaPhysicalKeepRead
#print axioms ColdStartV13.VisitTerminalBetaPhysicalKeepRead.actual
