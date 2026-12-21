import ColdStartV13.VisitGainTimeEverySideLikelihood
import ColdStartV13.VisitGainTimeNativeFiniteSideDensity

/-! The high side of the original observation has a Gaussian density
tail for each fixed actually retained array. The probability
normalizer is the same native side mass, not a new witness. -/
namespace ColdStartV13.VisitGainTimeSideTailFromHaar
open MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeBracketNormalization (fibreMap)
open ColdStartV13.VisitNativeSideLogScore (sidePotential conditionalLog)
open ColdStartV13.VisitActualNativeSideHaarConditional (sideTotal sideTotal_pos)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d

theorem actual (P : Measure X) (r : ℝ) (D : ArraySpace n d→L[ℝ]X)
    (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hT : TameRatio f 1) :
    let L := conditionalLog P r D j a f (sideTotal j a f)
    ∃ b>0,∃ c≥0,∀z : X×X,
      Real.exp (-sidePotential P r D a z.1)*(stdDensity z.2*Real.exp (L z))≤
        c*Real.exp (-b*‖z‖^2) := by
  intro L
  obtain ⟨hF,C,A,b,_,_,hC,hA,hb,_,_,hUp,hLo,_⟩ := hT
  have hPos (z : State d n) : 0<f z :=
    (mul_pos hA (Real.exp_pos _)).trans_le (hLo z)
  let M := sideTotal j a f
  let K := Real.exp (-(b/2)*‖a‖^2)
  have hM : 0<M := sideTotal_pos j a f hF.continuous hPos hC hb hUp
  have hK : 0<K := Real.exp_pos _
  refine ⟨b/4,by positivity,C/(K*M),by positivity,?_⟩
  intro z
  let J := sidePotential P r D a z.1
  let G := Real.exp (-J)*stdDensity z.2
  have hG : 0<G := mul_pos (Real.exp_pos _) (stdDensity_pos _)
  have he : Real.exp (-J)*(stdDensity z.2*Real.exp (L z))=f (fibreMap j a z)/M := by
    change Real.exp (-J)*(stdDensity z.2*Real.exp (Real.log ((f (fibreMap j a z)/M)/G)))=_
    rw [Real.exp_log (div_pos (div_pos (hPos _) hM) hG),←mul_assoc]
    change G*((f (fibreMap j a z)/M)/G)=_
    rw [mul_comm G,div_mul_cancel₀ _ hG.ne']
  have hP : ‖z‖^2≤‖z.1‖^2+‖z.2‖^2 := by
    rw [Prod.norm_def]
    rcases le_total ‖z.1‖ ‖z.2‖ with hl | hr
    · rw [max_eq_right hl]
      nlinarith [sq_nonneg ‖z.1‖]
    · rw [max_eq_left hr]
      nlinarith [sq_nonneg ‖z.2‖]
  rw [he]
  calc
    f (fibreMap j a z)/M = (K*f (fibreMap j a z))/(K*M) := by
      field_simp [hK.ne',hM.ne']
    _ ≤ (C*(Real.exp (-(b/4)*‖z.1‖^2)*Real.exp (-(b/4)*‖z.2‖^2)))/(K*M) :=
      div_le_div_of_nonneg_right (VisitGainTimeContinuousSideMass.scaled j f hC.le hb.le hUp a z)
        (mul_nonneg hK.le hM.le)
    _ ≤ C/(K*M)*Real.exp (-(b/4)*‖z‖^2) := by
      rw [←Real.exp_add]
      rw [show C * Real.exp (-(b / 4) * ‖z.1‖ ^ 2 + -(b / 4) * ‖z.2‖ ^ 2) / (K*M) =
        C/(K*M)*Real.exp (-(b / 4) * ‖z.1‖ ^ 2 + -(b / 4) * ‖z.2‖ ^ 2) by ring]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (div_nonneg hC.le (mul_nonneg hK.le hM.le))
      nlinarith only [mul_le_mul_of_nonneg_left hP (show 0≤b/4 by positivity)]

#print axioms actual
end
end ColdStartV13.VisitGainTimeSideTailFromHaar
