import ColdStartV13.V0903ShearDefect
import ColdStartV13.VisitTerminalBetaPhysicalKeepRead
import ColdStartV13.VisitTerminalBetaFullNativeB0Law
import ColdStartV13.VisitTerminalDoubleLossEnergy
import ColdStartV13.HeatLawSemigroup

namespace ColdStartV13.V0903PhysicalD2
open MeasureTheory ProbabilityTheory InformationTheory Real WithLp
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitTerminalPaddedFrame (C)
open ColdStartV13.VisitTerminalFrozenSide (Z slot side)
open ColdStartV13.VisitTerminalBetaFlatWeakFrame (read)
open ColdStartV13.VisitTerminalBetaRowNormal (betaPath)
open ColdStartV13.VisitTerminalBetaFullNativeB0Law (pack)
open ColdStartV13.VisitTerminalBPPaddedMomentum (New)
open ColdStartV13.VisitTerminalBetaPhysicalKeepRead (after)
open ColdStartV13.V0903OUFibre (observe)
open ColdStartV13.V0903SampledOU (draw)
open ColdStartV13.V0903ShearDefect (momentum)
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.VisitTerminalRankLift (gain)
open scoped ENNReal
noncomputable section

def shear {d : ℕ} (c : ℝ) : (Space d×Space d)→L[ℝ]Space d :=
  (ContinuousLinearMap.fst ℝ _ _)+c • (ContinuousLinearMap.snd ℝ _ _)

/-- The entire zero-offset gain path is the physical OU, not just its value
at the chosen precision. The old native tape including the original G₀ is
used for both resolutions. -/
theorem same {m d : ℕ} (μ : Measure (State d (m+1))) [IsProbabilityMeasure μ]
    (n e : C m) (he : inner ℝ e e=1) (c b : ℝ) :
    let X := Space d
    let γ := stdGaussian X
    let B := μ.prod γ
    let P := (B.map (pack m d)).prod γ
    let R := read (Y:=X) (J:=Fin d) n (betaPath e 0 b)
    P.map R=draw B (side n) (slot e) b ∧
      P.map (after c ∘ R)=draw B (shear c ∘ side n) (slot e) b := by
  intro X γ B P R
  let M := Prod.map (pack m d) (id : X→X)
  have mm : Measurable M := (pack m d).continuous.measurable.prodMap measurable_id
  have eP : P=(B.prod γ).map M := by
    simpa only [Measure.map_id] using Measure.map_prod_map B γ (pack m d).continuous.measurable measurable_id
  have eq (z : Z m d×X) : R (M z)=(side n z.1,observe b (slot e z.1,z.2)) := by
    rw [show R=read n (betaPath e 0 b) from rfl,
      VisitTerminalBetaFlatAffineReadEq.actual n e 0 b 0 he (by simp) (by simp) (M z)]
    have row (u : C m) : (VisitTerminalComplementLift.lift (J:=Fin d) u).adjoint (M z).1.2=slot u z.1 :=
      VisitTerminalBetaPaddedFreshRows.actual u z.1
    rw [row n,row e,row 0]
    have h0 : slot (0:C m) z.1=0 := by
      rw [←VisitTerminalFrozenSide.erase z.1 (0:X) (0:C m),map_zero]
    simp only [VisitTerminalBetaGaussianJet.center,VisitTerminalBetaReadVelocity.row,h0,smul_zero,
      add_zero,VisitTerminalBetaGaussianJet.var,zero_mul,sub_zero,observe]
    rfl
  have mR : Measurable R := by dsimp only [R,VisitTerminalBetaFlatWeakFrame.read]; fun_prop
  constructor
  · rw [eP,Measure.map_map mR mm]
    exact congrArg (fun f=>Measure.map f (B.prod γ)) (funext eq)
  · rw [eP,Measure.map_map ((after c).continuous.measurable.comp mR) mm]
    apply congrArg (fun f=>Measure.map f (B.prod γ))
    funext z
    change after c (R (M z))=_
    rw [eq]
    rfl

/-- The literal shear sends π_{r²}⊗γ to the original manuscript target π₁. -/
theorem target {d : ℕ} (prior : Measure (Space d)) [IsProbabilityMeasure prior]
    {r c : ℝ} (hc : 0≤c) (hs : r^2+c^2=1) :
    ((heatLaw prior (r^2)).prod (stdGaussian (Space d))).map (shear c)=heatLaw prior 1 := by
  have h := HeatLawSemigroup.heatLaw_add prior (sq_nonneg r) (sq_nonneg c)
  rwa [hs,heatLaw,Real.sqrt_sq hc] at h

/-- Precision identity for the genuine keep→shear entropy loss, with the
unchanged original Y,N/O₀ tapes on the left, and the original two projected
marks on the right. No derivative, score regularity, or moment hypotheses. -/
theorem actual {m d : ℕ} [Nonempty (Fin d)] (μ : Measure (State d (m+1)))
    [IsProbabilityMeasure μ] (prior : Measure (Space d)) [IsProbabilityMeasure prior]
    (n e : C m) (he : inner ℝ e e=1) {r c : ℝ} (hc : 0≤c) (hs : r^2+c^2=1)
    (hK : klDiv ((μ.prod (stdGaussian (Space d))).map (fun z=>(side n z,slot e z)))
      (((heatLaw prior (r^2)).prod (stdGaussian (Space d))).prod (stdGaussian (Space d)))≠⊤)
    {p : ℝ} (hp : 0<p) :
    let X := Space d
    let γ := stdGaussian X
    let B := μ.prod γ
    let P := (B.map (pack m d)).prod γ
    let R := fun b=>read (Y:=X) (J:=Fin d) n (betaPath e 0 b)
    let Q := (heatLaw prior (r^2)).prod γ
    let K := fun b=>(klDiv (P.map (R b)) (Q.prod γ)).toReal
    let J := fun b=>(klDiv (P.map (after c ∘ R b)) ((heatLaw prior 1).prod γ)).toReal
    let w₀ := momentum B (side n) (slot e) (gain p)
    let wₓ := momentum B (shear c ∘ side n) (slot e) (gain p)
    DifferentiableAt ℝ ((K-J) ∘ gain) p ∧ 2*(1+p)^2*deriv ((K-J) ∘ gain) p=(gain p)⁻¹^2*(∫z,‖w₀ z-wₓ z‖^2 ∂B.prod γ) := by
  intro X γ B P R Q K J w₀ wₓ
  let : IsProbabilityMeasure (heatLaw prior (r^2)) := HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  have b : 0<gain p := sqrt_pos.mpr (div_pos hp (by linarith))
  have b1 : gain p<1 := by
    apply (sq_lt_one_iff₀ b.le).1
    rw [VisitTerminalJointFactor.gain_sq hp]
    exact (div_lt_one (by linarith)).2 (by linarith)
  have A := (V0903ShearDefect.actual B Q (side n) (slot e) (shear c) (side n).continuous.measurable
    (slot e).continuous.measurable (shear c).continuous.measurable hK ⟨b,b1⟩).2.2
  have h := A.congr_of_eventuallyEq (f₁:=K-J) (Filter.Eventually.of_forall (fun t=>by
    change (klDiv (P.map (R t)) (Q.prod γ)).toReal-(klDiv (P.map (after c ∘ R t)) _).toReal=_
    rw [(same μ n e he c t).1,(same μ n e he c t).2,←target prior hc hs]))
  refine ⟨(h.comp p (VisitTerminalDoubleLossEnergy.gain_derivative hp)).differentiableAt,?_⟩
  rw [VisitTerminalDoubleLossEnergy.precision_scale hp h]
  dsimp only [w₀,wₓ]
  ring

end
end ColdStartV13.V0903PhysicalD2
#print axioms ColdStartV13.V0903PhysicalD2.actual
