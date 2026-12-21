import ColdStartV13.VisitCoefficientAllPortFeedback
import ColdStartV13.VisitCoefficientGaussianResidualPrice
import ColdStartV13.VisitCoefficientLocalVelocityWitness
import ColdStartV13.VisitCoefficientLocalNativeLagThreshold
namespace ColdStartV13.VisitCoefficientNativePortEnd
open Set Finset MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitCoefficientLocalZeroVelocity
open ColdStartV13.VisitCoefficientLocalZeroFibre ColdStartV13.VisitCoefficientLocalBarePoint
open ColdStartV13.VisitShift ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GainSkewScalar ColdStartV13.VisitFreshFittedClock ColdStartV13.VisitCoefficientFreshOrbitUnique
open ColdStartV13.VisitFreshPhysicalVelocity ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitGaussianInitialMismatch ColdStartV13.VisitCoefficientGaussianResidualPrice
open ColdStartV13.VisitCoefficientAllClockRows
open scoped ContDiff ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

def observe (φ:E≃E) (Ψ:ℝ→Z→Z) (v:Z→Z) (t:ℝ) (dot b term:Bool) (z:Z):E:=
 let χ:=VisitFreshSignedEndpoint.read φ b term
 if dot then fderiv ℝ χ (Ψ t z) (v (Ψ t z)) else χ (Ψ t z)

theorem velocity_bill (C:Data d) (u:C.ClockChoice) (i:Root C.p) (a:Prefix C.p C.H) (term:Bool) (x:E):
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    let r:=radius C.q i.val (List.ofFn a.2)
    let t:ℝ:=u i a
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    let v:=velocity C x hr.1 hr.2
    ∀(S:Z→ℝ→E) (φ:E≃E) (Ψ:ℝ→Z→Z),(∀w,φ w=S (x,w) (endpoint (C.q^2)))→ODE C r (endpoint (C.q^2)) S→
      (∀z,Ψ 0 z=z)→(∀s∈Icc (0:ℝ) 1,∀z,HasDerivAt (fun h=>Ψ h z) (refV C r x S φ (Ψ s z)) s)→
      ∀e M:ℝ,0≤M→VisitFreshSignedPolynomial.poly d C.p C.q C.L*sqrt (2*VisitFreshMomentPrices.price d 4)≤M→
      (∀dot b,let D:=fun z=>native C.frame hr.1 hr.2 x t dot b term z-observe φ Ψ v t dot b term z
        MemLp D 2 Γ ∧ rms Γ D≤e)→
      VisitCoefficientLocalVelocityPrice.fibre C u i a term x≤ENNReal.ofReal (2*(e^2+2*e*M)) := by
  intro hr r t Γ v S φ Ψ hφ hS h0 hΨ e M hM hMJ H
  let J:=VisitFreshSignedPolynomial.poly d C.p C.q C.L*sqrt (2*VisitFreshMomentPrices.price d 4)
  let D:=fun dot b (z:Z)=>native C.frame hr.1 hr.2 x t dot b term z-observe φ Ψ v t dot b term z
  have hh (dot b:Bool): (∫z,‖D dot b z‖^2 ∂Γ)≤e^2 :=
    (rms_sq Γ _ (H dot b).1).le.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg (H dot b).2 _)
  have ss (b:Bool) : sqrt (∫z,‖D false b z‖^2 ∂Γ)≤e:=by
    rw [←VisitCoefficientSpareEndpointError.rms_of_square Γ _ (H false b).1];exact (H false b).2
  have per (b:Bool):(∫z,‖D true b z‖^2 ∂Γ)+2*sqrt (∫z,‖D false b z‖^2 ∂Γ)*J≤e^2+2*e*M:=
    add_le_add (hh true b) ((mul_le_mul_of_nonneg_left hMJ (mul_nonneg (by norm_num) (sqrt_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ss b) (by norm_num)) hM))
  apply (VisitCoefficientLocalVelocityWitness.on_orbit C u i a term x S φ Ψ hφ hS h0 hΨ).trans
  apply ENNReal.ofReal_le_ofReal
  exact (add_le_add (per false) (per true)).trans_eq (by ring)

theorem pair_cost {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω) (A B:Ω→Z) (e:ℝ)
    (h₁:MemLp (fun z=>(A z).1-(B z).1) 2 μ)
    (h₂:MemLp (fun z=>(A z).2-(B z).2) 2 μ)
    (p₁:rms μ (fun z=>(A z).1-(B z).1)≤e)
    (p₂:rms μ (fun z=>(A z).2-(B z).2)≤e):
    (∫z,‖B z-A z‖^2 ∂μ)≤2*e^2:=by
  let F:=fun z:Ω=>(A z).1-(B z).1
  let G:=fun z:Ω=>(A z).2-(B z).2
  have hF:Integrable (fun z=>‖F z‖^2) μ:=(memLp_two_iff_integrable_sq_norm h₁.aestronglyMeasurable).mp h₁
  have hG:Integrable (fun z=>‖G z‖^2) μ:=(memLp_two_iff_integrable_sq_norm h₂.aestronglyMeasurable).mp h₂
  have hb z:‖A z-B z‖^2≤‖F z‖^2+‖G z‖^2:=by
    change (max ‖F z‖ ‖G z‖)^2≤‖F z‖^2+‖G z‖^2
    rcases le_total ‖F z‖ ‖G z‖ with h|h
    · rw [max_eq_right h];linarith only [sq_nonneg ‖F z‖]
    · rw [max_eq_left h];linarith only [sq_nonneg ‖G z‖]
  have hm:AEStronglyMeasurable (fun z=>‖A z-B z‖^2) μ:=by
    change AEStronglyMeasurable (fun z=>(max ‖F z‖ ‖G z‖)^2) μ
    exact ((h₁.aestronglyMeasurable.norm.aemeasurable.max h₂.aestronglyMeasurable.norm.aemeasurable).pow_const 2).aestronglyMeasurable
  have hi:Integrable (fun z=>‖A z-B z‖^2) μ:=(hF.add hG).mono' hm (ae_of_all _ fun z=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact hb z)
  rw [show (fun z=>‖B z-A z‖^2)=(fun z=>‖A z-B z‖^2) by funext z;rw [norm_sub_rev (B z) (A z)]]
  refine (integral_mono hi (hF.add hG) hb).trans ?_
  change (∫z,‖F z‖^2+‖G z‖^2 ∂μ)≤_
  rw [integral_add hF hG,rms_sq μ F h₁,rms_sq μ G h₂]
  linarith only [pow_le_pow_left₀ (show 0≤rms μ F from ENNReal.toReal_nonneg) p₁ 2,
    pow_le_pow_left₀ (show 0≤rms μ G from ENNReal.toReal_nonneg) p₂ 2]
open ColdStartV13.GainAngleRead ColdStartV13.VisitCoefficientLocalNativeLagThreshold
open ColdStartV13.VisitCoefficientLocalPiolaChart ColdStartV13.VisitFreshOrderedLaw

theorem read_pair (C:Data d) (r:ℝ) (A:ℝ→ℝ→E→E→E) (φ:E→E≃E)
    (h₀:∀θ x w,A 0 θ x w=w) (hφ:∀x w,φ x w=A (endpoint (C.q^2)) 0 x w)
    (x:E) (term b:Bool) (z:Z):
    coord b (pairRead A r x (VisitLocalLagTableEnergy.gain term C.q) 0 z)=VisitFreshSignedEndpoint.read (φ x) b term z := by
  cases b <;> cases term <;> simp [coord,pairRead,VisitLocalLagTableEnergy.gain,VisitFreshSignedEndpoint.read,orderedRead,shiftedCenter,h₀,hφ]

theorem lag_bill (C:Data d) (u:C.ClockChoice) (i:Root C.p) (a:Prefix C.p C.H) (term:Bool):
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    let r:=radius C.q i.val (List.ofFn a.2)
    let t:ℝ:=u i a
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    ∃A φ Ψ,Genuine C r A φ Ψ ∧ ∀ T e:ℝ,0≤T→2*e^2≤(τ C r T)⁻¹^322/4→
      (∀(x:E) (b:Bool),let D:=fun z=>native C.frame hr.1 hr.2 x t false b term z-VisitFreshSignedEndpoint.read (φ x) b term (Ψ x t z)
        MemLp D 2 Γ ∧ rms Γ D≤e)→
      ∀x,(∫⁻ w,∫⁻ v,ENNReal.ofReal (∑k,(gaussianE C u i a term .lag x w v k)^2) ∂stdGaussian E ∂stdGaussian E)
         ≤ENNReal.ofReal ((r⁻¹)^2*(τ C r T)⁻¹) := by
  intro hr r t Γ
  obtain ⟨A,φ,Ψ,HG,HW⟩:=VisitCoefficientLocalNativeLagThreshold.small C u i a term
  refine ⟨A,φ,Ψ,HG,?_⟩
  intro T e hT he H
  apply HW T hT
  intro x
  let P:=fun z:Z=>pairRead A r x (VisitLocalLagTableEnergy.gain term C.q) 0 (Ψ x t z)
  let Q:=fun z:Z=>clk term C.frame hr.1 hr.2 t (x,z)
  have hp(b:Bool): (fun z=>coord b (Q z)-coord b (P z))=(fun z=>native C.frame hr.1 hr.2 x t false b term z-VisitFreshSignedEndpoint.read (φ x) b term (Ψ x t z)):=by
    funext z
    change _-coord b (pairRead A r x (VisitLocalLagTableEnergy.gain term C.q) 0 (Ψ x t z))=_
    rw [read_pair C r A φ HG.1 HG.2.2.1]
    rfl
  have hh (b:Bool):MemLp (fun z=>coord b (Q z)-coord b (P z)) 2 Γ ∧ rms Γ (fun z=>coord b (Q z)-coord b (P z))≤e:=by
    rw [hp];exact H x b
  exact (pair_cost Γ Q P e (hh false).1 (hh true).1 (hh false).2 (hh true).2).trans he

end
end ColdStartV13.VisitCoefficientNativePortEnd
#print axioms ColdStartV13.VisitCoefficientNativePortEnd.velocity_bill
#print axioms ColdStartV13.VisitCoefficientNativePortEnd.pair_cost
#print axioms ColdStartV13.VisitCoefficientNativePortEnd.lag_bill

