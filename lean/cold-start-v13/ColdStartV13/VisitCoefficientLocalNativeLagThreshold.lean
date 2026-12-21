import ColdStartV13.VisitCoefficientLocalLagEnergy
namespace ColdStartV13.VisitCoefficientLocalNativeLagThreshold
open Set Finset MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitShift ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitCoefficientLocalPiolaChart ColdStartV13.VisitCoefficientLocalNativeLag
open ColdStartV13.VisitCoefficientLocalLagEnergy ColdStartV13.VisitCoefficientLocalZeroFibre
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshPiola ColdStartV13.VisitFreshPullback
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.GainSkewScalar
open ColdStartV13.VisitFreshOrderedLaw ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.VisitFreshOutputEnergy ColdStartV13.VisitCoefficientLocalBarePoint
open ColdStartV13.ClockScheduledTableAddresses
open scoped ENNReal ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Z" => X×X

def τ (C : Data d) (r T : ℝ) : ℝ :=
  let k := (Module.finrank ℝ X:ℝ)
  let b := 14680064*C.q⁻¹^9*C.a
  let c₂ := 18*b*r⁻¹
  let c₃ := 162*b*(r⁻¹)^2
  VisitFreshScoreTolerance.threshold T (2*VisitFreshMomentPrices.price d 2) (2*VisitFreshMomentPrices.price d 14)
    38 (4*k*c₂) (16*c₂) (36+2*k*(2*c₃+4*c₂^2)) (3*k) (sqrt (exp 2))

def Genuine (C : Data d) (r : ℝ) (A : ℝ→ℝ→X→X→X) (φ : X→X≃X) (Ψ : X→ℝ→Z→Z) : Prop :=
  let g := endpoint (C.q^2)
  let W := scaledPotential C.U C.a
  let μ := gibbs W
  let Γ := (stdGaussian X).prod (stdGaussian X)
  (∀ b x w,A 0 b x w=w) ∧
  (∀ k∈Ioo (-((g+1)/2)) ((g+1)/2),∀ b,|b|≤(1-g)/16→∀ x w,
    HasDerivAt (fun v=>A v b x w) (-r • meanForce μ W (r*sqrt (1-k^2-b^2)) (x+(r*k) • A k b x w)) k) ∧
  (∀ x w,φ x w=A g 0 x w) ∧
   ∀ x,(∀ z,Ψ x 0 z=z) ∧ ∀ t∈Icc (0:ℝ) 1,MeasurePreserving (Ψ x t) Γ Γ ∧
    ∀ z,let y:=Ψ x t z
        let M:= -((fderiv ℝ (φ x).symm ((φ x) y.1)).comp (fderiv ℝ (fun b=>A g 0 b y.1) x))
        HasDerivAt (fun v=>Ψ x v z) ((1/2:ℝ) • (M y.2,meanForce μ W r x-axisForce μ W r x g ((φ x) y.1))) t

set_option maxHeartbeats 700000 in
theorem small (C : Data d) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H) (term : Bool) :
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    let r := radius C.q i.val (List.ofFn a.2)
    let t := u i a
    let g := VisitLocalLagTableEnergy.gain term C.q
    let Γ := (stdGaussian X).prod (stdGaussian X)
    ∃ A φ Ψ,Genuine C r A φ Ψ ∧
      ∀ T : ℝ,0≤T →
      (∀ x,(∫ z,‖(pairRead A r x g 0) (Ψ x t z)-clk term C.frame hr.1 hr.2 t (x,z)‖^2 ∂Γ)≤(τ C r T)⁻¹^322/4) →
      ∀ x,(∫⁻ w,∫⁻ v,ENNReal.ofReal (∑ k,(gaussianE C u i a term .lag x w v k)^2) ∂stdGaussian X ∂stdGaussian X)
         ≤ENNReal.ofReal ((r⁻¹)^2*(τ C r T)⁻¹) := by
  intro hr r t g Γ
  have hA : 90≤C.A := by have := C.hA;omega
  obtain ⟨A,hA₀,hD,φ,Ψ,hφ,hΨ,θ,hθ,hprice⟩:=VisitFreshLocalEndpoint.actual hA C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc C.hlip C.x₀ C.hmode (times term t)
  have h1 : time (C.s*C.A) (C.q^2) (times term t).2.1=g := by
    cases term <;> simp [times,u01,g,VisitLocalLagTableEnergy.gain,time_zero,time_one]
  have h2 : tilt (C.q^2) (Precision.bits C.A C.k C.s:ℝ) (times term t).2.2=0 := by simp [times,tilt]
  change time (C.s*C.A) ((Precision.q C.A C.k)^2) (times term t).2.1=g at h1
  change tilt ((Precision.q C.A C.k)^2) (Precision.bits C.A C.k C.s:ℝ) (times term t).2.2=0 at h2
  have hθ' : Matches C hr.1 hr.2 term t θ:=hθ
  have hc (x : X) (z : Z) : clk term C.frame hr.1 hr.2 t (x,z)=θ x z :=
    (add_chart term C.frame hr.1 hr.2 t (x,z)).trans (hθ x z).symm
  refine ⟨A,φ,Ψ,⟨hA₀,hD,hφ,hΨ⟩,?_⟩
  intro T hT hfit x
  have hfit' (x : X) : (∫ z,‖(pairRead A r x g 0 ∘ Ψ x t) z-θ x z‖^2 ∂Γ) ≤ (τ C r T)⁻¹^322/4 := by
    simpa only [Function.comp_apply,←hc] using hfit x
  have pp:=hprice T hT
  dsimp only at pp
  rw [h1,h2] at pp
  have hp : (∫ z,‖G C r term θ x z‖^2 ∂Γ)≤(τ C r T)⁻¹ := pp hfit' x
  exact (fibre C u i a term θ x hθ').trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp (sq_nonneg _)))
end
end ColdStartV13.VisitCoefficientLocalNativeLagThreshold
#print axioms ColdStartV13.VisitCoefficientLocalNativeLagThreshold.small


