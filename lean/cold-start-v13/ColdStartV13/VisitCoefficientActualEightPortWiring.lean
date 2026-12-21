
import ColdStartV13.VisitCoefficientScheduledValuePrice
import ColdStartV13.VisitCoefficientAllNativeRates
namespace ColdStartV13.VisitCoefficientActualEightPortWiring
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.Quadrature ColdStartV13.QuadratureTensor ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitShift ColdStartV13.QuadratureError ColdStartV13.GainAngleFlow
open ColdStartV13.VisitCoefficientLocalNativeLagThreshold ColdStartV13.VisitCoefficientPhysicalDyadic
open ColdStartV13.VisitCoefficientDerivativeFixture ColdStartV13.VisitCoefficientScheduledRawDerivative
open ColdStartV13.VisitCoefficientNativePortPipeline ColdStartV13.VisitCoefficientLocalBarePoint
open ColdStartV13.VisitCoefficientLocalZeroFibre ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.VisitGaussianInitialMismatch
open scoped ContDiff ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

def CubeBound (C:Data d) (r:ℝ) (A:ℝ→ℝ→E→E→E) (Ψ:ℝ→Z→Z) (x:E) (ε:ℝ):Prop:=
  let Γ:=(stdGaussian E).prod (stdGaussian E)
  let F:=Frows C r A Ψ x
  let M:=fun t v c=>VisitCoefficientRawRatePieces.Qval C.p F t v c-F t v c
  let S:=fun t v=>VisitCoefficientRawRatePieces.Qtilt C.p F t v-DZ C r A Ψ x t v
  let U:=fun t v=>VisitCoefficientRawRatePieces.Qclock C.p F t v-DU C r A Ψ x t v
  (∀t∈unit,∀v∈unit,∀c∈unit,MemLp (M t v c) 2 Γ ∧ rms Γ (M t v c)≤ε) ∧
  (∀t∈unit,∀v∈unit,MemLp (S t v) 2 Γ ∧ rms Γ (S t v)≤ε) ∧
  (∀t∈unit,∀v∈unit,MemLp (U t v) 2 Γ ∧ rms Γ (U t v)≤ε)

def SmoothGenuine (C:Data d) (r:ℝ) (A:ℝ→ℝ→E→E→E) (φ:E→E≃E) (Ψ:E→ℝ→Z→Z):Prop:=
  Genuine C r A φ Ψ ∧
  ContDiffOn ℝ 1 (fun p:AngleState E=>A p.1 p.2.1 p.2.2.1 p.2.2.2) (Ioo (-(tube C)) (tube C) ×ˢ univ) ∧
  (∀t∈Icc (0:ℝ) (s C),∀θ x w,A t (-θ) x w=A t θ x w) ∧
  (∀t∈Ioo (-(tube C)) (tube C),∀θ,|θ|≤tiltRadius C→0<1-t^2-θ^2) ∧
  ∀x,ContDiff ℝ 1 (φ x) ∧ ContDiff ℝ 1 ((φ x).symm)

theorem physical (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1):
    ∃ A φ Ψ,SmoothGenuine C r A φ Ψ :=
  VisitCoefficientGlobalGaussianOrbit.actual C hr hr1

theorem all (target:ℕ):
    ∃B:ℕ,∀{d:ℕ} (C:Data d) (u:C.ClockChoice) (i:Root C.p) (a:Prefix C.p C.H) (term:Bool),
    let r:=radius C.q i.val (List.ofFn a.2)
    let ε:=((base C)⁻¹)^B
    ∀A φ Ψ,SmoothGenuine C r A φ Ψ →
      (∀x,CubeBound C r A (Ψ x) x ε)→
      ∀x,(∫⁻ w,∫⁻ g,ENNReal.ofReal (∑j,(gaussianE C u i a term .lag x w g j)^2) ∂stdGaussian (V (Fin d)) ∂stdGaussian (V (Fin d)))≤
        ENNReal.ofReal ((base C)⁻¹^target) ∧
      VisitCoefficientLocalVelocityPrice.fibre C u i a term x≤ENNReal.ofReal ((base C)⁻¹^target):=by
  obtain ⟨B,hB⟩:=VisitCoefficientAllNativeRates.from_primitives target
  refine ⟨B,?_⟩
  intro d C u i a term r ε A φ Ψ HG HB
  let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
  let t:ℝ:=u i a
  have hε:0≤ε:=pow_nonneg (inv_nonneg.mpr (show 0≤base C by unfold base;positivity)) _
  obtain ⟨hG,hA,hEven,hP,hφ⟩:=HG
  have HGm(x:V (Fin d)):=VisitCoefficientScheduledValuePrice.price C hr.1 A φ Ψ hG hA hP hEven hφ x hε hε (HB x).1 (HB x).2.1
  have HM(x:V (Fin d))(b:Bool):=VisitCoefficientScheduledRawDerivative.price C hr.1 hr.2 A φ Ψ hG hA hP hEven hφ x hε hε (u i a).property
    (fun v hv=>(HB x).1 t (u i a).property v hv (1/2) (by norm_num [unit]))
    ((HB x).2.1 t (u i a).property) ((HB x).2.2 t (u i a).property) b term
  apply hB C u i a term A φ Ψ hG
  · exact fun x s hs v hv c hc=>(HGm x s hs v hv c hc).1
  · exact fun x s hs c hc=>(HGm x s hs 0 (by norm_num [unit]) c hc).2
  · exact HM
end
end ColdStartV13.VisitCoefficientActualEightPortWiring
#print axioms ColdStartV13.VisitCoefficientActualEightPortWiring.all

