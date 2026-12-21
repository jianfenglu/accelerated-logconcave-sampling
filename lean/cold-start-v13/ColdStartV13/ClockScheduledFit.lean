import ColdStartV13.ClockScheduledWithinSlice
import ColdStartV13.ClockScheduledNumeric
import ColdStartV13.ClockScheduledTail
import ColdStartV13.QuadratureWithin

/-!
# Actual manuscript pure-u clock fit

For fixed admitted center and (v,z), the physical ordered path and
its invariant Gaussian clock give a genuine L² profile. Both value
and pure-u slope readouts on the N₀ cosine grid have negligible error.
No assertion is made about the other slices or the tensor fit.
-/
namespace ColdStartV13.ClockScheduledFit
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.ClockScheduledForceEnergy ColdStartV13.ClockActualGeneratorData
open ColdStartV13.ClockOrbitCertificate ColdStartV13.ClockWithinProfiles
open ColdStartV13.ClockOrbitEnvelope ColdStartV13.ClockJoinedFlow
open ColdStartV13.ClockMatrixInverse ColdStartV13.ClockGaussianSupport ColdStartV13.ClockAxisInverseMatrix
open ColdStartV13.ClockMatrixEndpoint ColdStartV13.ClockPureSobolev ColdStartV13.QuadratureTensor
open ColdStartV13.ClockJoinedGaussian ColdStartV13.ClockForceAffineEmbedding
open ColdStartV13.ClockDivergenceSobolev ColdStartV13.GainSkewScalar ColdStartV13.GainClockSecond
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.V13GainPhysicalRows
open ColdStartV13.V13GainPhysicalSolution ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowKernelExact
open ColdStartV13.ImplicitRowGainKernel ColdStartV13.VisitShift ColdStartV13.VisitGrid
open scoped ContDiff NNReal
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι
local notation "X" => V (ι⊕ι)
local notation "E" => GainInput (J:=Bool) (ι:=ι)


open ColdStartV13.ClockScheduledWithinSlice ColdStartV13.ClockScheduledNumeric
open ColdStartV13.ClockScheduledTail ColdStartV13.QuadratureWithin

set_option maxHeartbeats 1100000 in
theorem actual_scheduled_pure_u_error {U : W→ℝ} {κ : ℝ} {A K ns N j : ℕ}
    (hk : 1≤κ) (hK : 16≤K) (hdyadic : K=2^ns) (hAK : A^2≤K)
    (hA : 2*(j+150)≤A) (hd : (Fintype.card ι:ℝ)≤Precision.W K)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hdU : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x)
    {r δ : ℝ} (row : VisitScales.InScope (Precision.q A K) N r δ)
    (v z : ℝ) (hv : v∈unit) (hz : z∈unit) (x : W) :
    let m := Precision.bits A K ns
    let k₀ := m-4
    let M₀ := Precision.M₀ A K
    let N₀ := M₀^2
    let B := Real.sqrt (Fintype.card ι:ℝ)*(m:ℝ)^(45*m)
    let a := Precision.a A K
    let R := VisitScales.R (Precision.q A K) (r*δ)
    let s := Real.sqrt (1-R^2)
    let t := time (ns*A) R v
    let θ := tilt R (m:ℝ) z
    let g := orderedGain t θ
    let F := scaledPotential U a
    let μ := gibbs F
    let d : E→L[ℝ] C(UnitInterval,W) := gainAffinePath r g
    let w := fun j=>-(r^2) • g j
    let c : E := includeBlock none (r⁻¹ • x)
    let Γ := (stdGaussian W).prod (stdGaussian W)
    ∃ Y : E→C(UnitInterval,W), ContDiff ℝ ω Y ∧
      (∀ y i, extend (Y y-d y) i=∫ u,gainKernel w (slope t θ) i u •
        posteriorForce F (extend (width r t θ) u) (extend (Y y) u) ∂pathMeasure) ∧
    ∃ A₀ : W×W→ℝ→W, ∃ φ : W≃W, (∀ w,φ w=A₀ (x,w) s) ∧
      (∀ p,A₀ p 0=p.2 ∧ ∀ j∈Icc 0 s,HasDerivWithinAt (A₀ p)
        (-r • axisForce μ F r p.1 j (A₀ p j)) (Icc 0 s) j) ∧
      let M := fun w=> -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun y=>A₀ (y,w) s) x))
      let V := skewVelocity δ M (fun w=>meanForce μ F r x-axisForce μ F r x s (A₀ (x,w) s))
      ∃ Ψ : ℝ→(W×W)→(W×W),
        (∀ p,Ψ 0 p=p) ∧
        (∀ u∈Icc 0 1,∀ p,HasDerivAt (fun v=>Ψ v p) (V (Ψ u p)) u) ∧
        (∀ u∈Icc 0 1,Measure.map (Ψ u) Γ=Γ) ∧
        let P := fun y : X=>posteriorForce F (extend (width r t θ) 1)
          (extend (Y (c+toGainGaussian y)) 1)
        let Φ := joined ∘ Ψ
        ∃ prof : ℝ→Lp W 2 (gaussian (ι⊕ι)),
          (∀ u∈unit,∀ᵐ z ∂gaussian (ι⊕ι),prof u z=P (Φ u z)) ∧
          ∃ cert : WithinSliceCertificate k₀ prof B,
            ∀ u∈unit,
              ‖prof u-interpolate N₀ prof u‖≤(Precision.ε₀ A K)^j ∧
              ‖cert.profiles 1 u-interpolateSlope N₀ prof u‖≤(Precision.ε₀ A K)^j := by
  intro m k₀ M₀ N₀ B a R s t θ g F μ d w c Γ
  have hs : 0<ns := by cases ns <;> simp_all
  have hM : 2≤M₀ := by
    change 2≤K^A
    have hm' : K^1≤K^A := Nat.pow_le_pow_right (by omega) (by omega)
    exact (show 2≤K by omega).trans (by simpa only [pow_one] using hm')
  have hn : 2≤Precision.n A K := by
    change 2≤M₀^4
    have hh : M₀^1≤M₀^4 := Nat.pow_le_pow_right (by omega) (by decide)
    exact hM.trans (by simpa only [pow_one] using hh)
  have hm : 4≤m := by
    have hmLow : K^2≤m := by
      change K^2≤K^2*(ns*A)
      exact (Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ (Nat.mul_pos hs (by omega)))
    exact (show 4≤16^2 by decide).trans ((Nat.pow_le_pow_left hK 2).trans hmLow)
  have hmEq : k₀+4=m := by dsimp [k₀]; omega
  have hmR : (2:ℝ)≤m := by exact_mod_cast (show 2≤m by omega)
  obtain ⟨hLam,hD,_,hCap⟩ := actual_scheduled_clock_numeric
    (show 1≤K by omega) hn (show 22≤A by omega) row (m:=k₀+4)
    (by omega) t θ (Fintype.card ι)
  obtain ⟨Y,hY,hYE,A₀,φ,hφ,hAxis,Ψ,hΨ0,hΨ,hΨm,prof,hprof,⟨cPure⟩⟩ :=
    actual_scheduled_within_slice hk (show 1≤K by omega) hn (show 5≤A by omega)
      hsc hdU hLip x₀ hmode row (ns*A) (m:ℝ) v z hmR hv hz k₀ x (clockLambda (k₀+4)) hLam hD
  let cert : WithinSliceCertificate k₀ prof B :=
    ⟨cPure.profiles,cPure.value_eq,cPure.continuous,cPure.derive,
      fun u hu=>by simpa only [hmEq] using (cPure.top_bound u hu).trans hCap⟩
  obtain ⟨hN₀,hMN,hFreq,hVal,hSlope⟩ := actual_u_tail_budget hK hdyadic hAK hA hd
  have hB : 0≤B := by dsimp [B]; positivity
  refine ⟨Y,hY,hYE,A₀,φ,hφ,hAxis,Ψ,hΨ0,hΨ,hΨm,prof,hprof,cert,fun u hu=>?_⟩
  obtain ⟨hv',hz'⟩ := interpolate_rates_within hN₀ hMN hFreq hB cert hu
  exact ⟨hv'.trans hVal,hz'.trans hSlope⟩

end
end ColdStartV13.ClockScheduledFit

#print axioms ColdStartV13.ClockScheduledFit.actual_scheduled_pure_u_error
