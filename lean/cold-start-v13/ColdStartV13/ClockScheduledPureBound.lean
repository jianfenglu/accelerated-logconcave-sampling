import ColdStartV13.ClockScheduledForceEnergy
import ColdStartV13.ClockActualObservable
import ColdStartV13.ImplicitRowBlockHessian

/-! Actual pure clock derivatives for every scheduled local gain,
including nonzero signed angle, with the same deterministic center
witness as the physical two-leg observation. -/
namespace ColdStartV13.ClockScheduledPureBound
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.ClockScheduledForceEnergy ColdStartV13.ClockActualObservable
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

set_option maxHeartbeats 950000 in
theorem actual_scheduled_pure_clock_bound {U : W→ℝ} {κ : ℝ} {A K N : ℕ}
    (hk : 1≤κ) (hK : 1≤K) (hn : 2≤Precision.n A K) (hA : 5≤A)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hdU : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x)
    {r δ : ℝ} (row : VisitScales.InScope (Precision.q A K) N r δ)
    (p : ℕ) (L v z : ℝ) (hL : 2≤L) (hv : v∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1)
    (m : ℕ) (hm : 0<m) (x : W) :
    let a := Precision.a A K
    let R := VisitScales.R (Precision.q A K) (r*δ)
    let ρ := R/2
    let s := Real.sqrt (1-R^2)
    let t := time p R v
    let θ := tilt R L z
    let h := r*radial t θ
    let g := orderedGain t θ
    let F := scaledPotential U a
    let μ := gibbs F
    let d : E→L[ℝ] C(UnitInterval,W) := gainAffinePath r g
    let w := fun j=>-(r^2) • g j
    let c : E := includeBlock none (r⁻¹ • x)
    let Γ := (stdGaussian W).prod (stdGaussian W)
    let G := Real.exp (a*r^2*s)
    let C := |δ/ρ^2| * (G*(16*a*r*s))
    let k := 2*m-1
    let D := 4*(16*(k:ℝ))*((k:ℝ)+1)*(1+G*(16*a*r^2*s))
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
        ∀ u∈Icc 0 1,∀ (test : W) (lam : ℝ),
          64*(m:ℝ)≤lam → D≤lam*(1/(2*(m:ℝ))) →
          let read := fun p : W×W=>posteriorForce F (extend (width r t θ) 1)
            (extend (Y (c+toGainGaussian ((split (ι:=ι)).symm p))) 1)
          let B := a*h*‖test‖
          (∫ p, (iteratedDerivWithin m (fun v=>innerSL ℝ test (read (Ψ v p))) (Icc 0 1) u)^2 ∂Γ)≤
            (B*(3*Real.exp 1*C*lam^2)^m)^2 := by
  intro a R ρ s t θ h g F μ d w c Γ G C k D
  obtain ⟨hq,hq1,_⟩ := VisitScales.schedule_q hK hn
  obtain ⟨hr,hr1,hδ,hcap,_⟩ := row.bounds hq hq1
  have hδp : 0<δ := by linarith
  obtain ⟨_,hR1,_⟩ := VisitScales.one_step hq hq1 (mul_pos hr hδp) hcap
  have hR : 0<R := VisitScales.R_pos hq (r*δ)
  have ha : 0<a := Precision.a_pos hK
  have hLu : LipschitzWith 1 (fderiv ℝ U) := LipschitzWith.of_dist_le_mul
    (fun x y=>by simpa only [NNReal.coe_one,one_mul,dist_eq_norm] using hLip x y)
  have hUc : ContDiff ℝ 1 U := contDiff_one_iff_fderiv.mpr ⟨hdU,hLu.continuous⟩
  have hS : 0<1-R^2 := by
    nlinarith [mul_pos (show 0<1-R by linarith) (show 0<1+R by linarith)]
  have hs : 0<s := Real.sqrt_pos.mpr hS
  have hsEq : s^2=1-R^2 := Real.sq_sqrt hS.le
  have hs1 : s<1 := by
    by_contra! hs'
    nlinarith [mul_nonneg (sub_nonneg.mpr hs') (show 0≤s+1 by linarith),sq_pos_of_pos hR]
  have hR' : Real.sqrt (1-s^2)=R := by rw [hsEq,sub_sub_cancel,Real.sqrt_sq_eq_abs,abs_of_pos hR]
  have has : a*(r*s)^2≤1/8 := by
    have hprod : 0≤r*s := by positivity
    have hp : r*s≤1 := (mul_le_mul_of_nonneg_right hr1 hs.le).trans (by linarith)
    have hh : (r*s)^2≤3 := by have HH := pow_le_one₀ hprod hp (n:=2); linarith
    exact (mul_le_mul_of_nonneg_left hh ha.le).trans (manuscript_kernel_small hK hn hA)
  obtain ⟨Y,hY,hYE,hEnergy⟩ := actual_scheduled_force_energy hk hK hn hA hsc hdU hLip x₀ hmode
    row p L v z hL hv hz
  obtain ⟨A₀,φ,hφ,hAxis,Ψ,hΨ0,hΨ,hΨm,hClock⟩ := actual_clock_for_observable hk ha hr hr1 hUc hsc
    hLip x₀ hmode hs hs1 has x δ hδp m hm
  rw [hR'] at hClock
  refine ⟨Y,hY,hYE,A₀,φ,hφ,hAxis,Ψ,hΨ0,hΨ,hΨm,fun u hu test lam hl hD=>?_⟩
  intro read B
  let J : W→ₗᵢ[ℝ]E :=
    { toLinearMap := (includeBlock (none : Option Bool)).toLinearMap
      norm_map' := includeBlock_norm (none : Option Bool) }
  let f := fun y : X=>innerSL ℝ test (posteriorForce F (extend (width r t θ) 1)
    (extend (Y (c+toGainGaussian y)) 1))
  have hT (y : X) : innerSL ℝ (J test)
      (J (posteriorForce F (extend (width r t θ) 1) (extend (Y (c+toGainGaussian y)) 1)))=f y :=
    J.inner_map_map ..
  have hFE := hEnergy x (J test)
  simp only [show ‖J test‖=‖test‖ from J.norm_map _] at hFE
  let ff := fun y : X=>innerSL ℝ (J test) (J (posteriorForce F (extend (width r t θ) 1)
    (extend (Y (c+toGainGaussian y)) 1)))
  change ClockPureSobolev.smoothGrowth ρ ff ∧ ∀ n,0<n →
    scalarEnergy ρ n ff ≤ (B*(n.factorial:ℝ)*32^n)^2 at hFE
  have hff : ff=f := funext hT
  rw [hff] at hFE
  have hCap (j : ℕ) (hj : 0<j) (hj' : j≤2*m) :
      scalarEnergy ρ j f≤B^2*lam^(2*j) := by
    refine (hFE.2 j hj).trans ?_
    have hfact : (j.factorial:ℝ)≤(j:ℝ)^j := by exact_mod_cast Nat.factorial_le_pow j
    have hpow : ((j:ℝ)*32)^j≤lam^j := by
      apply pow_le_pow_left₀ (by positivity) _ j
      have hj'' : (j:ℝ)≤2*(m:ℝ) := by exact_mod_cast hj'
      linarith
    have hB : 0≤B := by
      dsimp [B,h]
      have hdisk := graded_gain_disk p hR hR1 hL hv hz
      have hrad : 0<radial t θ := (div_pos hR (Real.sqrt_pos.2 (by norm_num))).trans_le hdisk.2
      exact mul_nonneg (mul_nonneg ha.le (mul_nonneg hr.le hrad.le)) (norm_nonneg _)
    have Hb : B*(j.factorial:ℝ)*32^j≤B*lam^j := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hfact (by positivity)).trans (by rwa [mul_pow] at hpow)) hB
    exact (pow_le_pow_left₀ (by positivity) Hb 2).trans_eq
      (by rw [mul_pow,← pow_mul,Nat.mul_comm j 2])
  exact hClock u hu f B lam (by linarith) hD hFE.1 hCap

end
end ColdStartV13.ClockScheduledPureBound
#print axioms ColdStartV13.ClockScheduledPureBound.actual_scheduled_pure_clock_bound
