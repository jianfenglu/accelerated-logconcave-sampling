import ColdStartV13.ClockForceAffineEmbedding
import ColdStartV13.ClockScalarEnergyBridge
import ColdStartV13.V13ScheduledForceReadout
import ColdStartV13.GainAxisFactorialBudget

/-! Genuine ordered scheduled two-gain output with the matched analytic
center witness and the full fixed-Gaussian spatial force energy cap. -/
namespace ColdStartV13.ClockScheduledForceEnergy
open Set MeasureTheory Finset InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.ClockForceAffineEmbedding ColdStartV13.ClockScalarEnergyBridge
open ColdStartV13.ClockProductRows ColdStartV13.ClockPureSobolev ColdStartV13.ClockDivergenceSobolev
open ColdStartV13.V13ScheduledForceReadout ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.V13GainPhysicalRows ColdStartV13.GainAxisFactorialBudget
open ColdStartV13.V13GainPhysicalSolution ColdStartV13.ImplicitRowKernelExact
open ColdStartV13.ImplicitRowGainKernel
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowLeastBudget
open ColdStartV13.ImplicitRowFiniteRecurrence ColdStartV13.ImplicitRowVolterra
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.VisitShift ColdStartV13.VisitGrid
open scoped ContDiff NNReal
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι
local notation "X" => V (ι⊕ι)
local notation "E" => GainInput (J:=Bool) (ι:=ι)

set_option maxHeartbeats 1400000 in
theorem actual_scheduled_force_energy {U : W→ℝ} {κ : ℝ} {A K N : ℕ}
    (hk : 1≤κ) (hK : 1≤K) (hn : 2≤Precision.n A K) (hA : 5≤A)
    (hsc : StrongConvexOn Set.univ κ⁻¹ U) (hdU : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x)
    {r δ : ℝ} (row : VisitScales.InScope (Precision.q A K) N r δ)
    (p : ℕ) (L v z : ℝ) (hL : 2≤L) (hv : v∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    let a := Precision.a A K
    let R := VisitScales.R (Precision.q A K) (r*δ)
    let ρ := R/2
    let t := time p R v
    let θ := tilt R L z
    let σ := radial t θ
    let h := r*σ
    let g := orderedGain t θ
    let F := scaledPotential U a
    let d : E→L[ℝ] C(UnitInterval,W) := gainAffinePath r g
    let w := fun j=>-(r^2) • g j
    ∃ Y : E→C(UnitInterval,W), ContDiff ℝ ω Y ∧
      (∀ y i, extend (Y y-d y) i=∫ u,gainKernel w (slope t θ) i u •
        posteriorForce F (extend (width r t θ) u) (extend (Y y) u) ∂pathMeasure) ∧
      ∀ (x : W) (v₀ : E),
        let T := fun y : E=>includeBlock (none : Option Bool)
          (posteriorForce F (extend (width r t θ) 1) (extend (Y y) 1))
        let c : E := includeBlock none (r⁻¹ • x)
        let f := fun y : X=>innerSL ℝ v₀ (T (c+toGainGaussian y))
        let B := a*h*‖v₀‖
        smoothGrowth ρ f ∧ ∀ n,0<n →
          scalarEnergy ρ n f≤(B*(n.factorial:ℝ)*32^n)^2 := by
  intro a R ρ t θ σ h g F d w
  obtain ⟨hq,hq1,_⟩ := VisitScales.schedule_q hK hn
  obtain ⟨hr,hr1,hδ,hcap,_⟩ := row.bounds hq hq1
  obtain ⟨_,hR1,_⟩ := VisitScales.one_step hq hq1 (mul_pos hr (by linarith : 0<δ)) hcap
  have hR : 0<R := VisitScales.R_pos hq (r*δ)
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hdisk := graded_gain_disk p hR hR1 hL hv hz
  have hσ : ρ≤σ := by
    apply le_trans _ hdisk.2
    dsimp [ρ]
    have hpos : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    apply (le_div_iff₀ hpos).mpr
    have ht : Real.sqrt 2≤2 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg 2]
    nlinarith [mul_nonneg hR.le (sub_nonneg.mpr ht)]
  have hh : 0<h := mul_pos hr (hρ.trans_le hσ)
  have hpos : 0<extend (width r t θ) 1 := by
    change 0<width r t θ (projIcc (0:ℝ) 1 zero_le_one 1)
    exact hh.trans_le (width_bounds hr hr1 hdisk.1 _).2.1
  let aN : ℝ≥0 := ⟨a,(Precision.a_pos hK).le⟩
  have ha : 0<a := Precision.a_pos hK
  have hLu : LipschitzWith 1 (fderiv ℝ U) := LipschitzWith.of_dist_le_mul
    (fun x y=>by simpa only [NNReal.coe_one,one_mul,dist_eq_norm] using hLip x y)
  have hUc : ContDiff ℝ 1 U := contDiff_one_iff_fderiv.mpr ⟨hdU,hLu.continuous⟩
  have hLF := ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz hdU aN hLip
  have hMap : ContDiff ℝ 1 (fun v : W=>Real.sqrt a • v) := by fun_prop
  have hFc : ContDiff ℝ 1 F := hUc.comp hMap
  have hZ : Integrable (fun y=>Real.exp (-F y)) volume :=
    scaled_integrable ha (gibbs_integrable_of_mode
      (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hdU.continuous x₀ hmode)
  obtain ⟨Y,hY,hEq,hRead⟩ := scheduled_actual_force_readout hk hK hn hA hsc hdU hLip x₀ hmode
    row p L v z hL hv hz
  refine ⟨Y,hY,hEq,fun x v₀=>?_⟩
  intro T c f B
  let ev := ContinuousMap.evalCLM ℝ (projIcc (0:ℝ) 1 zero_le_one 1) (M:=W)
  have hT : ContDiff ℝ ∞ T :=
    (includeBlock (none : Option Bool)).contDiff.comp
      (((posteriorForce_contDiff F (show 0<aN from ha) hFc hLF hZ hpos).of_le (by simp)).comp
        (ev.contDiff.comp (hY.of_le (by simp))))
  have hTcap (i : E) (n : ℕ) (hn : 0<n) :
      ImplicitRowTensorSlots.allSplits (ImplicitRowStarCML.coeffTensor (ImplicitRowTaylor.jet T i n))
        (a*(32*r)^n*h/h^n) ∧
      ImplicitRowTestedSlots.allTests (ImplicitRowStarCML.coeffTensor (ImplicitRowTaylor.jet T i n))
        (fun _ w=>Real.sqrt (CumulantMajorant.energy w)) (a*(32*r)^n*h/h^n) := by
    have H := (hRead none i n hn).2 (1:ℝ)
    simp only [rowTensor,sub_zero] at H
    exact H
  have hActual (i : E) (n : ℕ) (hn' : 0<n) :=
    actual_derivative_of_axis_budget T i hn'
      (show 0≤a*(32*r)^n*h/h^n by positivity) (hTcap i n hn').1 (hTcap i n hn').2
  have hpoint (n : ℕ) (hn : 0<n) (y : X) :
      (∑ d : Fin n→ι⊕ι,(jet ρ d f y)^2)≤(B*(n.factorial:ℝ)*32^n)^2 := by
    let C := (n.factorial:ℝ)*(a*(32*r)^n*h/h^n)
    have H := embedded_force_test_energy T hT c v₀ toGainGaussian toGainIndices toGainGaussian_basis
      y n (ρ:=ρ) (C:=C) (hActual (c+toGainGaussian y) n hn).2.2
    dsimp only at H
    have hc : 0≤ρ^n*C*‖v₀‖ := by dsimp [C]; positivity
    have hrp : ρ*32*r/h≤32 := by
      apply (div_le_iff₀ hh).mpr
      dsimp [h]
      have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ (by norm_num : (0:ℝ)≤32)) hr.le
      nlinarith [H]
    have hs : ρ^n*C*‖v₀‖=B*(n.factorial:ℝ)*(ρ*32*r/h)^n := by
      change ρ^n*((n.factorial:ℝ)*(a*(32*r)^n*h/h^n))*‖v₀‖ =
        a*h*‖v₀‖*(n.factorial:ℝ)*(ρ*32*r/h)^n
      rw [div_pow (ρ*32*r),show ρ*32*r=ρ*(32*r) by ring,mul_pow ρ (32*r)]
      ring
    have hcomp : ρ^n*C*‖v₀‖ ≤ B*(n.factorial:ℝ)*32^n := by
      rw [hs]
      apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrp n)
      dsimp [B]
      positivity
    refine H.trans ?_
    calc
      _ = (ρ^n)^2*C^2*‖v₀‖^2 := by rw [← pow_mul,Nat.mul_comm n 2]
      _ = (ρ^n*C*‖v₀‖)^2 := by simp only [mul_pow]
      _ ≤ _ := pow_le_pow_left₀ hc hcomp _
  have hf : ContDiff ℝ ∞ f := (innerSL ℝ v₀).contDiff.comp (hT.comp
    (contDiff_const.add (toGainGaussian (ι:=ι)).contDiff))
  have hfg : smoothGrowth ρ f := by
    refine ⟨hf,fun n d=>?_⟩
    by_cases hn' : n=0
    · subst n
      have hb (y : E) : ‖fderiv ℝ T y‖≤32*a*r := by
        have H := (hActual y 1 (by decide)).1
        rw [norm_iteratedFDeriv_one] at H
        change ‖fderiv ℝ T y‖≤(↑(Nat.factorial 1):ℝ)*(a*(32*r)^1*h/h^1) at H
        rw [Nat.factorial_one,Nat.cast_one,one_mul,pow_one,pow_one,mul_div_cancel_right₀ _ hh.ne'] at H
        exact H.trans_eq (by ring)
      let cT : ℝ≥0 := ⟨32*a*r,by positivity⟩
      have hTL : LipschitzWith cT T :=
        lipschitzWith_of_nnnorm_fderiv_le (hT.differentiable (by simp))
          (fun y=>NNReal.coe_le_coe.mp (hb y))
      have hC : LipschitzWith 1 (fun y : E=>c+y) := by
        exact LipschitzWith.of_dist_le_mul (fun y z=>by simp [dist_add_left])
      have H := (innerSL ℝ v₀).lipschitzWith.comp (hTL.comp (hC.comp (toGainGaussian (ι:=ι)).lipschitzWith))
      have Hg : PolyGrowth f := growth_lipschitz H
      simpa only [jet,List.ofFn_zero,scaledDerivatives] using Hg
    · refine growth_of_bound (show 0≤B*(n.factorial:ℝ)*32^n by dsimp [B]; positivity) (fun y=>?_ )
      have hy := hpoint n (Nat.pos_of_ne_zero hn') y
      have hdd : (jet ρ d f y)^2 ≤ (B*(n.factorial:ℝ)*32^n)^2 :=
        (single_le_sum (fun v _=>sq_nonneg (jet ρ v f y)) (mem_univ d)).trans hy
      have hc : 0≤B*(n.factorial:ℝ)*32^n := by dsimp [B]; positivity
      simpa [abs_of_nonneg hc] using sq_le_sq.mp hdd
  exact ⟨hfg,fun n hn=>scalar_energy_from_pointwise ρ n f hfg (hpoint n hn)⟩

end
end ColdStartV13.ClockScheduledForceEnergy
#print axioms ColdStartV13.ClockScheduledForceEnergy.actual_scheduled_force_energy
