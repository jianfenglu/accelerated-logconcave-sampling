import ColdStartV13.V13SignedAngularJointSeeds
import ColdStartV13.V13SignedAngularVelocityGaussian
import ColdStartV13.GainWeakTime

/-! Decode the literal packed Volterra force as the two trajectories
for the signed ordered gain before any parameter differentiation. -/

open Set Filter Finset MeasureTheory
open scoped Topology
open ColdStartV13.GaussianSobolev
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowGainKernel
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.V13GainPhysicalSolution
open ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularMarks
open ColdStartV13.SignedAngularVelocityGaussian
open ColdStartV13.RegSpaceGainAffineBudget ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.GainPath ColdStartV13.GainFlow
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.ForceMixing

namespace ColdStartV13.SignedAngularOrderedLift

noncomputable section

variable {ι : Type} [Fintype ι]
local notation "E" => V ι
local notation "Path" => C(UnitInterval,E)

/-- The actual pair of observed noise coordinates driven by the
same force as in the signed implicit rows. -/
def obs (r t θ : ℝ) (w g : E) (Q : Path) (u : UnitInterval) : E × E :=
  (w-r • prefixCLM (slope t θ false) (slope_integrable t θ false) Q u,
   g-r • prefixCLM (slope t θ true) (slope_integrable t θ true) Q u)

/-- Reconstruction of the implicit center from the two transported
noise coordinates, at every actual prefix. -/
theorem center_of_obs (r t θ : ℝ) (x w g : E) (Y Q : Path)
    (hY : Y=affine r t θ (packed x w g)+orderedOp r t θ Q)
    (u : UnitInterval) :
    Y u=r • x + r • ((orderedGain t θ false u) • (obs r t θ w g Q u).1 +
      (orderedGain t θ true u) • (obs r t θ w g Q u).2) := by
  rw [hY]
  apply PiLp.ext
  intro i
  simp only [obs, ContinuousMap.add_apply, affine, gainAffinePath_apply, orderedOp,
    ImplicitRowGainKernel.gainOperator,Fintype.sum_bool, _root_.add_apply,ContinuousLinearMap.comp_apply,pathScalarMul_eval,
    ContinuousMap.smul_apply,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  simp only [scalarRead_apply,gainAffineCoefficients,Fintype.sum_option,Fintype.sum_bool,packed]
  ring

private theorem prefix_inter (r t θ : ℝ) (Q : Path) (u : UnitInterval) (j : Bool) :
    r • prefixCLM (slope t θ j) (slope_integrable t θ j) Q u =
      (r*(if j then 2*θ else 2*t)) •
        ∫ s in leg j ∩ Icc 0 (u:ℝ), extend Q s := by
  let c := if j then 2*θ else 2*t
  have hleg : MeasurableSet (leg j) := by cases j <;> exact measurableSet_Icc
  have he : (fun s=>slope t θ j s • extend Q s)=
      (leg j).indicator (fun s=>c • extend Q s) := by
    funext s
    change (((leg j).indicator (fun _ : ℝ=>c)) s) • extend Q s = _
    by_cases hs : s ∈ leg j <;> simp [hs]
  rw [prefixCLM_apply,he,integral_indicator hleg,Measure.restrict_restrict hleg,
      integral_smul,smul_smul]

theorem obs_vertical (r t θ : ℝ) (w g : E) (Q : Path) (u : UnitInterval)
    (hu : (u : ℝ) ≤ 1/2) :
    obs r t θ w g Q u =
      (w,g-(r*(2*θ)) • (∫ s in (0:ℝ)..(u:ℝ),extend Q s)) := by
  have hh : leg false ∩ Icc 0 (u:ℝ) ⊆ {(1/2:ℝ)} := by
    intro s hs
    change s∈Icc (1/2:ℝ) 1 ∩ Icc 0 (u:ℝ) at hs
    exact Set.mem_singleton_iff.mpr (le_antisymm (hs.2.2.trans hu) hs.1.1)
  have hn : (volume : Measure ℝ).restrict (leg false ∩ Icc 0 (u:ℝ)) = 0 := by
    exact Measure.restrict_eq_zero.mpr (measure_mono_null hh (measure_singleton _))
  have hv : leg true ∩ Icc 0 (u:ℝ) = Icc 0 (u:ℝ) := by
    apply inter_eq_right.mpr
    exact Icc_subset_Icc_right hu
  rw [obs,prefix_inter,prefix_inter,hn,integral_zero_measure,smul_zero,sub_zero,hv,
    integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le u.2.1]
  rfl

theorem obs_horizontal (r t θ : ℝ) (w g : E) (Q : Path) (u : UnitInterval)
    (hu : (1/2:ℝ) ≤ (u:ℝ)) :
    obs r t θ w g Q u =
      (w-(r*(2*t)) • (∫ s in (1/2:ℝ)..(u:ℝ),extend Q s),
       g-(r*(2*θ)) • (∫ s in (0:ℝ)..(1/2:ℝ),extend Q s)) := by
  have hh : leg false ∩ Icc 0 (u:ℝ) = Icc (1/2:ℝ) (u:ℝ) := by
    ext s
    simp only [leg, Bool.false_eq_true, ite_false,mem_inter_iff,Set.mem_Icc]
    constructor
    · rintro ⟨⟨h,_⟩,⟨_,h'⟩⟩; exact ⟨h,h'⟩
    · rintro ⟨h,h'⟩; exact ⟨⟨h,h'.trans u.2.2⟩,⟨by linarith,h'⟩⟩
  have hv : leg true ∩ Icc 0 (u:ℝ) = Icc 0 (1/2:ℝ) :=
    inter_eq_left.mpr (Icc_subset_Icc_right hu)
  rw [obs,prefix_inter,prefix_inter,hh,hv,integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
  rfl

def gainV (θ : ℝ) (u : ℝ) : Gain := (0,2*θ*u)
def gainH (t θ : ℝ) (u : ℝ) : Gain := (t*(2*u-1),θ)

theorem gainV_smooth (θ : ℝ) : ContDiff ℝ 1 (gainV θ) := by unfold gainV; fun_prop
theorem gainH_smooth (t θ : ℝ) : ContDiff ℝ 1 (gainH t θ) := by unfold gainH; fun_prop

theorem gainV_deriv (θ u : ℝ) : deriv (gainV θ) u = (0,2*θ) := by
  exact ((hasDerivAt_const u (0:ℝ)).prodMk
    ((hasDerivAt_id u).const_mul (2*θ))).deriv.trans (by simp)

theorem gainH_deriv (t θ u : ℝ) : deriv (gainH t θ) u = (2*t,0) := by
  exact (((((hasDerivAt_id u).const_mul (2:ℝ)).sub_const 1).const_mul t).prodMk
    (hasDerivAt_const u θ)).deriv.trans (by simp [mul_comm])

theorem gainV_eq {t θ : ℝ} (u : UnitInterval) (hu : (u:ℝ) ≤ 1/2) :
    gainV θ u = (orderedGain t θ false u,orderedGain t θ true u) := by
  have hv : vertRamp (u:ℝ) = 2*(u:ℝ) := min_eq_left (by linarith)
  have hh : horizRamp (u:ℝ) = 0 := max_eq_right (by linarith)
  simp [gainV,orderedGain,hv,hh,mul_assoc,mul_left_comm]

theorem gainH_eq {t θ : ℝ} (u : UnitInterval) (hu : (1/2:ℝ) ≤ (u:ℝ)) :
    gainH t θ u = (orderedGain t θ false u,orderedGain t θ true u) := by
  have hv : vertRamp (u:ℝ) = 1 := min_eq_right (by linarith)
  have hh : horizRamp (u:ℝ) = 2*(u:ℝ)-1 := max_eq_left (by linarith)
  simp [gainH,orderedGain,hv,hh]

theorem gainV_disk {t θ u : ℝ} (hd : t^2+θ^2<1) (hu : u∈Icc (0:ℝ) (1/2)) :
    gainV θ u ∈ disk := by
  let v : UnitInterval := ⟨u,⟨hu.1,hu.2.trans (by norm_num)⟩⟩
  have h := orderedGain_sq_le t θ v
  change gainV θ (v:ℝ) ∈ disk
  rw [gainV_eq v hu.2]
  exact (add_le_add h.1 h.2).trans_lt hd

theorem gainH_disk {t θ u : ℝ} (hd : t^2+θ^2<1) (hu : u∈Icc (1/2:ℝ) 1) :
    gainH t θ u ∈ disk := by
  let v : UnitInterval := ⟨u,⟨(by norm_num : (0:ℝ)≤1/2).trans hu.1,hu.2⟩⟩
  have h := orderedGain_sq_le t θ v
  change gainH t θ (v:ℝ) ∈ disk
  rw [gainH_eq v hu.1]
  exact (add_le_add h.1 h.2).trans_lt hd

theorem pairForce_obs (r t θ : ℝ) (x w g : E) (F : E→ℝ) (Y Q : Path)
    (hY : Y=affine r t θ (packed x w g)+orderedOp r t θ Q)
    (hQ : ∀ u,Q u=meanForce (gibbs F) F (width r t θ u) (Y u))
    (u : UnitInterval) {G : Gain}
    (hg : G=(orderedGain t θ false u,orderedGain t θ true u)) :
    pairForce (gibbs F) F r (r • x) G (obs r t θ w g Q u) = Q u := by
  rw [hQ u, hg, pairForce, ← center_of_obs r t θ x w g Y Q hY u]
  congr 1
  unfold width radius
  simp only [ContinuousMap.coe_mk]
  congr 2
  ring

/-- Slip-free reparametrization of the literal force on the vertical
leg. The first row is frozen identically. -/
theorem obs_vertical_ode (r t θ : ℝ) (x w g : E) (F : E→ℝ) (Y Q : Path)
    (hY : Y=affine r t θ (packed x w g)+orderedOp r t θ Q)
    (hQ : ∀ u,Q u=meanForce (gibbs F) F (width r t θ u) (Y u))
    (u : ℝ) (hu : u∈Icc (0:ℝ) (1/2)) :
    let O:=fun v=>obs r t θ w g Q (projIcc (0:ℝ) 1 zero_le_one v)
    HasDerivWithinAt O (actualVelocity (gibbs F) F r (r • x) (gainV θ) u (O u))
      (Icc 0 (1/2)) u := by
  intro O
  let o : UnitInterval := ⟨u,⟨hu.1,hu.2.trans (by norm_num)⟩⟩
  have ho : projIcc (0:ℝ) 1 zero_le_one u = o := projIcc_of_mem zero_le_one o.2
  have hx : Q o = extend Q u := by change Q o=Q (projIcc (0:ℝ) 1 zero_le_one u); rw [ho]
  have hOf : O u=obs r t θ w g Q o := by dsimp [O]; rw [ho]
  have hEq : EqOn (fun v => (w,g-(r*(2*θ)) • ∫ s in (0:ℝ)..v,extend Q s)) O (Icc 0 (1/2)) := by
    intro v hv
    let v' : UnitInterval := ⟨v,⟨hv.1,hv.2.trans (by norm_num)⟩⟩
    change _ = obs r t θ w g Q (projIcc (0:ℝ) 1 zero_le_one v)
    rw [show projIcc (0:ℝ) 1 zero_le_one v=v' from projIcc_of_mem zero_le_one v'.2,
      obs_vertical r t θ w g Q v' hv.2]
  have hI : HasDerivAt (fun v => ∫ s in (0:ℝ)..v,extend Q s) (extend Q u) u :=
    intervalIntegral.integral_hasDerivAt_right ((extend Q).continuous.intervalIntegrable _ _)
      ((extend Q).continuous.stronglyMeasurable.stronglyMeasurableAtFilter)
      (extend Q).continuous.continuousAt
  have hD := (hasDerivAt_const u w).prodMk
    ((hasDerivAt_const u g).sub (hI.const_smul (r*(2*θ))))
  apply (hD.hasDerivWithinAt.congr hEq.symm (hEq hu).symm).congr_deriv
  rw [actualVelocity,gainV_deriv,hOf,pairForce_obs r t θ x w g F Y Q hY hQ o (gainV_eq o hu.2),hx]
  simp [smul_smul,mul_comm]

/-- The horizontal leg uses the vertical endpoint as its initial law,
not a fresh Gaussian second row. -/
theorem obs_horizontal_ode (r t θ : ℝ) (x w g : E) (F : E→ℝ) (Y Q : Path)
    (hY : Y=affine r t θ (packed x w g)+orderedOp r t θ Q)
    (hQ : ∀ u,Q u=meanForce (gibbs F) F (width r t θ u) (Y u))
    (u : ℝ) (hu : u∈Icc (1/2:ℝ) 1) :
    let O:=fun v=>obs r t θ w g Q (projIcc (0:ℝ) 1 zero_le_one v)
    HasDerivWithinAt O (actualVelocity (gibbs F) F r (r • x) (gainH t θ) u (O u))
      (Icc (1/2) 1) u := by
  intro O
  let o : UnitInterval := ⟨u,⟨(by norm_num : (0:ℝ)≤1/2).trans hu.1,hu.2⟩⟩
  have ho : projIcc (0:ℝ) 1 zero_le_one u = o := projIcc_of_mem zero_le_one o.2
  have hx : Q o = extend Q u := by change Q o=Q (projIcc (0:ℝ) 1 zero_le_one u); rw [ho]
  have hOf : O u=obs r t θ w g Q o := by dsimp [O]; rw [ho]
  let c := g-(r*(2*θ)) • ∫ s in (0:ℝ)..(1/2:ℝ),extend Q s
  have hEq : EqOn (fun v => (w-(r*(2*t)) • ∫ s in (1/2:ℝ)..v,extend Q s,c))
      O (Icc (1/2) 1) := by
    intro v hv
    let v' : UnitInterval := ⟨v,⟨(by norm_num : (0:ℝ)≤1/2).trans hv.1,hv.2⟩⟩
    change _ = obs r t θ w g Q (projIcc (0:ℝ) 1 zero_le_one v)
    rw [show projIcc (0:ℝ) 1 zero_le_one v=v' from projIcc_of_mem zero_le_one v'.2,
      obs_horizontal r t θ w g Q v' hv.1]
  have hI : HasDerivAt (fun v => ∫ s in (1/2:ℝ)..v,extend Q s) (extend Q u) u :=
    intervalIntegral.integral_hasDerivAt_right ((extend Q).continuous.intervalIntegrable _ _)
      ((extend Q).continuous.stronglyMeasurable.stronglyMeasurableAtFilter)
      (extend Q).continuous.continuousAt
  have hD := ((hasDerivAt_const u w).sub (hI.const_smul (r*(2*t)))).prodMk (hasDerivAt_const u c)
  apply (hD.hasDerivWithinAt.congr hEq.symm (hEq hu).symm).congr_deriv
  rw [actualVelocity,gainH_deriv,hOf,pairForce_obs r t θ x w g F Y Q hY hQ o (gainH_eq o hu.1),hx]
  simp [smul_smul,mul_comm]

end
end ColdStartV13.SignedAngularOrderedLift
#print axioms ColdStartV13.SignedAngularOrderedLift.center_of_obs
#print axioms ColdStartV13.SignedAngularOrderedLift.obs_vertical
#print axioms ColdStartV13.SignedAngularOrderedLift.obs_horizontal
#print axioms ColdStartV13.SignedAngularOrderedLift.obs_vertical_ode
#print axioms ColdStartV13.SignedAngularOrderedLift.obs_horizontal_ode
