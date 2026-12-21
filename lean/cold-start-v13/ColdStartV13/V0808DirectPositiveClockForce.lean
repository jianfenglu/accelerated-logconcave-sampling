import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectPositiveClockJac

namespace ColdStartV13.V0808DirectPositiveClockForce
open Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.V0808DirectPositiveClockJac
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitInitialLagMarkedEnergy
open ColdStartV13.VisitInitialScheduledForceSmooth ColdStartV13.GibbsCurvature
open ColdStartV13.GainActualForwardClock ColdStartV13.ForceMixing
noncomputable section

variable {d : ℕ}
local notation "X" => Space d
local notation "Y" => ℝ×(X×X)
local notation "J" => Set.prod (Icc (0:ℝ) (1/2)) (univ : Set (X×X))

def force (C : Data d) (a : Y) : X :=
  Fout C.frame a.1 a.2.1 a.2.2

def rootTime (C : Data d) (a : Y) : X :=
  fderiv ℝ (root C) a (1,0)

theorem rootTime_eq (C : Data d) (a : Y) :
    deriv (fun u=>B C.frame u a.2.1 a.2.2) a.1=rootTime C a := by
  let r : ℝ→Y := fun u=>(u,a.2)
  have hr : HasDerivAt r (1,0) a.1 :=
    (hasDerivAt_id a.1).prodMk (hasDerivAt_const a.1 a.2)
  have h := (((root_smooth C).differentiable (by norm_num) a).hasFDerivAt).comp_hasDerivAt a.1 hr
  exact h.deriv

theorem force_cont (C : Data d) : ContinuousOn (force C) J := by
  have hA : 90≤C.A := by have := C.hA; omega
  let U := scaledPotential C.U C.a
  let μ := gibbs U
  let g : ℝ×X→X := Function.uncurry (meanForce μ U)
  let R : Y→ℝ×X := fun a=>(Real.sqrt (1-a.1^2),a.2.1+a.1 • root C a)
  have hg : ContinuousOn g (Ioi (0:ℝ) ×ˢ (univ : Set X)) :=
    (actual_meanForce_joint_smooth C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode 1).continuousOn
  have hx : Continuous (fun a : Y=>a.2.1) := continuous_fst.comp continuous_snd
  have hR : Continuous R :=
    (continuous_const.sub (continuous_fst.pow 2)).sqrt.prodMk
      (hx.add (continuous_fst.smul (root_smooth C).continuous))
  have hmaps : MapsTo R J (Ioi (0:ℝ) ×ˢ (univ : Set X)) := by
    intro a ha
    have ht : a.1∈Icc (0:ℝ) (1/2) := ha.1
    have hb : 0<1-a.1^2 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    exact ⟨Real.sqrt_pos.mpr hb,mem_univ _⟩
  have he : force C=g ∘ R := by
    funext a
    change C.frame.force (Real.sqrt (1-a.1^2)) (a.2.1+a.1 • root C a)=_
    unfold ClockScheduledHstarPrice.Data.frame
    rw [literal_force hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode]
    rfl
  rw [he]
  exact hg.comp hR.continuousOn hmaps

theorem array_cont (C : Data d) :
    ContinuousOn (fun a : Y=>mark C.frame a.1 a.2.1 a.2.2 .array) J := by
  change ContinuousOn (fun a : Y=>root C a-a.2.2+a.1 • force C a) J
  exact ((root_smooth C).continuous.sub continuous_snd.snd).continuousOn.add
    (continuous_fst.continuousOn.smul (force_cont C))

theorem delta_cont (C : Data d) :
    ContinuousOn (fun a : Y=>mark C.frame a.1 a.2.1 a.2.2 .delta) J := by
  have h : Continuous (rootTime C) :=
    ((root_smooth C).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have he : (fun a : Y=>mark C.frame a.1 a.2.1 a.2.2 .delta)=fun a=>rootTime C a+force C a := by
    funext a
    change deriv (fun u=>B C.frame u a.2.1 a.2.2) a.1 + force C a = _
    rw [rootTime_eq]
  rw [he]
  exact h.continuousOn.add (force_cont C)

#print axioms rootTime_eq
#print axioms force_cont
#print axioms array_cont
#print axioms delta_cont
end
end ColdStartV13.V0808DirectPositiveClockForce

#assert_standard_axioms ColdStartV13.V0808DirectPositiveClockForce.array_cont

#assert_standard_axioms ColdStartV13.V0808DirectPositiveClockForce.delta_cont
