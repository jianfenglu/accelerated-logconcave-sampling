import ColdStartV13.V13SignedAngularActualAllOrderBundle
import ColdStartV13.V13SignedAngularScheduleScale

section
open Set MeasureTheory
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularSource
open ColdStartV13.SignedAngularActualDomain ColdStartV13.SignedAngularActualAllOrder
open ColdStartV13.SignedAngularScheduleScale ColdStartV13.SignedAngularNumericGrade
open ColdStartV13.SignedAngularActiveCommutator ColdStartV13.SignedAngularTwoLeg
namespace ColdStartV13.SignedAngularManuscriptRms
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "N"=>Bool×ι
local notation "W"=>V N
local notation "X"=>V (Option Bool×ι)
local notation "Path"=>C(UnitInterval,E)

set_option maxHeartbeats 600000 in
/-- Exact signed-angle instance from Appendix A: ψ=R²/L and the
original fixed physical ordered gain. There is no abstract jet bank
premise. The selected original posterior path satisfies the bound
simultaneously at all admissible inputs and all requested orders. -/
theorem scheduled_rms {U:E→ℝ} {κ a r t R:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (m:E) (hmode:∀x,U m≤U x)
    (hR:0<R) (hR1:R≤1) (ht:0≤t) (ht1:t≤Real.sqrt (1-R^2))
    (L:ℕ) (hL:0<L):
    let ψ:=R^2/(L:ℝ)
    ∃Y Q:ℝ×X→Path,
      ContDiffOn ℝ ∞ Y (region t ψ) ∧ ContDiffOn ℝ ∞ Q (region t ψ) ∧
      (∀p∈region t ψ,
        Y p=affine r t (signedAngle ψ p.1) p.2+orderedOp r t (signedAngle ψ p.1) (Q p) ∧
        ∀u,Q p u=posteriorForce (scaledPotential U a) (width r t (signedAngle ψ p.1) u) (Y p u)) ∧
      (∀(z:ℝ),z∈Icc (0:ℝ) 1→∀(x:E)(k:ℕ),k<L→
        let F:=fun w:W=>iteratedDeriv (k+1) (fun s=>Q (s,pull x w) fullEnd) z
        MemLp F 2 (gaussian N) ∧ (∫w,‖F w‖^2 ∂gaussian N)≤
          (Real.sqrt (Fintype.card ι:ℝ)*bound L^(33*L))^2):=by
  intro ψ
  obtain ⟨Y,Q,hY,hQ,hPhys,_hPhi⟩:=original_domain (t:=t) (ψ:=ψ) hk ha hr hr1 hsmall hU hsc hLip m hmode
  refine ⟨Y,Q,hY,hQ,hPhys,?_⟩
  intro z hz x k hkL
  have hL':(1:ℝ)≤L:=by exact_mod_cast hL
  have hP:0≤ψ:=by dsimp [ψ];positivity
  have hP':ψ≤R^2:=div_le_self (by positivity) hL'
  have hR2:R^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ hR.le hR1 2
  have hψ:|ψ|≤1:=by
    rw [abs_of_nonneg hP]
    exact hP'.trans hR2
  have hScale:=physical_schedule_scale hL' hR hR1 ht ht1 hz fullEnd
  have hRadius:0<1-t^2-(signedAngle ψ z)^2:=Real.sqrt_pos.mp hScale.1
  have hSquare:Real.sqrt (1-t^2-(signedAngle ψ z)^2)^2=1-t^2-(signedAngle ψ z)^2:=
    Real.sq_sqrt hRadius.le
  have hT:|ψ|≤4*(1-t^2-(signedAngle ψ z)^2):=by
    rw [abs_of_nonneg hP]
    have hHalf:R^2/2≤Real.sqrt (1-t^2-(signedAngle ψ z)^2)^2:=hScale.2.1
    rw [hSquare] at hHalf
    linarith only [hP',hHalf,sq_nonneg R]
  exact actual_signed_rms hk ha hr hr1 hsmall hU hsc hLip m hmode (by linarith) hψ hT Y Q hQ hPhys x L k hkL
end
end ColdStartV13.SignedAngularManuscriptRms
#print axioms ColdStartV13.SignedAngularManuscriptRms.scheduled_rms
end
