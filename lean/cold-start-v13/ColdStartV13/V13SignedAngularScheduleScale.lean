import ColdStartV13.V13SignedAngularChart
import ColdStartV13.V13OrderedGainGeometry
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open Set Filter
open scoped Topology
open ColdStartV13.SignedAngularChart ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.ImplicitRowVolterra ColdStartV13.GainPath
namespace ColdStartV13.SignedAngularScheduleScale
noncomputable section

def gainAt (t ψ:ℝ) (u:UnitInterval) (z:ℝ):Gain :=
  (orderedGain t (signedAngle ψ z) false u,orderedGain t (signedAngle ψ z) true u)

def tangent (ψ:ℝ) (u:UnitInterval):Gain := (0,-ψ*vertRamp u)

theorem signed_tangent (t ψ:ℝ) (u:UnitInterval) (z:ℝ):
    HasDerivAt (gainAt t ψ u) (tangent ψ u) z:=by
  have hz:= (hasDerivAt_const z (1/2:ℝ)).sub (hasDerivAt_id z)
  have hθ:HasDerivAt (signedAngle ψ) (-ψ) z:=by
    change HasDerivAt (fun u : ℝ=>ψ*(1/2-u)) (-ψ) z
    simpa only [Pi.sub_apply,id_eq,zero_sub,mul_neg,mul_one] using hz.const_mul ψ
  exact (hasDerivAt_const z (t*horizRamp u)).prodMk (hθ.mul_const (vertRamp u))

/-- The manuscript's original signed angular grade, with the endpoint
radius frozen at every prefix; `ψ=R²/L` costs only `2ρ²/L`. -/
theorem physical_schedule_scale {L R t z:ℝ}
    (hL:1≤L) (hR:0<R) (hR₁:R≤1) (ht:0≤t) (ht₁:t≤Real.sqrt (1-R^2))
    (hz:z∈Set.Icc (0:ℝ) 1) (u:UnitInterval) :
    let ψ:=R^2/L
    let ρ:=Real.sqrt (1-t^2-(signedAngle ψ z)^2)
    0<ρ ∧ R^2/2≤ρ^2 ∧ ‖tangent ψ u‖≤2*ρ^2/L ∧
      (∀ k:ℕ,2≤k→iteratedDeriv k (gainAt t ψ u) z=0) :=by
  intro ψ ρ
  have hLp:0<L:=zero_lt_one.trans_le hL
  have hR2:R^2≤1:=by nlinarith
  have hP:0≤ψ:=by dsimp [ψ];positivity
  have hP':ψ≤R^2:=by dsimp [ψ];exact div_le_self (by positivity) hL
  have hθ:|signedAngle ψ z|≤R^2/2:=by
    have hz':|1/2-z|≤1/2:=abs_le.mpr ⟨by linarith [hz.2],by linarith [hz.1]⟩
    rw [signedAngle,abs_mul,abs_of_nonneg hP]
    exact (mul_le_mul hP' hz' (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht2:t^2≤1-R^2:=by
    have h:=pow_le_pow_left₀ ht ht₁ 2
    rw [Real.sq_sqrt (by linarith)] at h
    exact h
  have hθ2:(signedAngle ψ z)^2≤R^2/4:=by
    have h:=pow_le_pow_left₀ (abs_nonneg _) hθ 2
    rw [sq_abs] at h
    nlinarith [mul_le_mul_of_nonneg_right hR2 (sq_nonneg R)]
  have hρ:R^2/2≤1-t^2-(signedAngle ψ z)^2:=by linarith
  have hρp:0<1-t^2-(signedAngle ψ z)^2:=(by positivity : 0<R^2/2).trans_le hρ
  have hρ2:ρ^2=1-t^2-(signedAngle ψ z)^2:=Real.sq_sqrt hρp.le
  refine ⟨Real.sqrt_pos.mpr hρp,hρ2.symm ▸ hρ,?_,?_⟩
  · have hu:=ramp_bounds u
    have ht':‖tangent ψ u‖≤ψ:= by
      change max ‖(0:ℝ)‖ ‖-ψ*vertRamp u‖≤ψ
      rw [norm_zero,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg hP,abs_of_nonneg hu.1]
      exact max_le hP (mul_le_of_le_one_right hP hu.2.1)
    apply ht'.trans
    dsimp [ψ]
    exact div_le_div_of_nonneg_right (by linarith [hρ2]) hLp.le
  · intro k hk
    obtain ⟨n,rfl⟩:∃n,k=n+1:=⟨k-1,by omega⟩
    rw [iteratedDeriv_succ',show deriv (gainAt t ψ u) = fun _=>tangent ψ u from
      funext fun z=>(signed_tangent t ψ u z).deriv,iteratedDeriv_const]
    simp [show n≠0 by omega]
end
end ColdStartV13.SignedAngularScheduleScale
#print axioms ColdStartV13.SignedAngularScheduleScale.physical_schedule_scale

