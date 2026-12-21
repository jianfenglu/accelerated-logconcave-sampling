import ColdStartV13.GainActualForwardClock
import ColdStartV13.GainAxisVolterraIdentification

/-!
# The actual forward-clock scalar center satisfies its exact Volterra equation
-/

namespace ColdStartV13.GainActualAxisVolterra

open Set MeasureTheory
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GainActualForwardClock ColdStartV13.GainAxisVolterraIdentification
open scoped ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1100000 in
/-- Directly reusable with the A,hA₀,hDt fields of
v13_actual_forward_clock. It identifies the same actual A,
not a separately selected gain-flow approximation. -/
theorem actual_forward_axis_center_volterra {U : E→ℝ} {κ a r s b e : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (hb : s<b) (he : 0<e)
    (A : ℝ→ℝ→E→E→E)
    (hA₀ : ∀ θ y w,A 0 θ y w=w)
    (hDt : ∀ t∈Ioo (-b) b,∀ θ,|θ|≤e → ∀ y w,
      HasDerivAt (fun v=>A v θ y w)
        (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
          (r*Real.sqrt (1-t^2-θ^2)) (y+(r*t) • A t θ y w)) t)
    (x z : E) (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let Y := fun v=>x+(r*s*v) • A (s*v) 0 x z
    Y u-(x+(r*s*u) • z) =
      (-(r*s)^2*u) • ∫ v in Icc (0:ℝ) u,
        f (r*Real.sqrt (1-(s*v)^2)) (Y v) := by
  intro F f Y
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let T := fun t : ℝ=>r*Real.sqrt (1-t^2)
  let S := fun t : ℝ=>x+(r*t) • A t 0 x z
  let Q : ℝ→E := fun t=>f (T t) (S t)
  have hAd (t : ℝ) (ht : t∈Icc 0 s) : HasDerivAt (fun v=>A v 0 x z) (-r • Q t) t := by
    have htb : t∈Ioo (-b) b :=
      ⟨(neg_lt_zero.mpr (hs.trans hb)).trans_le ht.1,ht.2.trans_lt hb⟩
    have hv : |(0:ℝ)|≤e := by rw [abs_zero]; exact he.le
    have hl := hDt t htb (0:ℝ) hv x z
    simp only [zero_pow (by decide : (2:ℕ)≠0),sub_zero] at hl
    exact hl
  have hAc : ContinuousOn (fun v=>A v 0 x z) (Icc 0 s) :=
    fun t ht=>(hAd t ht).continuousAt.continuousWithinAt
  have hTc : Continuous T := by unfold T; fun_prop
  have hSc : ContinuousOn S (Icc 0 s) :=
    continuousOn_const.add (((continuous_const.mul continuous_id).continuousOn).smul hAc)
  have hPos (t : ℝ) (ht : t∈Icc 0 s) : 0<T t := by
    have ht' := ht.2.trans_lt hs1
    have hh : 0<1-t^2 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht'.le)]
    exact mul_pos hr (Real.sqrt_pos.2 hh)
  have hfc : ContinuousOn (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)) :=
    (actual_meanForce_joint_smooth (E:=E) hk ha hU hsc hLip x₀ hmode 0).continuousOn
  let TS : ℝ→ℝ×E := fun t=>(T t,S t)
  have hTS : ContinuousOn TS (Icc 0 s) := hTc.continuousOn.prodMk hSc
  have hMap : MapsTo TS (Icc 0 s) (Ioi (0:ℝ) ×ˢ (univ : Set E)) :=
    fun t ht=>⟨hPos t ht,mem_univ _⟩
  have hQc : ContinuousOn Q (Icc 0 s) := by
    change ContinuousOn ((Function.uncurry f) ∘ TS) (Icc 0 s)
    exact hfc.comp hTS hMap
  have hb := rescaled_axis_center (fun t=>A t 0 x z) Q x z (hA₀ 0 x z) (r:=r)
    hs hAd hQc u hu
  simpa only [Y,Q,T,S,mul_assoc] using hb

end
end ColdStartV13.GainActualAxisVolterra
