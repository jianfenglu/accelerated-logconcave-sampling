
import ColdStartV13.VisitCoefficientArbitraryOrbit
import ColdStartV13.VisitGaussianInteriorTrueForce
import ColdStartV13.VisitFreshQuantAngle
import ColdStartV13.VisitFreshSkewOrbit
namespace ColdStartV13.VisitCoefficientGlobalGaussianOrbit
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.GainSkewScalar
open ColdStartV13.GainAngleFlow ColdStartV13.GainForwardClock
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitCoefficientLocalNativeLagThreshold
open scoped ContDiff NNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

theorem actual (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1):
    let R:=C.q^2
    let s:=endpoint R
    let b:=(s+1)/2
    let e:=(1-s)/16
    ∃ A φ Ψ,Genuine C r A φ Ψ ∧
      ContDiffOn ℝ 1 (fun p:AngleState E=>A p.1 p.2.1 p.2.2.1 p.2.2.2) (Ioo (-b) b ×ˢ univ) ∧
      (∀t∈Icc (0:ℝ) s,∀θ x w,A t (-θ) x w=A t θ x w) ∧
      (∀t∈Ioo (-b) b,∀θ,|θ|≤e→0<1-t^2-θ^2) ∧
      ∀x,ContDiff ℝ 1 (φ x) ∧ ContDiff ℝ 1 ((φ x).symm) := by
  intro R s b e
  let F:=scaledPotential C.U C.a
  let f:=meanForce (gibbs F) F
  let K:NNReal:=⟨C.a,C.pars.1.le⟩
  have hK(q:ℝ)(hq:0<q)(hqr:q≤r):LipschitzWith K (f q):=
    actual_meanForce_lipschitz C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode q hq (hqr.trans hr1)
  obtain ⟨hs,hs1,_⟩:=local_clock_gain (sq_pos_of_pos C.frame.q_pos) C.frame.q_ceil
  change 0<s at hs
  change s<1 at hs1
  obtain ⟨e',b',he',hb',he,hb,A,hAC,hA₀,hEv,hPos,hDt⟩:=
    VisitFreshQuantAngle.same_explicit_tube hr hs hs1 f (actual_meanForce_joint_smooth C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode 1) K hK
  change e'=e at he'
  change b'=b at hb'
  subst e'
  subst b'
  have het (x:E):=VisitFreshSkewOrbit.physical_orbit C.hk C.pars.1 hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode hs hs1 x (1/2:ℝ)
  choose S φ hφ hS hR hC hCV Ψ hΨ₀ hΨ0 hΨ using het
  let B:=fun (p:Z) t=>A t 0 p.1 p.2
  have hAA (p:Z):B p 0=p.2 ∧ ∀ t∈Icc (0:ℝ) s,HasDerivWithinAt (B p)
      (-r • f (r*sqrt (1-t^2)) (p.1+(r*t) • B p t)) (Icc 0 s) t:=by
    refine ⟨hA₀ 0 _ _,?_⟩
    intro t ht
    have h:=hDt t ⟨by linarith only [hs,hb,ht.1],ht.2.trans_lt hb⟩ 0 (by simpa using he.le) p.1 p.2
    simpa only [B,zero_pow (by decide:2≠0),sub_zero] using h.hasDerivWithinAt
  have eq(x:E)(p:Z):S x p s=A s 0 p.1 p.2:=
    axis_paths_agree (S x) B f hr hs hs1 K hK (hS x) hAA p s (right_mem_Icc.2 hs.le)
  have chart(x w:E):φ x w=A s 0 x w:=(hφ x w).trans (eq x (x,w))
  refine ⟨A,φ,Ψ,⟨hA₀,hDt,chart,?_⟩,hAC,hEv,hPos,?_⟩
  · intro x
    refine ⟨hΨ₀ x,?_⟩
    intro u hu
    let h:=hΨ x u hu
    refine ⟨⟨h.2.1.continuous.measurable,h.1⟩,?_⟩
    intro z
    have heq(w:E):(fun y=>S x (y,w) s)=fun y=>A s 0 y w:=funext fun y=>eq x (y,w)
    simpa only [heq] using (h.2.2 z).1
  · intro x
    exact ⟨(hR x).of_le (by norm_num),VisitGaussianCommonActualAngle.inverse_chart C.hk C.pars.1 hr hr1 C.hU
      C.hsc C.hlip C.x₀ C.hmode hs hs1 x (φ x) (S x) (hφ x) (hS x)⟩
end
end ColdStartV13.VisitCoefficientGlobalGaussianOrbit
#print axioms ColdStartV13.VisitCoefficientGlobalGaussianOrbit.actual

