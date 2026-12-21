import ColdStartV13.VisitGaussianOffTreeOrbit
import ColdStartV13.VisitGaussianJointAxisInverse
import ColdStartV13.VisitGaussianParameterizedClock
import ColdStartV13.VisitFreshPhysicalSkewCaps
import ColdStartV13.VisitFixedRadiusSmooth

namespace ColdStartV13.VisitGaussianOffTreeMeasurableEnd
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitShift ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GainSkewScalar ColdStartV13.GainActualForwardClock ColdStartV13.ClockActualAxisReadout
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitCoefficientLightOrbitUnique
open ColdStartV13.VisitGaussianOffTreeOrbit ColdStartV13.VisitGaussianJointAxisInverse
open scoped ContDiff NNReal
noncomputable section
variable {d:ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E
local notation "P" => E×Z

set_option maxHeartbeats 900000 in
/-- Original arbitrary-ratio and arbitrary-positive-speed field with its
center dependence restored. Works on the very witnesses already chosen
by the actual frozen-center fit theorem, not a new approximate phase. -/
theorem field (C:Data d) {r R δ:ℝ} (hr:0<r) (hr1:r≤1) (hR:0<R) (hR1:R≤1/2) (hδ:0<δ)
    (A:ℝ→ℝ→E→E→E) (φ:E→E≃E) (Ψ:E→ℝ→Z→Z) (HG:Genuine C r R δ A φ Ψ):
    let s:=endpoint R
    let S:=fun (p:Z) t=>A t 0 p.1 p.2
    let F:=fun p:P=>vector C.U C.a r s p.1 δ S (φ p.1) p.2
    ContDiff ℝ 1 F ∧ ∃b:ℝ≥0,∀p,‖F p‖≤(b:ℝ)*(1+‖p.2‖):=by
  intro s S F
  let Pot:=scaledPotential C.U C.a
  let μ:=gibbs Pot
  let f:=meanForce μ Pot
  obtain ⟨hs,hs1,hρ⟩:=local_clock_gain hR hR1
  have hs':0<s:=hs
  have hs₁:s<1:=hs1
  have hsb:s<(s+1)/2:=by linarith only [hs₁]
  have hA:90≤C.A:=by have:=C.hA;omega
  have hq:C.q≤1/2:=(ComparisonTableBounds.scheduled_row_inputs hA C.k16 rfl C.cut).2.2.1
  have ha8:C.a≤1/8:=by
    change C.q^C.A≤1/8
    calc _≤C.q^3:=pow_le_pow_of_le_one C.frame.q_pos.le (hq.trans (by norm_num)) (by omega)
         _≤((1/2):ℝ)^3:=pow_le_pow_left₀ C.frame.q_pos.le hq _
         _=_:=by norm_num
  have hSmall:C.a*(r*s)^2≤1/8:=
    (mul_le_of_le_one_right C.pars.1.le (pow_le_one₀ (mul_nonneg hr.le hs'.le)
      ((mul_le_of_le_one_right hr.le hs₁.le).trans hr1))).trans ha8
  have hS:ode C.U C.a r s S:=by
    intro p
    refine ⟨HG.1 0 p.1 p.2,?_⟩
    intro t ht
    have h:=HG.2.1 t ⟨by linarith only [hs',ht.1],ht.2.trans_lt hsb⟩ 0
      (by rw [abs_zero];linarith only [hs₁]) p.1 p.2
    simpa only [S,axisForce,zero_pow (by decide:2≠0),sub_zero] using h.hasDerivWithinAt
  have hφ(x w:E):φ x w=S (x,w) s:=HG.2.2.1 x w
  let T:=fun p:Z=>S p s
  have hT:ContDiff ℝ 2 T:=(actual_axis_solution_endpoint_smooth C.hk C.pars.1 hr hr1 C.hU C.hsc
    C.hlip C.x₀ C.hmode hs' hs₁ hSmall S hS).of_le (by simp)
  have hI(x:E):Differentiable ℝ (φ x).symm:=
    (VisitGaussianCommonActualAngle.inverse_chart C.hk C.pars.1 hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode
      hs' hs₁ x (φ x) S (hφ x) hS).differentiable one_ne_zero
  let M:=fun p:Z=>-((Ring.inverse (dw T p)).comp (dx T p))
  obtain ⟨hM,hMe⟩:=VisitGaussianJointAxisInverse.smooth T hT φ hφ hI
  let p₀:=fun p:P=>(p.1,p.2.1)
  have hp₀:ContDiff ℝ 1 p₀:=contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  let V₁:=fun p:P=>M (p₀ p) p.2.2
  let V₂:=fun p:P=>f r p.1-f (r*R) (p.1+(r*s) • T (p₀ p))
  have hv₁:ContDiff ℝ 1 V₁:=(hM.comp hp₀).clm_apply (contDiff_snd.comp contDiff_snd)
  have hT₁:ContDiff ℝ 1 T:=hT.of_le (by norm_num)
  have hf:ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)):=
    actual_meanForce_joint_smooth C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode 1
  have hv₂:ContDiff ℝ 1 V₂:=
    ((VisitFixedRadiusSmooth.at_radius f hf hr).comp contDiff_fst).sub
      ((VisitFixedRadiusSmooth.at_radius f hf (mul_pos hr hR)).comp
        (contDiff_fst.add ((hT₁.comp hp₀).const_smul _)))
  have heq:F=(fun p:P=>δ • (V₁ p,V₂ p)):=by
    funext p
    simp only [F,vector,V₁,V₂,M,hMe,p₀,T,hφ,axisForce,
      show Real.sqrt (1-s^2)=R from hρ,Pot,μ,f]
  have hreg:ContDiff ℝ 1 F:=by
    rw [heq]
    exact (hv₁.prodMk hv₂).const_smul δ
  constructor
  · exact hreg
  let B:=VisitFreshPhysicalSkewCaps.fieldPrice d C.a r s δ
  have hg(x:E):=VisitFreshPhysicalSkewCaps.actual C.hk C.pars.1 hr hr1 hδ C.hU
    C.hsc C.hlip C.x₀ C.hmode hs' hs₁ hSmall x
  have hgrow(p:P):‖F p‖≤B*(1+‖p.2‖):=by
    obtain ⟨S',φ',e',hS',H⟩:=hg p.1
    have hV:vector C.U C.a r s p.1 δ S (φ p.1)=vector C.U C.a r s p.1 δ S' φ':=
      (charts C.hk C.pars.1 hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode hs' hs₁ p.1 δ
        S S' (φ p.1) φ' hS (hφ p.1) hS' e').2
    change ‖vector C.U C.a r s p.1 δ S (φ p.1) p.2‖≤_
    rw [hV]
    exact H.2.2.1 p.2
  have hb:0≤B:=by simpa only [Prod.snd_zero,norm_zero,add_zero,mul_one] using
    (norm_nonneg _).trans (hgrow (0:P))
  exact ⟨⟨B,hb⟩,hgrow⟩

/-- Joint Borel endpoint for any genuine variable (r,R,δ) priced witness.
In fact the entire clock has C¹ center/seed slices at every t∈[0,1]. -/
theorem clock (C:Data d) {r R δ:ℝ} (hr:0<r) (hr1:r≤1) (hR:0<R) (hR1:R≤1/2) (hδ:0<δ)
    (A:ℝ→ℝ→E→E→E) (φ:E→E≃E) (Ψ:E→ℝ→Z→Z) (HG:Genuine C r R δ A φ Ψ):
    ∀t∈Icc (0:ℝ) 1,ContDiff ℝ 1 (fun p:P=>Ψ p.1 t p.2):=by
  obtain ⟨hV,b,hb⟩:=field C hr hr1 hR hR1 hδ A φ Ψ HG
  exact VisitGaussianParameterizedClock.from_field _ hV b hb Ψ
    (fun x=>(HG.2.2.2 x).1) (fun x t ht=>((HG.2.2.2 x).2 t ht).2)

theorem measurable_end (C:Data d) {r R δ:ℝ} (hr:0<r) (hr1:r≤1) (hR:0<R) (hR1:R≤1/2) (hδ:0<δ)
    (A:ℝ→ℝ→E→E→E) (φ:E→E≃E) (Ψ:E→ℝ→Z→Z) (HG:Genuine C r R δ A φ Ψ):
    Measurable (fun p:P=>(Ψ p.1 1 p.2).2):=
  (clock C hr hr1 hR hR1 hδ A φ Ψ HG 1 (by norm_num)).continuous.snd.measurable
end
end ColdStartV13.VisitGaussianOffTreeMeasurableEnd
#print axioms ColdStartV13.VisitGaussianOffTreeMeasurableEnd.field
#print axioms ColdStartV13.VisitGaussianOffTreeMeasurableEnd.measurable_end
