import ColdStartV13.VisitGaussianInitialGeometryCut
import ColdStartV13.VisitGaussianInitialSignedDonor
import ColdStartV13.VisitGaussianActualOriginalMoment
import ColdStartV13.VisitGaussianActualSpareRead

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GainActualForwardClock ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.ImplicitRowVolterra ColdStartV13.SignedAngularVelocityGaussian
open ColdStartV13.QuadratureTensor ColdStartV13.VisitGrid
open ColdStartV13.VisitInitialLieForce ColdStartV13.VisitGaussianInitialSignedDonor
open ColdStartV13.VisitGaussianClockPairLaw ColdStartV13.VisitGaussianActualSpareRead
open ColdStartV13.VisitGaussianLiteralAngularMoment ColdStartV13.VisitGaussianInitialGeometryCut

namespace ColdStartV13.VisitGaussianInitialVectorOrder
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "W"=>V (Bool×ι)
local notation "Γ"=>Measure.prod (stdGaussian E) (stdGaussian E)

set_option maxRecDepth 2500 in
set_option maxHeartbeats 1600000 in
/-- The native vector initial force at t=v/2, differentiated L times
in v, on its original single Gaussian seed. The spare is only a padding
coordinate of the exact signed chart, then eliminated by its product law. -/
theorem actual {U:E→ℝ} {κ a:ℝ} (hk:1≤κ) (ha:0<a) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:E) (hmode:∀x,U x₀≤U x)
    (x:E) (A:ℝ→E→E) (h₀:∀w,A 0 w=w)
    (hA:∀v∈unit,∀w,HasDerivAt (fun t=>A t w)
      ((-1/2:ℝ) • raw (meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)) x (v,A v w)) v)
    (L:ℕ) (hL:0<L) (v:ℝ) (hv:v∈unit):
    let f:=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
    let D:=fun w:E=>iteratedDerivWithin L (fun t=>raw f x (t,A t w)) unit v
    MemLp D 2 (stdGaussian E) ∧ (∫w,‖D w‖^2 ∂stdGaussian E)≤
      (Real.sqrt (Fintype.card ι:ℝ)*originalBound L^(33*L))^2:=by
  intro f D
  obtain ⟨Y,Q,hQ,hPhys,hEq,hSec⟩:=VisitGaussianInitialGeometryCut.actual (ι:=ι)
    hk ha hsmall hU hsc hLip x₀ hmode
  obtain ⟨hDisk,hTan⟩:=initial_window hv
  have hMoment:OriginalMoment ι:=VisitGaussianActualOriginalMoment.actual ι
  let T:=fun w:W=>iteratedDeriv L (fun t=>Q (t,originalPull ι x w) originalEnd) (1/2-v)
  have hn:L-1+1=L:=by omega
  have HT:MemLp T 2 (gaussian (Bool×ι)) ∧ (∫w,‖T w‖^2 ∂gaussian (Bool×ι))≤
      (Real.sqrt (Fintype.card ι:ℝ)*originalBound L^(33*L))^2:=by
    have H:=hMoment (U:=U) (κ:=κ) (a:=a) (r:=1) (t:=0) (ψ:=1/2) (z:=1/2-v)
      hk ha (by norm_num:0<(1:ℝ)) (by norm_num:(1:ℝ)≤1)
      hsmall hU hsc hLip x₀ hmode hDisk (by norm_num:|(1/2:ℝ)|≤1) hTan
      Y Q hQ hPhys x L (L-1) (by omega)
    simpa only [hn,T] using H
  have hshift(w:E×E):D w.2=((-1:ℝ)^L) • T (join w):=by
    let b:=packed x w.1 w.2
    let F:=fun t=>Q (t,b) originalEnd
    have he:EqOn (fun t=>F (1/2-t)) (fun t=>raw f x (t,A t w.2)) unit:=by
      intro t ht
      exact value hk ha hU hsc hLip x₀ hmode x w.1 w.2 t ht A h₀ hA
        (Y (1/2-t,b)) (Q (1/2-t,b)) (hEq t ht b).1 (hEq t ht b).2
    have hF:ContDiffAt ℝ L F (1/2-v):=hSec L v hv b originalEnd
    have hC:ContDiffAt ℝ L (fun t=>F (1/2-t)) v:=hF.comp v (contDiffAt_const.sub contDiffAt_id)
    calc
      D w.2=iteratedDerivWithin L (fun t=>F (1/2-t)) unit v:=
        (iteratedDerivWithin_congr (n:=L) he hv).symm
      _=iteratedDeriv L (fun t=>F (1/2-t)) v:=
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num:(0:ℝ)<1)) hC hv
      _=((-1:ℝ)^L) • iteratedDeriv L F (1/2-v):=congrFun (iteratedDeriv_comp_const_sub L F (1/2)) v
      _=((-1:ℝ)^L) • T (join w):=by unfold T originalPull F b; rw [packed_join]
  have hP:MemLp (fun w:E×E=>D w.2) 2 Γ:=by
    rw [show (fun w:E×E=>D w.2)=fun w=>((-1:ℝ)^L) • (T ∘ join) w from funext hshift]
    exact (HT.1.comp_measurePreserving join_pres).const_smul ((-1:ℝ)^L)
  have hm:AEStronglyMeasurable D (stdGaussian E):=hP.aestronglyMeasurable.prodMk_left.exists.choose_spec
  have hsnd:MeasurePreserving Prod.snd Γ (stdGaussian E):=measurePreserving_snd
  have hnm:=eLpNorm_comp_measurePreserving hm hsnd (p:=2)
  have hmem:MemLp D 2 (stdGaussian E):=memLp_iff.2 (hnm ▸ hP.eLpNorm_lt_top)
  have hrnorm:(fun w:E×E=>‖D w.2‖^2)=fun w=>‖T (join w)‖^2:=by
    funext w
    rw [hshift w,norm_smul,Real.norm_eq_abs,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have hI:(∫w,‖T (join w)‖^2 ∂Γ)=∫w,‖D w‖^2 ∂stdGaussian E:=by
    have HI:=integral_fun_snd (μ:=stdGaussian E) (ν:=stdGaussian E) (fun w=>‖D w‖^2)
    rw [hrnorm] at HI
    simpa using HI
  have hmT:AEStronglyMeasurable (fun w=>‖T w‖^2) (Measure.map (join (ι:=ι)) Γ):=by
    rw [join_pres.map_eq]
    exact HT.1.aestronglyMeasurable.norm.pow 2
  have hmap:=integral_map join_pres.measurable.aemeasurable hmT
  rw [join_pres.map_eq] at hmap
  exact ⟨hmem,hI.symm.le.trans (hmap.symm.le.trans HT.2)⟩

end
end ColdStartV13.VisitGaussianInitialVectorOrder
#print axioms ColdStartV13.VisitGaussianInitialVectorOrder.actual
