import ColdStartV13.VisitGaussianActualHorizontalSlice
import ColdStartV13.VisitGaussianHorizontalEnvelope
import ColdStartV13.VisitGaussianActualOriginalMoment
import ColdStartV13.VisitGaussianFixedOrbitVectorOrder
import ColdStartV13.Precision

open Set MeasureTheory ProbabilityTheory
open scoped ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.GainFieldLipschitz ColdStartV13.GainActualForwardClock ColdStartV13.GainAngleFlow ColdStartV13.GainAngleRead
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.QuadratureTensor ColdStartV13.VisitGaussianLocalNumeric ColdStartV13.VisitGaussianActualSpareRead
namespace ColdStartV13.VisitGaussianScheduledHorizontalVectorOrder
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "Γ"=>Measure.prod (stdGaussian E) (stdGaussian E)

theorem dimension {A K s d:ℕ} (hA:1≤A) (hK:K=2^s) (hd:d≤K^(K^2)):
    (d:ℝ)≤(2:ℝ)^(ColdStartV13.Precision.bits A K s):=by
  have he:K^(K^2)=2^(s*(K^2)):=by
    calc _=(2^s)^(K^2):=congrArg (fun k:ℕ=>k^(K^2)) hK
      _=_:=(pow_mul 2 s (K^2)).symm
  have hle:s*(K^2)≤ColdStartV13.Precision.bits A K s:=by
    rw [ColdStartV13.Precision.bits,Nat.mul_comm s (K^2)]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  exact_mod_cast hd.trans (he.trans_le (Nat.pow_le_pow_right (by decide) hle))

set_option maxRecDepth 2500 in
set_option maxHeartbeats 1700000 in
theorem actual {U:E→ℝ} {κ a r R:ℝ} (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hsm:a*3≤1/8) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:E) (hmode:∀x,U x₀≤U x)
    (p L:ℕ) (hL:32≤L) (hLM:2*L≤2^p) (hDim:(Fintype.card ι:ℝ)≤(2:ℝ)^L)
    (hα:((2^p:ℕ):ℝ)*alpha p R≤L) (hR:0<R) (hR1:R≤1/2) (z:ℝ) (hz:z∈unit)
    (A:ℝ→ℝ→E→E→E) (hA0:∀θ y w,A 0 θ y w=w)
    (hAC:ContDiffOn ℝ 1 (fun x:AngleState E=>A x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Ioo (-((endpoint R+1)/2)) ((endpoint R+1)/2) ×ˢ univ))
    (hA:∀t∈Ioo (-((endpoint R+1)/2)) ((endpoint R+1)/2),∀y w,
      HasDerivAt (fun k=>A k (tilt R (L:ℝ) z) y w)
      ((-r) • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2-(tilt R (L:ℝ) z)^2)) (y+(r*t) • A t (tilt R (L:ℝ) z) y w)) t)
    (x:E) (Ψ:E×E→E×E) (hΨ:MeasurePreserving Ψ Γ Γ) (v:ℝ) (hv:v∈unit):
    let F:=fun s w=>orderedForce A (meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)) r x
      (Ψ w).1 (Ψ w).2 (time p R s) (tilt R (L:ℝ) z)
    let D:=fun w:E×E=>iteratedDerivWithin L (fun s=>F s w) unit v
    MemLp D 2 Γ ∧ (∫w,‖D w‖^2 ∂Γ)≤(Fintype.card ι:ℝ)*(G L)^(70*L):=by
  intro F D
  let s:=endpoint R
  let b:=(s+1)/2
  let θ:=tilt R (L:ℝ) z
  let f:=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
  obtain ⟨hs,hs1,_,_,hg⟩:=VisitGaussianPhysicalCubeGeometry.actual p L hR hR1 hL
  have hs':s<b:=by dsimp [b];linarith
  have H(t)(ht:t∈Icc 0 s)(y w:E):HasDerivAt (fun k=>A k θ y w)
      ((-r) • f (r*Real.sqrt (1-t^2-θ^2)) (y+(r*t) • A t θ y w)) t:=
    hA t ⟨by change -((s+1)/2)<t;linarith only [ht.1,hs],ht.2.trans_lt hs'⟩ y w
  have ht(v)(hv:v∈unit):time p R v∈Icc (0:ℝ) s:=(hg v hv z hz).1
  have ht'(v)(hv:v∈unit):time p R v∈Ioo (-b) b:=(hg v hv z hz).2.1
  have hθ:θ∈Ioo (-b) b:=(hg v hv z hz).2.2.1
  have hd(v)(hv:v∈unit):0<1-(time p R v)^2-θ^2:=by linarith only [(hg v hv z hz).2.2.2.2.2.1]
  have hc:Measurable (fun g=>GainAngleRead.shiftedCenter A r x g θ):=by
    let M:=fun g:E=>(θ,(0:ℝ),x,g)
    have hM:Continuous M:=by dsimp [M];fun_prop
    have h:=continuousOn_univ.1 (hAC.continuousOn.comp hM.continuousOn (fun _ _=>⟨hθ,mem_univ _⟩))
    have hC:Continuous (fun g:E=>A θ 0 x g):=h
    change Measurable (fun g:E=>x+(r*θ) • A θ 0 x g)
    exact (continuous_const.add (hC.const_smul (r*θ))).measurable
  have hα':alpha p R≤1/2:=by
    have hm:(0:ℝ)<((2^p:ℕ):ℝ):=by positivity
    have hl:2*(L:ℝ)≤((2^p:ℕ):ℝ):=by exact_mod_cast hLM
    have h:(((2^p:ℕ):ℝ)* (2*alpha p R))≤((2^p:ℕ):ℝ)*1:=by
      calc _=2*(((2^p:ℕ):ℝ)*alpha p R):=by ring
        _≤2*(L:ℝ):=mul_le_mul_of_nonneg_left hα (by positivity)
        _≤_:=by rw [mul_one];exact hl
    have z:2*alpha p R≤1:=(mul_le_mul_iff_right₀ hm).mp h
    linarith
  have hf:ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi (0:ℝ) ×ˢ univ):=
    contDiffOn_infty.2 (fun n=>actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode n)
  have hdiff(w:E×E)(n:ℕ)(t:ℝ)(ht₀:t∈unit)(i:ι):
      DifferentiableWithinAt ℝ (iteratedDerivWithin n (fun v=>F v w i) unit) unit t:=by
    obtain ⟨_,hJ,_,_,he⟩:=VisitGaussianHorizontalEnvelope.profiles A f p hr hf hAC
      (fun v hv=>H _ (ht v hv)) hd hθ ht' x Ψ hΨ.measurable i
    exact (((hJ n t ht₀ w).hasDerivWithinAt).congr_of_mem (fun v hv=>he n v hv w) ht₀).differentiableWithinAt
  have hComp(i:ι):MemLp (fun w=>D w i) 2 Γ ∧ (∫w,(D w i)^2 ∂Γ)≤(Fintype.card ι:ℝ)*(G L)^(69*L):=by
    have e:(fun w=>D w i)=fun w=>iteratedDerivWithin L (fun t=>F t w i) unit v:=
      funext fun w=>VisitGaussianFixedOrbitVectorOrder.coordinate (fun t=>F t w) (hdiff w) L v hv i
    simp_rw [congrFun e]
    have hG:=hg v hv z hz
    have HH:=VisitGaussianActualHorizontalSlice.order (VisitGaussianActualOriginalMoment.actual ι)
      hk ha hr hr1 hsm hU hsc hLip x₀ hmode p L L (by omega) le_rfl (by omega) v hv i
      hα hα' hs hs1.le hG.2.2.2.2.2.2.1 hG.2.2.2.2.2.2.2.1 ht A hA0 H x hc Ψ hΨ
    refine ⟨HH.1, HH.2.trans ?_⟩
    calc
      _=((L.factorial:ℝ)*(8*(L:ℝ))^L)^2*(L:ℝ)*((Fintype.card ι:ℝ)*(G L)^(66*L)):=by ring
      _≤(G L)^(3*L)*((Fintype.card ι:ℝ)*(G L)^(66*L)):=
        mul_le_mul_of_nonneg_right (VisitGaussianLocalNumeric.horizontal (by omega) le_rfl)
          (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans (G_floor L).2.1) _))
      _=(Fintype.card ι:ℝ)*(G L)^(69*L):=by rw [show 69*L=3*L+66*L by omega,pow_add];ring
  have hDG:(Fintype.card ι:ℝ)≤(G L)^L:=hDim.trans (pow_le_pow_left₀ (by norm_num) (by linarith only [(G_floor L).1]) _)
  refine ⟨memLp_piLp_iff.mpr (fun i=>(hComp i).1),(vector_price Γ D _ hComp).trans ?_⟩
  calc
    _≤(Fintype.card ι:ℝ)*((G L)^L*(G L)^(69*L)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDG (pow_nonneg (zero_le_one.trans (G_floor L).2.1) _)) (by positivity)
    _=(Fintype.card ι:ℝ)*(G L)^(70*L):=by rw [←pow_add,show L+69*L=70*L by omega]

end
end ColdStartV13.VisitGaussianScheduledHorizontalVectorOrder
#print axioms ColdStartV13.VisitGaussianScheduledHorizontalVectorOrder.dimension
#print axioms ColdStartV13.VisitGaussianScheduledHorizontalVectorOrder.actual
