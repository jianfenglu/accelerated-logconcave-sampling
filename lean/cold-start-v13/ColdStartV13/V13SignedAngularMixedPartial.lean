import ColdStartV13.V13SignedAngularJointSeeds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open Function Set Filter
open scoped ContDiff Topology
namespace ColdStartV13.SignedAngularMixedPartial
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
def zj : ℕ → (ℝ×X→E) → ℝ×X→E
  | 0,f=>f
  | k+1,f=>fun p=>fderiv ℝ (zj k f) p ((1:ℝ),(0:X))

theorem joint_zj_smooth (k l:ℕ) {f:ℝ×X→E} {p:ℝ×X}
    (hf:ContDiffAt ℝ (k+l:ℕ) f p) : ContDiffAt ℝ l (zj k f) p := by
  induction k generalizing l with
  | zero => simpa [zj] using hf
  | succ k ih =>
    have h: ContDiffAt ℝ (l+1:ℕ) (zj k f) p := ih (l+1) (by rw [show k+(l+1)=k.succ+l by omega];exact hf)
    exact (h.fderiv_right (m:=(l:ℕ∞ω)) (by norm_cast)).clm_apply contDiffAt_const

theorem zj_slice (k:ℕ) {f:ℝ×X→E} {p:ℝ×X} (hf:ContDiffAt ℝ k f p) :
    iteratedDeriv k (fun z=>f (z,p.2)) p.1=zj k f p := by
  induction k generalizing p with
  | zero=>rfl
  | succ k ih=>
    have h₀:ContDiffAt ℝ k f p:=hf.of_le (by exact_mod_cast Nat.le_succ k)
    have h₁:ContDiffAt ℝ 1 (zj k f) p:=joint_zj_smooth k 1 hf
    have he : (iteratedDeriv k (fun z=>f (z,p.2))) =ᶠ[𝓝 p.1] fun w=>zj k f (w,p.2):=by
      have hmap:ContinuousAt (fun w:ℝ=>(w,p.2)) p.1 := continuousAt_id.prodMk continuousAt_const
      have hp:∀ᶠ (w:ℝ) in 𝓝 p.1,ContDiffAt ℝ k f (w,p.2):=hmap.eventually (h₀.eventually (by simp))
      exact hp.mono (fun w h=>ih (p:=(w,p.2)) h)
    rw [iteratedDeriv_succ,he.deriv_eq]
    have hs:HasDerivAt (fun w:ℝ=>(w,p.2)) ((1:ℝ),(0:X)) p.1:=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((h₁.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt p.1 hs).deriv

/-- Literal mixed derivatives: k angular derivatives leave l genuine
Fréchet derivatives in all seed blocks. No measurability of derivatives
is assumed. -/
theorem slice_mixed (k l:ℕ) {f:ℝ×X→E} {z:ℝ} {x:X}
    (hf:ContDiffAt ℝ (k+l:ℕ) f (z,x)):
    ContDiffAt ℝ l (fun q:X=>iteratedDeriv k (fun w=>f (w,q)) z) x := by
  let M:=fun q:X=>(z,q)
  have hm:ContDiff ℝ l M:=contDiff_const.prodMk contDiff_id
  have hJ:ContDiffAt ℝ l (fun q:X=>zj k f (z,q)) x:=(joint_zj_smooth k l hf).comp x hm.contDiffAt
  apply hJ.congr_of_eventuallyEq
  have hh : ContDiffAt ℝ k f (z,x):=hf.of_le (by exact_mod_cast Nat.le_add_right k l)
  have hc:=hm.continuous.continuousAt.eventually (hh.eventually (by simp))
  exact hc.mono fun q h=>zj_slice k (p:=(z,q)) h
end
end ColdStartV13.SignedAngularMixedPartial
#print axioms ColdStartV13.SignedAngularMixedPartial.joint_zj_smooth
#print axioms ColdStartV13.SignedAngularMixedPartial.zj_slice
#print axioms ColdStartV13.SignedAngularMixedPartial.slice_mixed
open Set Filter Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowGainKernel ColdStartV13.ImplicitRowGainNorm
open ColdStartV13.ImplicitRowKernelExact ColdStartV13.ImplicitRowPathOrderTerms
open ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.GainActualForwardClock ColdStartV13.ForceMixing ColdStartV13.CurvatureBridge
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13GainPhysicalSolution
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.SignedAngularChart
open ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.RegSpaceGainAffineBudget
open scoped ContDiff Topology


open ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularMarks
open private ColdStartV13.SignedAngularSource.actual_norm_le from ColdStartV13.V13SignedAngularSource
namespace ColdStartV13.SignedAngularMixedPartial
noncomputable section
variable {ι : Type} [Fintype ι]
local notation "X" => GainInput (J:=Bool) (ι:=ι)
local notation "Path" => C(UnitInterval,V ι)

theorem scheduled_mixed_regularity {U:V ι→ℝ} {κ:ℝ} {A K N:ℕ} (k l:ℕ)
    (hk:1≤κ) (hK:1≤K) (hn:2≤Precision.n A K) (hA:5≤A)
    (hsc:StrongConvexOn Set.univ κ⁻¹ U) (hdU:Differentiable ℝ U)
    (hLip:∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:V ι) (hmode:∀ x,U x₀≤U x)
    {r δ:ℝ} (row:VisitScales.InScope (Precision.q A K) N r δ)
    (p:ℕ) (L v z₀:ℝ) (hL:2≤L) (hv:v∈Set.Icc (0:ℝ) 1) (hz:z₀∈Set.Icc (0:ℝ) 1) :
    let a : NNReal := ⟨Precision.a A K,(Precision.a_pos hK).le⟩
    let R := VisitScales.R (Precision.q A K) (r*δ)
    let t := time p R v
    let F := scaledPotential U a
    let ψ := R^2/L
    ∃ Y Q:ℝ×X→Path,
      (∀ p,t^2+(signedAngle ψ p.1)^2<1 →
        Y p=affine r t (signedAngle ψ p.1) p.2+kernel r t ψ p.1 (Q p) ∧
        ∀u,Q p u=posteriorForce F (width r t (signedAngle ψ p.1) u) (Y p u)) ∧
      ContDiff ℝ l (fun x:X=>iteratedDeriv k (fun z=>Y (z,x)) z₀) ∧
      ContDiff ℝ l (fun x:X=>iteratedDeriv k (fun z=>Q (z,x)) z₀) := by
  intro a R t F ψ
  let n:=k+l+1
  obtain ⟨hq,hq1,_⟩ := VisitScales.schedule_q hK hn
  obtain ⟨hr,hr1,hδ,hcap,_⟩ := row.bounds hq hq1
  obtain ⟨_,hR1,_⟩ := VisitScales.one_step hq hq1 (mul_pos hr (by linarith : 0<δ)) hcap
  have hR : 0<R := VisitScales.R_pos hq (r*δ)
  have hDisk : t^2+(tilt R L z₀)^2<1 := (graded_gain_disk p hR hR1 hL hv hz).1
  have ha : 0<a := Precision.a_pos hK
  have ha' : (0:ℝ)<a := ha
  have hU : ContDiff ℝ 1 U := contDiff_one_iff_fderiv.mpr
    ⟨hdU,(LipschitzWith.of_dist_le_mul (K:=1) (fun x y => by
       simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using hLip x y)).continuous⟩
  have hqC : ContDiff ℝ 1 (fun _ : V ι => Real.sqrt (a:ℝ)) := contDiff_const
  have hiC : ContDiff ℝ 1 (@id (V ι)) := contDiff_id
  have hf : ContDiff ℝ 1 F := hU.comp (hqC.smul hiC)
  have hGrad : LipschitzWith a (gradient F) := ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient hdU hLip a
  have hInt : Integrable (fun z=>Real.exp (-F z)) volume :=
    scaled_integrable ha'
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hdU.continuous x₀ hmode)
  have hEq {q : ℝ} (hq : 0<q) (y : V ι) :
      meanForce (gibbs F) F q y = posteriorForce F q y :=
    meanForce_eq_gradient_smoothed hf hGrad hInt hq y
  have hG : ContDiffOn ℝ n (Function.uncurry (posteriorForce F))
      (Ioi (0:ℝ) ×ˢ (univ : Set (V ι))) :=
    (actual_meanForce_joint_smooth hk ha' hU hsc hLip x₀ hmode n).congr
      (fun y hy => (hEq hy.1 y.2).symm)
  have hForce (q : ℝ) (hq : 0<q) (hqr : q≤r) :
      LipschitzWith a (posteriorForce F q) := by
    rw [← funext (hEq hq)]
    exact actual_meanForce_lipschitz hk ha' hU hsc hLip x₀ hmode q hq (hqr.trans hr1)
  obtain ⟨Y,Q,hReg,hE⟩:=SignedAngularJointSeeds.actual_joint_paths (a:=a) (F:=F) (ψ:=ψ) (t:=t) n (by dsimp [n];omega)
    hr hr1 (manuscript_kernel_small hK hn hA) hG hForce
  refine ⟨Y,Q,hE,contDiff_iff_contDiffAt.mpr (fun x=>slice_mixed k l ?_),
      contDiff_iff_contDiffAt.mpr (fun x=>slice_mixed k l ?_)⟩
  · exact ((hReg (z₀,x) hDisk).1).of_le (by exact_mod_cast Nat.le_succ (k+l))
  · exact ((hReg (z₀,x) hDisk).2).of_le (by exact_mod_cast Nat.le_succ (k+l))

end
end ColdStartV13.SignedAngularMixedPartial
#print axioms ColdStartV13.SignedAngularMixedPartial.scheduled_mixed_regularity
