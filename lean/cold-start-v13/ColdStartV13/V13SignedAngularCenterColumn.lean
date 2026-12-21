import ColdStartV13.V13SignedAngularCanonicalInverse
import ColdStartV13.V13SignedAngularTapeInput
import ColdStartV13.GainCenterField

/-! Lift the literal signed angular observation to (external center, two
transported noises), invert its full Jacobian, and identify the center
column of the true force Jacobian in the transported coordinates. -/

open Set Filter MeasureTheory
open scoped Topology
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowGainKernel ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.RegSpaceGainAffineBudget
open ColdStartV13.SignedAngularOrderedLift ColdStartV13.SignedAngularCanonicalInverse
open ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularChart ColdStartV13.SignedAngularJointSeeds
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.GibbsCurvature
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian ColdStartV13.V13GainPhysicalSolution
open ColdStartV13.V13GainPhysicalRows
open ColdStartV13.CurvatureBridge ColdStartV13.GainPath ColdStartV13.GainCenterField
open ColdStartV13.ForceMixing ColdStartV13.GaussianConvolution
open ColdStartV13.GainActualForwardClock
namespace ColdStartV13.SignedAngularCenterColumn
noncomputable section

section Algebra
variable {E W:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The center block of the augmented flow is exactly identity. Thus the
noise invertibility already proved along real prefixes suffices; no
assumed invertibility of the larger Jacobian is necessary. -/
theorem triangular_invertible (O:E×W→W) (p:E×W) (hO:DifferentiableAt ℝ O p)
    (hN:Function.Bijective (fderiv ℝ (fun w=>O (p.1,w)) p.2)) :
    (fderiv ℝ (fun q:E×W=>(q.1,O q)) p).IsInvertible := by
  let L:=fderiv ℝ O p
  let A:=(ContinuousLinearMap.fst ℝ E W).prod L
  have hh : fderiv ℝ (fun q:E×W=>(q.1,O q)) p=A :=
    ((ContinuousLinearMap.fst ℝ E W).hasFDerivAt.prodMk hO.hasFDerivAt).fderiv
  rw [hh]
  have hz : HasFDerivAt (fun w=>O (p.1,w)) (L.comp (ContinuousLinearMap.inr ℝ E W)) p.2 :=
    hO.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  rw [hz.fderiv] at hN
  have hinj : Function.Injective A := by
    intro v w h
    change (v.1,L v)=(w.1,L w) at h
    have he:=Prod.mk.inj h |>.1
    have hv:=Prod.mk.inj h |>.2
    have hzw : L (0,v.2)=L (0,w.2) := by
      have h₁ : (v.1,(0:W))+(0,v.2)=v := by simp
      have h₂ : (v.1,(0:W))+(0,w.2)=w := by simp [he]
      apply add_left_cancel (a:=L (v.1,(0:W)))
      rw [←map_add,←map_add,h₁,h₂]; exact hv
    exact Prod.ext he (hN.1 hzw)
  have hsur : Function.Surjective A:=(LinearMap.injective_iff_surjective (f:=A.toLinearMap)).mp hinj
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hinj,hsur⟩).toContinuousLinearEquiv,rfl⟩
end Algebra

section Actual
variable {ι:Type} [Fintype ι]
local notation "E" => V ι
local notation "W" => E × E
local notation "X" => E × (E × E)
local notation "T" => GainInput (J:=Bool) (ι:=ι)
local notation "Path" => C(UnitInterval,E)

def packL : X →L[ℝ] T :=
  LinearMap.toContinuousLinearMap
    { toFun:=fun p:X=>packed p.1 p.2.1 p.2.2
      map_add':=by
        intro p q; apply PiLp.ext; rintro ⟨j,i⟩
        cases j with | none=>rfl | some b=>cases b <;> rfl
      map_smul':=by
        intro s p; apply PiLp.ext; rintro ⟨j,i⟩
        cases j with | none=>rfl | some b=>cases b <;> rfl }

def observe (r t θ:ℝ) (Q:X→Path) (u:UnitInterval) (p:X) : W :=
  obs r t θ p.2.1 p.2.2 (Q p) u

def lifted (r t θ:ℝ) (Q:X→Path) (u:UnitInterval) (p:X) : X :=
  (p.1,observe r t θ Q u p)

theorem observe_smooth {r t θ:ℝ} {Q:X→Path} {p:X} {n:ℕ}
    (hQ:ContDiffAt ℝ n Q p) (u:UnitInterval) : ContDiffAt ℝ n (observe r t θ Q u) p := by
  let V: Path →L[ℝ] E := ContinuousMap.evalCLM ℝ u
  have h (j:Bool) : ContDiffAt ℝ n (fun q:X=>prefixCLM (slope t θ j) (slope_integrable t θ j) (Q q) u) p :=
    (V.comp (prefixCLM (slope t θ j) (slope_integrable t θ j))).contDiff.contDiffAt.comp p hQ
  exact ((contDiffAt_fst.comp p contDiffAt_snd).sub ((h false).const_smul r)).prodMk
    ((contDiffAt_snd.comp p contDiffAt_snd).sub ((h true).const_smul r))

/-- The actual readout, transported with the *canonical* inverse of the
full prefix Jacobian and tested on the initial center insertion, equals
the radius times the true posterior Hessian, including signed gain. -/
theorem physical_center_column {U:E→ℝ} {κ a r t θ:ℝ} (n:ℕ)
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hd:t^2+θ^2<1)
    (Y Q:X→Path) (hQC:∀p,ContDiffAt ℝ (n+1:ℕ) Q p)
    (hY:∀p,Y p=affine r t θ (packed p.1 p.2.1 p.2.2)+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u))
    (u:UnitInterval) (p:X) :
    let P:=lifted r t θ Q u
    let J:=fun q=>(fderiv ℝ P q).inverse
    let B:=fderiv ℝ (fun q=>Q q u) p
    let H:=fderiv ℝ (posteriorForce (scaledPotential U a) (width r t θ u)) (Y p u)
    (fderiv ℝ P p).IsInvertible ∧ ContDiffAt ℝ n J p ∧
      B.comp ((J p).comp (ContinuousLinearMap.inl ℝ E W))=r • H := by
  intro P J B H
  have hdP : ContDiffAt ℝ (n+1:ℕ) P p :=
    contDiffAt_fst.prodMk (observe_smooth (hQC p) u)
  have hO:=observe_smooth (r:=r) (t:=t) (θ:=θ) (hQC p) u
  have hb:=((ordered_noise_inverse hk ha hr hr1 hU hsc hLip x₀ hmode hd p.1
    (fun z=>Y (p.1,z)) (fun z=>Q (p.1,z)) (fun z=>hY (p.1,z)) (fun z=>hQ (p.1,z)) u).2 p.2).2
  have hi : (fderiv ℝ P p).IsInvertible :=
    triangular_invertible (observe r t θ Q u) p (hO.differentiableAt (by exact_mod_cast Nat.succ_ne_zero n)) hb
  refine ⟨hi,hi.contDiffAt_map_inverse.comp p (hdP.fderiv_right (by norm_num)),?_⟩
  let G : Gain := (orderedGain t θ false u,orderedGain t θ true u)
  let D : X→L[ℝ]E := (r • ContinuousLinearMap.fst ℝ E W) +
    ((ColdStartV13.GainFieldLipschitz.centerLinear r G).comp (ContinuousLinearMap.snd ℝ E W))
  have hre (q:X) : Y q u=D (P q) := by
    rw [center_of_obs r t θ q.1 q.2.1 q.2.2 (Y q) (Q q) (hY q) u]
    change r • q.1 + r • (G.1 • (observe r t θ Q u q).1 + G.2 • (observe r t θ Q u q).2) =
      r • q.1 + ((r*G.1) • (observe r t θ Q u q).1 + (r*G.2) • (observe r t θ Q u q).2)
    simp only [smul_add,smul_smul]
  have hd : DifferentiableAt ℝ (posteriorForce (scaledPotential U a) (width r t θ u)) (Y p u) := by
    have hInt:=scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk))
      hsc hU.continuous x₀ hmode)
    let F:=scaledPotential U a
    let hpos:0<width r t θ u:=(width_bounds hr hr1 hd u).1.trans_le (width_bounds hr hr1 hd u).2.1
    have hF : ContDiff ℝ 1 F := by
      have hh : ContDiff ℝ 1 (Real.sqrt a • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) :=
        ContinuousLinearMap.contDiff _
      exact hU.comp hh
    let a₀:NNReal:=⟨a,ha.le⟩
    have hFL := ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient
      (hU.differentiable (by norm_num)) hLip a₀
    rw [←show meanForce (gibbs F) F (width r t θ u)=posteriorForce F (width r t θ u) from
      funext (meanForce_eq_gradient_smoothed hF hFL hInt hpos)]
    exact (ColdStartV13.ObservationDerivatives.meanForce_hasFDerivAt hF hFL hInt hpos _).differentiableAt
  have hDP := hdP.differentiableAt (by exact_mod_cast Nat.succ_ne_zero n)
  have hDY : HasFDerivAt (fun q=>Y q u) (D.comp (fderiv ℝ P p)) p := by
    rw [show (fun q=>Y q u)= D ∘ P from funext hre]
    exact D.hasFDerivAt.comp p hDP.hasFDerivAt
  have hB : B=H.comp (D.comp (fderiv ℝ P p)) := by
    change fderiv ℝ (fun q=>Q q u) p=_
    rw [show (fun q=>Q q u)=(posteriorForce (scaledPotential U a) (width r t θ u)) ∘ (fun q=>Y q u)
      from funext (fun q=>hQ q u)]
    exact (hd.hasFDerivAt.comp p hDY).fderiv
  rw [hB]
  apply ContinuousLinearMap.ext
  intro z
  change H (D (fderiv ℝ P p ((fderiv ℝ P p).inverse (z,0)))) = r • H z
  rw [hi.self_apply_inverse]
  simp [D,ColdStartV13.GainFieldLipschitz.centerLinear]
/-- For every derivative order the physical smoothness input in
`physical_center_column` is discharged by the literal signed Volterra
solution. All prefixes and both signs use the same selected family. -/
theorem original_center_column {U:E→ℝ} {κ a r t ψ:ℝ} (n:ℕ)
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hsmall:a*3≤1/8)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) :
    ∃ Y Q : ℝ×X→Path, ∀ z,t^2+(signedAngle ψ z)^2<1 →
      let θ:=signedAngle ψ z
      (∀ q:X,Y (z,q)=affine r t θ (packed q.1 q.2.1 q.2.2)+orderedOp r t θ (Q (z,q)) ∧
        ∀u,Q (z,q) u=posteriorForce (scaledPotential U a) (width r t θ u) (Y (z,q) u)) ∧
      ∀ u:UnitInterval,∀ p:X,
        let P:=lifted r t θ (fun q=>Q (z,q)) u
        let J:=fun q=>(fderiv ℝ P q).inverse
        let B:=fderiv ℝ (fun q=>Q (z,q) u) p
        let H:=fderiv ℝ (posteriorForce (scaledPotential U a) (width r t θ u)) (Y (z,p) u)
        (fderiv ℝ P p).IsInvertible ∧ ContDiffAt ℝ n J p ∧
          B.comp ((J p).comp (ContinuousLinearMap.inl ℝ E W))=r • H := by
  let a₀:NNReal:=⟨a,ha.le⟩
  let F:=scaledPotential U a
  have hF : ContDiff ℝ 1 F := by
      have hh : ContDiff ℝ 1 (Real.sqrt a • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) :=
        ContinuousLinearMap.contDiff _
      exact hU.comp hh
  have hGrad:=ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient
    (hU.differentiable (by norm_num)) hLip a₀
  have hInt:=scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk))
    hsc hU.continuous x₀ hmode)
  have heq {b:ℝ} (hb:0<b) (y:E) : meanForce (gibbs F) F b y=posteriorForce F b y :=
    meanForce_eq_gradient_smoothed hF hGrad hInt hb y
  have hG:ContDiffOn ℝ (n+1:ℕ) (Function.uncurry (posteriorForce F)) (Ioi (0:ℝ) ×ˢ (univ:Set E)) :=
    (actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode (n+1)).congr
      (fun y hy=>(heq hy.1 y.2).symm)
  have hForce (q:ℝ) (hq:0<q) (hqr:q≤r) : LipschitzWith a₀ (posteriorForce F q) := by
    rw [←funext (heq hq)]
    exact actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hqr.trans hr1)
  obtain ⟨Y,Q,hR,hE⟩:=actual_joint_paths (a:=a₀) (F:=F) (ψ:=ψ) (t:=t)
    (n+1) (Nat.succ_ne_zero _) hr hr1 hsmall hG hForce
  let f:=fun p:ℝ×X=>(p.1,packL p.2)
  refine ⟨Y ∘ f,Q ∘ f,?_⟩
  intro z hz θ
  let Ys:=fun q:X=>Y (z,packL q)
  let Qs:=fun q:X=>Q (z,packL q)
  have hYs(q:X):Ys q=affine r t θ (packed q.1 q.2.1 q.2.2)+orderedOp r t θ (Qs q):=(hE (z,packL q) hz).1
  have hQs(q:X)(u:UnitInterval):Qs q u=posteriorForce F (width r t θ u) (Ys q u):=(hE (z,packL q) hz).2 u
  have hreg(q:X):ContDiffAt ℝ (n+1:ℕ) Qs q:=
    by
    let L : X→L[ℝ]T := packL
    have hc : ContDiffAt ℝ (n+1:ℕ) L q := L.contDiff.contDiffAt
    exact ((hR (z,L q) hz).2).comp q (contDiffAt_const.prodMk hc)
  exact ⟨fun q=>⟨hYs q,hQs q⟩,fun u p=>
    physical_center_column n hk ha hr hr1 hU hsc hLip x₀ hmode hz Ys Qs hreg hYs hQs u p⟩

end Actual
end
end ColdStartV13.SignedAngularCenterColumn
#print axioms ColdStartV13.SignedAngularCenterColumn.triangular_invertible
#print axioms ColdStartV13.SignedAngularCenterColumn.physical_center_column
#print axioms ColdStartV13.SignedAngularCenterColumn.original_center_column

