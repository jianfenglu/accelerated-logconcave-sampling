import ColdStartV13.VisitInitialDivergenceTower
import ColdStartV13.V13SignedAngularWickPullback
import ColdStartV13.VisitInitialFirstJetPrice
namespace ColdStartV13.VisitInitialSecondJet
open Set Filter MeasureTheory ProbabilityTheory Finset InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.VisitInitialMovingDivergence
open ColdStartV13.VisitInitialObservationPotential ColdStartV13.VisitInitialDivergenceTower
open ColdStartV13.VisitInitialLieForce ColdStartV13.GibbsCurvature ColdStartV13.GainActualForwardClock
open ColdStartV13.CurvatureBridge ColdStartV13.ForceMixing ColdStartV13.SignedAngularWickPullback
open ColdStartV13.RegSpaceForceIdentity
open scoped ContDiff Topology Laplacian NNReal
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "P" => ℝ×E
open private ColdStartV13.VisitInitialDivergenceTower.kernel_eq ColdStartV13.VisitInitialDivergenceTower.kernel_smooth ColdStartV13.VisitInitialDivergenceTower.domain_open from ColdStartV13.VisitInitialDivergenceTower

private theorem kern0 {f:ℝ→E→E} (X w η:E) (k i:ι)
    (hf:ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E))) :
    fderiv ℝ (kernel f X k i) (0,w) (1,η) =
      (fderiv ℝ (fderiv ℝ (f 1)) X w (basisDir i)) k / 4 := by
  let p:P := (0,w)
  let q:P := (1,X)
  have hD : p∈domain := by norm_num [p,domain]
  have hO : IsOpen (Ioi (0:ℝ) ×ˢ (univ:Set E)) := isOpen_Ioi.prod isOpen_univ
  have hq : q∈Ioi (0:ℝ) ×ˢ (univ:Set E) := ⟨by norm_num [q],trivial⟩
  have hF := hf.contDiffAt (hO.mem_nhds hq)
  let H := fun z:P=> fderiv ℝ (Function.uncurry f) z (0,basisDir i)
  let L := EuclideanSpace.proj (𝕜:=ℝ) k
  have hH : DifferentiableAt ℝ H q :=
    (hF.fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero |>.clm_apply (differentiableAt_const _)
  let c := fun t:ℝ => (t,w+t • η)
  have hc₀ : c 0=p := by simp [c,p]
  have hc : HasDerivAt c (1,η) 0 :=
    (hasDerivAt_id 0).prodMk (by simpa using ((hasDerivAt_id (0:ℝ)).smul_const η).const_add w)
  have hg : HasDerivAt (fun t:ℝ=>t/2) (1/2:ℝ) 0 := (hasDerivAt_id _).div_const 2
  have hs : HasDerivAt (fun t:ℝ=>Real.sqrt (1-(t/2)^2)) 0 0 := by
    convert ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hg.pow 2)).sqrt (by norm_num) using 1
    norm_num
  have hw : HasDerivAt (fun t:ℝ=>w+t • η) η 0 := by simpa using ((hasDerivAt_id (0:ℝ)).smul_const η).const_add w
  have hy : HasDerivAt (fun t:ℝ=>X+(t/2) • (w+t • η)) ((1/2:ℝ) • w) 0 := by
    simpa using (hg.smul hw).const_add X
  have hpars : HasDerivAt (fun t=>pars X (c t)) (0,(1/2:ℝ) • w) 0 := hs.prodMk hy
  have hpars₀ : pars X (c 0)=q := by simp [pars,c,q]
  have hH' : HasFDerivAt H (fderiv ℝ H q) (pars X (c 0)) := hpars₀ ▸ hH.hasFDerivAt
  have htest := ((L.hasFDerivAt.comp_hasDerivAt 0 (hH'.comp_hasDerivAt 0 hpars))).div_const 2
  have hK := (ColdStartV13.VisitInitialDivergenceTower.kernel_smooth X k i hf).contDiffAt
    (ColdStartV13.VisitInitialDivergenceTower.domain_open.mem_nhds hD)
  have hK' : HasFDerivAt (kernel f X k i) (fderiv ℝ (kernel f X k i) p) (c 0) := hc₀ ▸ (hK.differentiableAt (by simp)).hasFDerivAt
  have h₀ : (kernel f X k i ∘ c) =ᶠ[𝓝 0] fun t=> L (H (pars X (c t)))/2 := by
    have ht : ContinuousAt (fun t=>pars X (c t)) 0 := hpars.continuousAt
    have q₀ : pars X (c 0)∈Ioi (0:ℝ) ×ˢ (univ:Set E) := hpars₀ ▸ hq
    filter_upwards [ht (hO.mem_nhds q₀)] with t ht₀
    exact ColdStartV13.VisitInitialDivergenceTower.kernel_eq X k i
      ((hf.contDiffAt (hO.mem_nhds ht₀)).differentiableAt (by simp))
  have he := (hK'.comp_hasDerivAt 0 hc).unique (htest.congr_of_eventuallyEq h₀)
  change fderiv ℝ (kernel f X k i) p (1,η) = _
  rw [he]
  let e := basisDir i
  have hslice {z:E} : H (1,z) = fderiv ℝ (f 1) z e := by
    have h := (hf.contDiffAt (hO.mem_nhds (show ((1:ℝ),z)∈_ from ⟨by norm_num,trivial⟩))).differentiableAt (by simp)
    have hc' : HasFDerivAt (fun t:E=>((1:ℝ),t)) (ContinuousLinearMap.inr ℝ ℝ E) z :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    exact (congrArg (fun B:E→L[ℝ]E=>B e) (h.hasFDerivAt.comp z hc').fderiv).symm
  have hd₁ : HasFDerivAt (fun z:E=>H (1,z)) ((fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ ℝ E)) X :=
    hH.hasFDerivAt.comp X ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  have hsp : ContDiffAt ℝ ∞ (f 1) X := hF.comp X (contDiffAt_const.prodMk contDiffAt_id)
  have hd₂ := (ContinuousLinearMap.apply ℝ E e).hasFDerivAt.comp X
    ((hsp.fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  rw [show (fun z:E=>H (1,z))=(fun z:E=>fderiv ℝ (f 1) z e) from funext fun _=>hslice] at hd₁
  have hd₃ := congrArg (fun A:E→L[ℝ]E=> L (A ((1/2:ℝ) • w))) (hd₁.unique hd₂)
  change L (fderiv ℝ H q (0,(1/2:ℝ) • w)) = L (fderiv ℝ (fderiv ℝ (f 1)) X ((1/2:ℝ) • w) e) at hd₃
  rw [hd₃,map_smul]
  change (1/2:ℝ)*((fderiv ℝ (fderiv ℝ (f 1)) X w e) k)/2 = _
  ring

open private ColdStartV13.VisitInitialDivergenceTower.advance_smooth from ColdStartV13.VisitInitialDivergenceTower

private theorem di_slice {P₀:P→ℝ} {w:E} (h:DifferentiableAt ℝ P₀ (0,w)) (i:ι) :
    di i P₀ (0,w)=partialD i (fun z:E=>P₀ (0,z)) w := by
  have hf : HasFDerivAt (fun z:E=>((0:ℝ),z)) (ContinuousLinearMap.inr ℝ ℝ E) w :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  exact (congrArg (fun A:E→L[ℝ]ℝ=>A (basisDir i)) (h.hasFDerivAt.comp w hf).fderiv).symm

set_option maxHeartbeats 900000 in
/-- The second material jet on the true starting tape is a centered
quadratic Gaussian chaos, not the much larger uncentered fourth moment. -/
theorem actual_zero_second_jet {U:E→ℝ} {κ:ℝ} {a:ℝ≥0}
    (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (X w:E) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let D := fderiv ℝ (fderiv ℝ (f 1)) X
    jet f X 2 (0,w) = (1/4:ℝ) • (D w w-∑ i,D (basisDir i) (basisDir i)) := by
  intro F f D
  let b := drift F X
  have hZ := scaled_integrable (show 0<(a:ℝ) from ha)
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hC : ContDiff ℝ 1 F := hU.comp (show ContDiff ℝ 1 (fun t:E=>Real.sqrt (a:ℝ) • t) by fun_prop)
  have hL := GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a
  have hdom (z:E) : ((0:ℝ),z)∈domain := by norm_num [domain]
  have hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)) :=
    contDiffOn_infty.2 (fun m=>actual_meanForce_joint_smooth hk (show 0<(a:ℝ) from ha) hU hsc hLip x₀ hmode m)
  have hb : ContDiffOn ℝ ∞ b domain := by
    apply contDiffOn_infty.2
    intro m p hp
    exact (actual_drift_smooth hk ha hU hsc hLip x₀ hmode X p hp m).contDiffWithinAt
  have hs (j:ι) : di j (VisitInitialObservationPotential.potential F X) (0,w) = w j := by
    simpa using actual_score_coord hC hL hZ X (0,w) (hdom w) j
  ext k
  let T := EuclideanSpace.proj (𝕜:=ℝ) k
  let R := advance b (kernel f X k) 1
  have hR (i:ι) : ContDiffOn ℝ ∞ (R i) domain :=
    ColdStartV13.VisitInitialDivergenceTower.advance_smooth b _ hb
      (fun j=>ColdStartV13.VisitInitialDivergenceTower.kernel_smooth X k j hf) 1 i
  have h₁ (i j:ι) (z:E) : di j (fun p=>b p i) (0,z)=0 := by
    have hh := (EuclideanSpace.proj (𝕜:=ℝ) i).differentiableAt.comp (0,z)
      ((hb.contDiffAt (ColdStartV13.VisitInitialDivergenceTower.domain_open.mem_nhds (hdom z))).differentiableAt (by simp))
    change DifferentiableAt ℝ (fun p=>b p i) (0,z) at hh
    rw [di_slice hh]
    have he : (fun t:E=>b (0,t) i) = fun _=>b (0,z) i := by
      funext t; simp [b,drift,raw]
    rw [he]; simp [partialD]
  have hrow (i:ι) (z:E) : R i (0,z) = T (D z (basisDir i))/4 := by
    change mat b (kernel f X k i) (0,z) - ∑ j, _ = _
    simp_rw [h₁]
    simp only [zero_mul,Finset.sum_const_zero,sub_zero]
    exact kern0 X z (b (0,z)) k i hf
  have hdi (i:ι) : di i (R i) (0,w)=T (D (basisDir i) (basisDir i))/4 := by
    let e := basisDir i
    have hh := ((hR i).contDiffAt (ColdStartV13.VisitInitialDivergenceTower.domain_open.mem_nhds (hdom w))).differentiableAt (by simp)
    rw [di_slice hh,show (fun z:E=> R i (0,z))=(fun z=>T (D z e)/4) from funext (hrow i)]
    let A := T.comp ((ContinuousLinearMap.apply ℝ E e).comp D)
    change fderiv ℝ (fun z=>A z/4) w e=A e/4
    let C := (1/4:ℝ) • A
    have heq : (fun z=> A z/4)=⇑C := by funext z; change A z/4=1/4*A z; ring
    rw [heq,C.hasFDerivAt.fderiv]
    change 1/4*A e=A e/4
    ring
  have he := actual_jet_divergence_tower hk ha hU hsc hLip x₀ hmode X k 1 (0,w) (hdom w)
  change jet f X 2 (0,w) k=adj (fun i=>di i (VisitInitialObservationPotential.potential F X)) R (0,w) at he
  rw [he]
  simp only [adj,hs,hdi,hrow,Finset.sum_sub_distrib,←Finset.sum_div,←mul_div_assoc]
  let A := T.comp (D w)
  have hd : w=∑ i,w i • basisDir i := by simpa [basisDir,EuclideanSpace.basisFun_apply] using ((EuclideanSpace.basisFun ι ℝ).sum_repr w).symm
  have h₃ : (∑ i,w i*T (D w (basisDir i)))=T (D w w) := by
    change (∑ i,w i*A (basisDir i))=A w
    conv_rhs => rw [hd,map_sum]
    simp
  rw [h₃,←map_sum]
  change T (D w w)/4 - T (∑ i,D (basisDir i) (basisDir i))/4 =
    (1/4:ℝ)*(T (D w w) - T (∑ i,D (basisDir i) (basisDir i)))
  ring

open private ColdStartV13.SignedAngularWickPullback.quadratic_memLp from ColdStartV13.V13SignedAngularWickPullback
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce

/-- A dimension-sharp second, not first, material-jet price at the
physical initial Gaussian anchor. No loss of a second dimension and no
dependence on the value of the score at the frozen external center. -/
theorem actual_zero_second_jet_price {U:E→ℝ} {κ:ℝ} {a:ℝ≥0}
    (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (X:E) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let J := fun w:E=>jet f X 2 (0,w)
    MemLp J 2 (stdGaussian E) ∧ (∫ w,‖J w‖^2 ∂stdGaussian E)≤8*(a:ℝ)^2*(Fintype.card ι:ℝ) := by
  intro F f J
  let D := fderiv ℝ (fderiv ℝ (f 1)) X
  let t := ∑ i,D (basisDir i) (basisDir i)
  let B := fun k:ι=>tested D (basisDir k)
  let r := fun k:ι=>∑ i,B k (basisDir i) (basisDir i)
  let φ := fun (k:ι) (w:E)=>(B k w w-r k)^2
  have hD (k:ι) (x y:E) : B k x y = D x y k := by
    change inner ℝ (basisDir k) (D x y)=_
    simp [basisDir,EuclideanSpace.inner_single_left]
  have ht (k:ι) : r k=t k := by
    simp only [r,hD,t]
    exact (map_sum (EuclideanSpace.proj (𝕜:=ℝ) k) _ _).symm
  have hJ (w:E) : J w=(1/4:ℝ) • (D w w-t) := actual_zero_second_jet hk ha hU hsc hLip x₀ hmode X w
  have hI (k:ι) : Integrable (φ k) (stdGaussian E) :=
    ((ColdStartV13.SignedAngularWickPullback.quadratic_memLp (B k)).sub
      (memLp_const (r k))).integrable_sq
  have hj (w:E) : ‖J w‖^2=(1/16:ℝ)*(∑ k,φ k w) := by
    rw [hJ,norm_smul,mul_pow,EuclideanSpace.real_norm_sq_eq]
    simp only [φ,hD,ht]
    norm_num
  have hJI : Integrable (fun w=>‖J w‖^2) (stdGaussian E) :=
    ((integrable_finsetSum univ (fun k _=>hI k)).const_mul (1/16:ℝ)).congr (ae_of_all _ (fun w=>(hj w).symm))
  have hJC : Continuous J := by
    rw [show J=(fun w=>(1/4:ℝ) • (D w w-t)) from funext hJ]
    exact (continuous_const (y:=(1/4:ℝ))).smul ((D.continuous.clm_apply continuous_id).sub (continuous_const (y:=t)))
  have hd := hU.differentiable one_ne_zero
  have hC : ContDiff ℝ 1 F := hU.comp (show ContDiff ℝ 1 (fun z:E=>Real.sqrt (a:ℝ) • z) by fun_prop)
  have hZ := scaled_integrable (show 0<(a:ℝ) from ha)
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hcv : ConvexOn ℝ univ F := strongConvexOn_zero.mp
    ((ColdStartV13.V13PosteriorForce.scaled_strongConvexOn (show (0:ℝ)≤a from a.coe_nonneg) hsc).mono (by positivity))
  have hL := ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz hd a hLip
  have hG := GainFieldLipschitz.lipschitz_scaled_gradient hd hLip a
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hZ
  have hforce : f 1=posteriorForce F 1 := funext fun y => meanForce_eq_gradient_smoothed hC hG hZ zero_lt_one y
  have hb (k:ι) : frob (B k) ≤ (8*(a:ℝ))^2 := by
    dsimp only [B,D]
    rw [hforce]
    simpa [tested,basisDir,EuclideanSpace.single] using
      tested_hessian_frob F ha hC hcv hL hZ (s:=1) zero_lt_one X (basisDir k)
  have hrow (k:ι) : (∫ w,φ k w ∂stdGaussian E)≤ 2*(8*(a:ℝ))^2 :=
    (wick_hs (B k)).trans (mul_le_mul_of_nonneg_left (hb k) (by norm_num))
  refine ⟨(memLp_two_iff_integrable_sq_norm hJC.aestronglyMeasurable).2 hJI,?_⟩
  simp_rw [hj]
  rw [integral_const_mul, integral_finsetSum univ (fun k _=>hI k)]
  have hsum := sum_le_sum (s:=univ) (fun k _ => hrow k)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  linarith only [hsum]

end
end ColdStartV13.VisitInitialSecondJet
