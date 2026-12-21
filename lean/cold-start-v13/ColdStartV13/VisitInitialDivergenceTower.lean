import ColdStartV13.VisitInitialObservationPotential
import ColdStartV13.VisitInitialStaticFirstJet
namespace ColdStartV13.VisitInitialDivergenceTower
open Set Filter MeasureTheory Finset InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.VisitInitialMovingDivergence
open ColdStartV13.VisitInitialObservationPotential ColdStartV13.VisitInitialStaticFirstJet
open ColdStartV13.VisitInitialLieForce ColdStartV13.GibbsCurvature ColdStartV13.GainActualForwardClock
open ColdStartV13.CurvatureBridge ColdStartV13.ForceMixing
open scoped ContDiff Topology Laplacian NNReal
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "P" => ℝ×E

def domain : Set P := {p | (p.1/2)^2<1}
omit [DecidableEq ι] in
private theorem domain_open : IsOpen (domain (ι:=ι)) :=
  isOpen_lt (by fun_prop) continuous_const

def pars (X:E) (p:P) : P := (Real.sqrt (1-(p.1/2)^2),X+(p.1/2) • p.2)
def kernel (f:ℝ→E→E) (X:E) (k i:ι) (p:P) : ℝ :=
  (fderiv ℝ (f (pars X p).1) (pars X p).2 (basisDir i)) k / 2

def advance (b:P→E) (u:ι→P→ℝ) : ℕ→ι→P→ℝ
  | 0 => u
  | n+1 => commField b (advance b u n)

omit [DecidableEq ι] in
private theorem pars_good (X:E) {p:P} (hp:p∈domain) :
    pars X p ∈ Ioi (0:ℝ) ×ˢ (univ:Set E) :=
  ⟨Real.sqrt_pos.mpr (sub_pos.mpr hp),trivial⟩
omit [DecidableEq ι] in
private theorem pars_smooth (X:E) {p:P} (hp:p∈domain) :
    ContDiffAt ℝ ∞ (pars X) p := by
  have hg : ContDiffAt ℝ ∞ (fun q:P=>1-(q.1/2)^2) p := by fun_prop
  exact (hg.sqrt (sub_pos.mpr hp).ne').prodMk (show ContDiffAt ℝ ∞ (fun q:P=>X+(q.1/2) • q.2) p by fun_prop)

private theorem kernel_eq {f:ℝ→E→E} (X:E) (k i:ι) {p:P}
    (hf:DifferentiableAt ℝ (Function.uncurry f) (pars X p)) :
    kernel f X k i p = ((fderiv ℝ (Function.uncurry f) (pars X p) (0,basisDir i)) k)/2 := by
  have hpair : HasFDerivAt (fun y:E=>((pars X p).1,y))
      (ContinuousLinearMap.inr ℝ ℝ E) (pars X p).2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hc := hf.hasFDerivAt.comp (pars X p).2 hpair
  have he : fderiv ℝ (f (pars X p).1) (pars X p).2 =
      (fderiv ℝ (Function.uncurry f) (pars X p)).comp (ContinuousLinearMap.inr ℝ ℝ E) := hc.fderiv
  simp [kernel,he]

private theorem kernel_smooth {f:ℝ→E→E} (X:E) (k i:ι)
    (hf:ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E))) :
    ContDiffOn ℝ ∞ (kernel f X k i) domain := by
  intro p hp
  have hS : IsOpen (Ioi (0:ℝ) ×ˢ (univ:Set E)) := isOpen_Ioi.prod isOpen_univ
  have hF := hf.contDiffAt (hS.mem_nhds (pars_good X hp))
  have hh : ContDiffAt ℝ ∞ (fun q:P=>fderiv ℝ (Function.uncurry f) (pars X q) (0,basisDir i)) p :=
    (hF.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const |>.comp p (pars_smooth X hp)
  have hc := ((EuclideanSpace.proj k : E→L[ℝ]ℝ).contDiff.contDiffAt.comp p hh).div_const 2
  refine (hc.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [domain_open.mem_nhds hp] with q hq
  exact kernel_eq X k i ((hf.contDiffAt (hS.mem_nhds (pars_good X hq))).differentiableAt (by simp))

private theorem advance_smooth (b:P→E) (u:ι→P→ℝ) (hb:ContDiffOn ℝ ∞ b domain)
    (hu:∀ i,ContDiffOn ℝ ∞ (u i) domain) (n:ℕ) (i:ι) :
    ContDiffOn ℝ ∞ (advance b u n i) domain := by
  induction n generalizing i with
  | zero => exact hu i
  | succ n ih =>
    have hM : ContDiffOn ℝ ∞ (mat b (advance b u n i)) domain :=
      ((ih i).fderiv_of_isOpen domain_open (by simp)).clm_apply (contDiffOn_const.prodMk hb)
    have hc (j:ι) : ContDiffOn ℝ ∞ (fun q=>di j (fun t=>b t i) q * advance b u n j q) domain :=
      ((((EuclideanSpace.proj i : E→L[ℝ]ℝ).contDiff.comp_contDiffOn hb).fderiv_of_isOpen domain_open (by simp)).clm_apply contDiffOn_const).mul (ih j)
    exact hM.sub (ContDiffOn.sum (fun j _ => hc j))

private theorem kernel_trace {f:ℝ→E→E} (X:E) (k:ι) {p:P} (hp:p∈domain)
    (hf:ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E))) :
    let g := p.1/2
    let s := (pars X p).1
    let y := (pars X p).2
    (∑ i, di i (kernel f X k i) p) = g*(Δ (f s) y k)/2 := by
  intro g s y
  let L := EuclideanSpace.proj (𝕜:=ℝ) k
  let b := EuclideanSpace.basisFun ι ℝ
  have hF := hf.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds (pars_good X hp))
  have hspace : ContDiffAt ℝ ∞ (f s) y := hF.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hD : DifferentiableAt ℝ (fderiv ℝ (f s)) y :=
    (hspace.fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero
  have hscalar (i:ι) :
      di i (kernel f X k i) p = g*(iteratedFDeriv ℝ 2 (f s) y ![b i,b i] k)/2 := by
    let e := basisDir i
    have he : b i=e := EuclideanSpace.basisFun_apply ι ℝ i
    let c := fun t:ℝ => p.2+t • e
    have hc : HasDerivAt c e 0 := by simpa [c] using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add p.2
    have hc₀ : c 0=p.2 := by simp [c]
    have hp₀ : (p.1,c 0)=p := by rw [hc₀]
    have hK := (kernel_smooth X k i hf).contDiffAt (domain_open.mem_nhds hp)
    have h1 : HasFDerivAt (kernel f X k i) (fderiv ℝ (kernel f X k i) p) (p.1,c 0) := by
      rw [hp₀]; exact (hK.differentiableAt (by simp)).hasFDerivAt
    have h13 := h1.comp_hasDerivAt 0 ((hasDerivAt_const 0 p.1).prodMk hc)
    let A := fun z:E=> fderiv ℝ (f s) z e
    let B := (ContinuousLinearMap.apply ℝ E e).comp (fderiv ℝ (fderiv ℝ (f s)) y)
    have h2 : HasFDerivAt A B (X+g • c 0) := by
      rw [hc₀]; exact (ContinuousLinearMap.apply ℝ E e).hasFDerivAt.comp y hD.hasFDerivAt
    have h23 := (L.hasFDerivAt.comp_hasDerivAt 0 (h2.comp_hasDerivAt 0 ((hc.const_smul g).const_add X))).div_const 2
    have h := h13.unique h23
    change di i (kernel f X k i) p = L (B (g • e))/2 at h
    rw [h,map_smul,map_smul,he,iteratedFDeriv_two_apply]
    rfl
  simp_rw [hscalar]
  simp only [←Finset.sum_div,←Finset.mul_sum]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  have he (t : ι→E) : (∑ i,t i k)=(∑ i,t i) k := (map_sum L t univ).symm
  rw [he]

private theorem kernel_score (f:ℝ→E→E) (X:E) (k:ι) (p:P) (z:E) :
    (∑ i,z i * kernel f X k i p) =
        ((fderiv ℝ (f (pars X p).1) (pars X p).2) z) k / 2 := by
  let A := (EuclideanSpace.proj (𝕜:=ℝ) k).comp (fderiv ℝ (f (pars X p).1) (pars X p).2)
  let b := EuclideanSpace.basisFun ι ℝ
  have he : z=∑ i,z i • basisDir i := by
    simpa [basisDir,b,EuclideanSpace.basisFun_apply] using (b.sum_repr z).symm
  change (∑ i,z i * (A (basisDir i)/2)) = A z/2
  conv_rhs => rw [he,map_sum]
  simp only [map_smul,smul_eq_mul,mul_div_assoc,Finset.sum_div]

set_option maxHeartbeats 900000 in
theorem actual_base_divergence {U:E→ℝ} {κ:ℝ} {a:ℝ≥0}
    (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (X:E) (k:ι) (p:P) (hp:p∈domain) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let S := fun i=>di i (VisitInitialObservationPotential.potential F X)
    jet f X 1 p k = adj S (kernel f X k) p := by
  intro F f S
  let g := p.1/2
  let s := (pars X p).1
  let y := (pars X p).2
  let z := p.2 + g • f s y
  have hF : ContDiff ℝ 1 F := hU.comp (show ContDiff ℝ 1 (fun t:E=>Real.sqrt (a:ℝ) • t) by fun_prop)
  have hZ := scaled_integrable (show 0<(a:ℝ) from ha)
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hK := GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a
  have hS (i:ι) : S i p = z i := actual_score_coord hF hK hZ X p hp i
  have hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)) :=
    contDiffOn_infty.2 (fun n=>actual_meanForce_joint_smooth hk (show 0<(a:ℝ) from ha) hU hsc hLip x₀ hmode n)
  have hj := actual_first_lie_field hk (show 0<(a:ℝ) from ha) hU hsc hLip x₀ hmode X p.2 hp
  have hcoord := congrArg (EuclideanSpace.proj (𝕜:=ℝ) k) hj
  change jet f X 1 p k = (1/2:ℝ)*(fderiv ℝ (f s) y z k-g*(Δ (f s) y k)) at hcoord
  unfold adj
  rw [Finset.sum_sub_distrib]
  simp_rw [hS]
  rw [kernel_score,kernel_trace X k hp hf,hcoord]
  change (1/2:ℝ)*(fderiv ℝ (f s) y z k-g*(Δ (f s) y k)) =
    fderiv ℝ (f s) y z k/2-g*(Δ (f s) y k)/2
  ring

open private ColdStartV13.VisitInitialLieForce.raw_smooth ColdStartV13.VisitInitialLieForce.jet_smooth from ColdStartV13.VisitInitialLieForce

/-- Every positive-order physical jet has a single moving adjoint, on the
exact scalar root. Its flux starts at half the literal spatial Jacobian
and is advanced by the material derivative minus the drift-Jacobian
action. No score equation, differentiability of the prior beyond C¹, or
assumed jet representation is an input. -/
theorem actual_jet_divergence_tower {U:E→ℝ} {κ:ℝ} {a:ℝ≥0}
    (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (X:E) (k:ι) (n:ℕ) (p:P) (hp:p∈domain) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let b := drift F X
    let S := fun i=>di i (VisitInitialObservationPotential.potential F X)
    jet f X (n+1) p k = adj S (advance b (kernel f X k) n) p := by
  intro F f b S
  have hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)) :=
    contDiffOn_infty.2 (fun m=>actual_meanForce_joint_smooth hk (show 0<(a:ℝ) from ha) hU hsc hLip x₀ hmode m)
  have hr := ColdStartV13.VisitInitialLieForce.raw_smooth X hf (fun q (hq:q∈domain) => sub_pos.mpr hq)
  have hb : ContDiffOn ℝ ∞ b domain := (show ContDiffOn ℝ ∞ (fun _:P=>(-1/2:ℝ)) domain from contDiffOn_const).smul hr
  induction n generalizing p with
  | zero => exact actual_base_divergence hk ha hU hsc hLip x₀ hmode X k p hp
  | succ n ih =>
    have hJet := (ColdStartV13.VisitInitialLieForce.jet_smooth X domain_open hr (n+1)).contDiffAt (domain_open.mem_nhds hp)
    let T := EuclideanSpace.proj (𝕜:=ℝ) k
    have hcoord : jet f X (n+1+1) p k = mat b (fun q=>jet f X (n+1) q k) p := by
      change T (fderiv ℝ (jet f X (n+1)) p (velocity f X p)) =
        fderiv ℝ (T ∘ jet f X (n+1)) p (vec b p)
      rw [(T.hasFDerivAt.comp p (hJet.differentiableAt (by simp)).hasFDerivAt).fderiv]
      rfl
    have he : (fun q=>jet f X (n+1) q k) =ᶠ[𝓝 p] adj S (advance b (kernel f X k) n) := by
      filter_upwards [domain_open.mem_nhds hp] with q hq using ih q hq
    rw [hcoord]
    change fderiv ℝ (fun q=>jet f X (n+1) q k) p (vec b p) = _
    rw [he.fderiv_eq]
    exact actual_moving_divergence hk ha hU hsc hLip x₀ hmode X p hp
      (advance b (kernel f X k) n)
      (fun i=>((advance_smooth b _ hb (kernel_smooth X k · hf) n i).contDiffAt (domain_open.mem_nhds hp)).of_le (by simp))

end
end ColdStartV13.VisitInitialDivergenceTower
