import ColdStartV13.RegSpaceAnalyticRadius
import ColdStartV13.RegSpaceJointContinuity
import ColdStartV13.ImplicitRowPathSeries
import ColdStartV13.ImplicitRowBanachSolve
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The actual positive-width posterior force in compact path space
-/

namespace ColdStartV13.RegSpacePathForces

open Set MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.HeatMomentJoint
open ColdStartV13.ImplicitRowTaylor ColdStartV13.ImplicitRowPathSeries
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.RegSpaceOperatorNorm
open ColdStartV13.RegSpaceAnalyticRadius ColdStartV13.RegSpaceJointContinuity
open scoped ContDiff Topology

noncomputable section

set_option maxHeartbeats 400000

variable {ι Ω : Type*} [Fintype ι] [TopologicalSpace Ω] [CompactSpace Ω]

omit [CompactSpace Ω] in
/-- Joint continuity of the true force wherever the physical
width path is positive. -/
theorem path_posteriorForce_joint_continuous (F : V ι→ℝ)
    (hZ : Integrable (fun z=>Real.exp (-F z)) volume)
    (r : C(Ω,ℝ)) (hr : ∀ t,0<r t) :
    Continuous (fun p : Ω×V ι=>posteriorForce F (r p.1) p.2) := by
  let q : Ω×V ι→ℝ×V ι := fun p=>(r p.1,p.2)
  let G : ℝ×V ι→V ι := fun p=>posteriorForce F p.1 p.2
  have hq : Continuous q := (r.continuous.comp continuous_fst).prodMk continuous_snd
  have hPos (p : Ω×V ι) : q p∈positiveVariance (V ι) := hr p.1
  have hG : ContinuousOn G (positiveVariance (V ι)) :=
    (posteriorForce_joint_contDiffOn F hZ 0).continuousOn
  change Continuous (G ∘ q)
  exact hG.comp_continuous hq hPos

def pathForce (F : V ι→ℝ) (hZ : Integrable (fun z=>Real.exp (-F z)) volume)
    (r : C(Ω,ℝ)) (hr : ∀ t,0<r t) (Y : C(Ω,V ι)) : C(Ω,V ι) := by
  let q : Ω→Ω×V ι := fun t=>(t,Y t)
  have hq : Continuous q := continuous_id.prodMk Y.continuous
  let G : Ω×V ι→V ι := fun t=>posteriorForce F (r t.1) t.2
  have hG : Continuous G := path_posteriorForce_joint_continuous F hZ r hr
  exact ⟨G ∘ q,hG.comp hq⟩

variable [DecidableEq ι]

set_option maxHeartbeats 900000 in
/-- The full path force is genuine Banach-analytic, with a
uniform Taylor radius supplied by the manuscript's width lower bound. -/
theorem pathForce_analytic (F : V ι→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ univ F)
    (hL : LipschitzWith a (fderiv ℝ F)) (hZ : Integrable (fun z=>Real.exp (-F z)) volume)
    (r : C(Ω,ℝ)) (hr : ∀ t,0<r t) {R : NNReal} (hR : 0<R)
    (hRr : ∀ t,2*(R:ℝ)≤r t) (Y : C(Ω,V ι)) :
    AnalyticAt ℝ (pathForce F hZ r hr) Y := by
  let f : Ω→V ι→V ι := fun t=>posteriorForce F (r t)
  let p : Ω→FormalMultilinearSeries ℝ (V ι) (V ι) := fun t=>jet (f t) (Y t)
  let q : Ω→ℝ×V ι := fun t=>(r t,Y t)
  have hq : Continuous q := r.continuous.prodMk Y.continuous
  have hqr (t : Ω) : q t ∈ positiveVariance (V ι) := hr t
  have hp (n : ℕ) : Continuous (fun t=>p t n) := by
    let Pn : ℝ×V ι→V ι [×n]→L[ℝ] V ι :=
      fun v=>jet (posteriorForce F v.1) v.2 n
    have hn : ContinuousOn Pn (positiveVariance (V ι)) :=
      posteriorForce_jet_joint_continuousOn F hZ n
    change Continuous (Pn ∘ q)
    exact hn.comp_continuous hq hqr
  let B : C(Ω,ℝ) := ⟨fun t=>max (‖p t 0‖) ((a:ℝ)*r t),
    (hp 0).norm.max (continuous_const.mul r.continuous)⟩
  have hb (t : Ω) (n : ℕ) : ‖p t n‖*(R:ℝ)^n≤‖B‖ := by
    have he : ‖p t n‖*(R:ℝ)^n≤B t :=
      posteriorForce_jet_envelope F ha hF hcv hL hZ (hr t) (Y t) R (hRr t) n
    exact he.trans ((le_abs_self (B t)).trans (B.norm_coe_le_norm t))
  have hExp (t : Ω) : HasFPowerSeriesOnBall (f t) (p t) (Y t) R :=
    posteriorForce_hasFPowerSeriesOnBall F ha hF hcv hL hZ (hr t) (Y t) hR (hRr t)
  have hc : Continuous (Function.uncurry f) := path_posteriorForce_joint_continuous F hZ r hr
  obtain ⟨P,hP⟩ := lifting_hasFPowerSeriesOnBall (Ω:=Ω) (E:=V ι) (F:=V ι)
    f hc Y p hp hR (norm_nonneg B) hb hExp
  exact ⟨P,_,hP⟩

/-- Dimension-free Lipschitz constant needed by the fixed-point
construction. The stronger local anisotropic control is separate. -/
theorem posteriorForce_Lipschitz (F : V ι→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ univ F)
    (hL : LipschitzWith a (fderiv ℝ F)) (hZ : Integrable (fun z=>Real.exp (-F z)) volume)
    {r : ℝ} (hr : 0<r) : LipschitzWith (2*a) (posteriorForce F r) := by
  apply lipschitzWith_of_nnnorm_fderiv_le ((posteriorForce_contDiff F ha hF hL hZ hr).differentiable (by simp))
  intro y
  have hh := posteriorForce_iteratedFDeriv_norm F ha hF hcv hL hZ hr y (n:=1) (by decide)
  rw [norm_iteratedFDeriv_one] at hh
  have he : (a:ℝ)*(2:ℝ)^1*((1:ℕ).factorial:ℝ)*r/r^1=2*(a:ℝ) := by
    norm_num
    field_simp
  exact_mod_cast hh.trans_eq he

theorem pathForce_Lipschitz (F : V ι→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ univ F)
    (hL : LipschitzWith a (fderiv ℝ F)) (hZ : Integrable (fun z=>Real.exp (-F z)) volume)
    (r : C(Ω,ℝ)) (hr : ∀ t,0<r t) :
    LipschitzWith (2*a) (pathForce F hZ r hr) := by
  apply LipschitzWith.of_dist_le_mul
  intro g h
  rw [dist_eq_norm,dist_eq_norm]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖posteriorForce F (r t) (g t)-posteriorForce F (r t) (h t)‖ ≤ _
  exact ((posteriorForce_Lipschitz F ha hF hcv hL hZ (hr t)).norm_sub_le (g t) (h t)).trans
    (mul_le_mul_of_nonneg_left ((g-h).norm_coe_le_norm t) (by positivity))

/-- The actual analytic continuum solve under a bounded feedback
operator. It can be instantiated by the manuscript's prefix
integral and its exact absolute row mass. -/
theorem actual_path_solution (F : V ι→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ univ F)
    (hL : LipschitzWith a (fderiv ℝ F)) (hZ : Integrable (fun z=>Real.exp (-F z)) volume)
    (r : C(Ω,ℝ)) (hr : ∀ t,0<r t) {R : NNReal} (hR : 0<R)
    (hRr : ∀ t,2*(R:ℝ)≤r t) (A : C(Ω,V ι)→L[ℝ]C(Ω,V ι)) {L : NNReal}
    (hA : ‖A‖₊≤L) (hsmall : L*(2*a)<1)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : X→C(Ω,V ι)) (hd : ContDiff ℝ ω d) :
    ∃ Y : X→C(Ω,V ι), ContDiff ℝ ω Y ∧ ∀ x,Y x=d x+A (pathForce F hZ r hr (Y x)) := by
  let G : C(Ω,V ι)→C(Ω,V ι) := A ∘ pathForce F hZ r hr
  have hG : LipschitzWith (L*(2*a)) G :=
    (A.lipschitzWith.weaken hA).comp (pathForce_Lipschitz F ha hF hcv hL hZ r hr)
  have hNc : ContDiff ℝ ω (pathForce F hZ r hr) := by
    apply contDiff_iff_contDiffAt.mpr
    intro Y
    exact (pathForce_analytic F ha hF hcv hL hZ r hr hR hRr Y).contDiffAt
  have hGc : ContDiff ℝ ω G := A.contDiff.comp hNc
  let Y := ColdStartV13.ImplicitRowBanachSolve.solve G hG hsmall ∘ d
  refine ⟨Y,(ColdStartV13.ImplicitRowBanachSolve.solve_contDiff G hG hsmall hGc (by simp)).comp hd,?_⟩
  intro x
  exact ColdStartV13.ImplicitRowBanachSolve.solve_eq G hG hsmall (d x)

end
end ColdStartV13.RegSpacePathForces
