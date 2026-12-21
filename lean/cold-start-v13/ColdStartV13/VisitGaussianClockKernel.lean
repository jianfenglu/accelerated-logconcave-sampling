import ColdStartV13.VisitGaussianJointFrozen
import Mathlib.Analysis.Complex.ExponentialBounds
namespace ColdStartV13.VisitGaussianClockKernel
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.ClockMatrixInverse
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.ClockFittedAllSlots
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ClockActualJointSkew ColdStartV13.ClockProductRows
open ColdStartV13.VisitGaussianInverseSlots ColdStartV13.VisitGaussianPhysicalInverse ColdStartV13.VisitGaussianJointFrozen ColdStartV13.VisitGaussianPhysicalSkew
open private ColdStartV13.GaussianSobolevGrowth.partial_const_mul ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth from ColdStartV13.GaussianSobolevGrowth
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "Op"=>E→L[ℝ]E
local notation "J"=>V (Option Bool×ι)
theorem scale_jet (ρ c:ℝ) (f:E→ℝ) (hf:ContDiff ℝ ∞ f) (I:List ι):
    scaledDerivatives ρ I (fun z=>c*f z)=fun z=>c*scaledDerivatives ρ I f z:=by
  induction I with
  | nil=>rfl
  | cons i I ih=>
    funext z;change ρ*partialD i (scaledDerivatives ρ I _) z=_
    rw [ih,ColdStartV13.GaussianSobolevGrowth.partial_const_mul i z ((ColdStartV13.GaussianSobolevGrowth.scaledDerivatives_smooth ρ I hf).differentiable (by simp) z) c]
    change ρ*(c*_)=c*(ρ*_);ring

def clockMatrix (S:(E×E)→ℝ→E) (x:E) (s δ:ℝ) (φ:E≃E) (z:J):J→L[ℝ]J:=
  (δ/(Real.sqrt (1-s^2)/2)^2) • jointSkew (fun w=>-((fderiv ℝ φ.symm (φ w)).comp (centerJac (fun p=>S p s) x w))) z

/-- The actual coefficient K/ρ² in the manuscript's clock case has dimension-free
polynomial derivative base on the full joint (center, source, spare) space. All
signed clock scale factors, both off-diagonal blocks and every derivative on every
nontrivial split are included. -/
theorem actual_clock_kernel {U:E→ℝ} {κ a r s:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (hs:0<s) (hs1:s<1) (hSmall:a*(r*s)^2≤1/8)
    (S:(E×E)→ℝ→E) (hS:∀ p,S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t)
    (x:E) (φ:E≃E) (hφ:∀ w,φ w=S (x,w) s) (N:ℕ) (δ:ℝ) (ha1:a≤1) (grade:|δ| *a*r≤(Real.sqrt (1-s^2)/2)^2):
    let ρ:=Real.sqrt (1-s^2)/2
    let F:=clockMatrix S x s δ φ
    ContDiff ℝ ∞ F ∧ ∀ z n,n≤N→Split (jetMatrix ρ z (entries F) n)
      (96*(2048*((N:ℝ)+1)^2)^n):=by
  intro ρ F
  let T:=fun p:E×E=>S p s
  let M:=fun w=>-((fderiv ℝ φ.symm (φ w)).comp (centerJac T x w))
  let g:=Real.exp (a*r^2*s)
  let base:=16*((N:ℝ)+1)^2*(1+g*(16*a*r^2*s))
  let c:=δ/ρ^2
  let P:=fun n:ℕ=>g*(16*a*r*s)*(2*base)^n
  have hsqrt:0<1-s^2:=by nlinarith only [mul_pos (sub_pos.mpr hs1) (show 0<1+s by linarith)]
  have hρ:0<ρ:=by dsimp [ρ];positivity
  have hh:=actual_skew_coefficient hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS x φ hφ N
  have hM:Smooth (entries M):=hh.1
  have hg:0<g:=Real.exp_pos _
  have hcost:a*r^2*s≤1:=by
    calc a*r^2*s≤1*1^2*1:=by gcongr
         _=1:=by norm_num
  have hg':g≤3:=(Real.exp_le_exp.mpr hcost).trans Real.exp_one_lt_three.le
  have hp:0≤16*a*r^2*s:=by positivity
  have hp':16*a*r^2*s≤16:=by nlinarith only [hcost]
  have hB:0≤base:=by dsimp [base];positivity
  have hBase:2*base≤2048*((N:ℝ)+1)^2:=by
    have h:=mul_le_mul hg' hp' hp (by norm_num)
    dsimp [base];nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg ((N:ℝ)+1)),sq_nonneg ((N:ℝ)+1)]
  have hP (n:ℕ):0≤P n:=by dsimp [P];positivity
  have hJ (z:J) (n:ℕ) (hn:n≤N):ContDiff ℝ ∞ (jointSkew M) ∧
      Split (jetMatrix ρ z (entries (jointSkew M)) n) (P n+P n):=joint_frozen hρ (hP n) M z n hM (hh.2 _ n hn)
  have hmath:= (hJ 0 0 (by omega)).1
  have hF:ContDiff ℝ ∞ F:=by
    change ContDiff ℝ ∞ (fun y=>c • jointSkew M y)
    exact hmath.const_smul c
  refine ⟨hF,fun z n hn=>?_⟩
  have hS:=split_scalar c (hJ z n hn).2
  have HE:jetMatrix ρ z (entries F) n=fun d i j=>c*jetMatrix ρ z (entries (jointSkew M)) n d i j:=by
    funext d i j
    change scaledDerivatives ρ (List.ofFn d) (fun y=>c*entry (jointSkew M y) i j) z=_
    have H:ContDiff ℝ ∞ (fun y=>entry (jointSkew M y) i j):=(EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp (hmath.clm_apply (contDiff_const (c:=basisDir j)))
    exact congrFun (scale_jet ρ c (fun y=>entry (jointSkew M y) i j) H (List.ofFn d)) z
  rw [HE]
  have hcr:|c| *a*r≤1:=by
    dsimp [c];rw [abs_div,abs_of_nonneg (sq_nonneg ρ),div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_one (sq_pos_of_pos hρ)];exact grade
  have hsl:|c| *(2*(g*(16*a*r*s)))≤96:=by
    have hy:|c| *a*r*s≤1:=(mul_le_mul hcr hs1.le hs.le zero_le_one).trans_eq (by ring)
    have hz:=mul_le_mul_of_nonneg_left hy hg.le
    nlinarith only [hz,hg']
  have hcap:|c| *(P n+P n)≤96*(2048*((N:ℝ)+1)^2)^n:=by
    calc _=(|c| *(2*(g*(16*a*r*s))))*(2*base)^n:=by dsimp [P];ring
         _≤_:=mul_le_mul hsl (pow_le_pow_left₀ (by positivity) hBase n) (by positivity) (by norm_num)
  intro p p₁ p₂ u v
  exact (hS p p₁ p₂ u v).trans (by gcongr)
end
end ColdStartV13.VisitGaussianClockKernel
#print axioms ColdStartV13.VisitGaussianClockKernel.actual_clock_kernel
