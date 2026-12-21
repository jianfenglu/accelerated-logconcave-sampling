import ColdStartV13.VisitFreshScheduledLag
import ColdStartV13.VisitStackLocalReferenceFactor
import ColdStartV13.VisitStackLocalLagLift

namespace ColdStartV13.VisitStackActualGainLag
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.Quadrature
open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.VisitFreshPiola ColdStartV13.VisitFreshOutputEnergy
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshLocalRows
open ColdStartV13.VisitFreshPullback ColdStartV13.VisitStackLocalReferenceFactor
open ColdStartV13.VisitStackLocalLagLift
open scoped ContDiff NNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "Y" => X×B

def pairLog (μ : Measure X) (r g₁ g₂ : ℝ) (θ : X→B≃ᵐB) (y : Y) :=
  chartLog gaussianPairPDF (fun x=>gaussianPairPDF x*pairForceWeight μ y.1 r g₁ g₂ x)
    (θ y.1) (fderiv ℝ (θ y.1)) y.2

def pairMark (μ : Measure X) (r g₁ g₂ : ℝ) (θ : X→B≃ᵐB) (y : Y) (p : B→L[ℝ]ℝ) :
    Y→L[ℝ]ℝ :=
  mark (fun x=>(θ x).toEquiv) (pairLog μ r g₁ g₂ θ) y p

theorem pair_log_input (μ : Measure X) (r g₁ g₂ : ℝ) (θ : X→B≃ᵐB) :
    (fun w : Y=>pairDefect μ r g₁ g₂ (θ w.1) w.1 w.2)=
      pairLog μ r g₁ g₂ θ ∘ (chart (fun x=>(θ x).toEquiv)).symm := rfl

/-- Exact change in the full covector when the physical reference
gain varies at the *same* fitted chart and the same source score.
The inverse differential, determinant trace, and nonzero p_A
cancel, leaving only the genuine tilted force contributions. -/
theorem reference_shift {A K s : ℕ} {κ r g₁ g₂ a₁ a₂ : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : X→ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hsc : StrongConvexOn univ κ⁻¹ U) (hU : ContDiff ℝ 1 U)
    (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀x,U x₀≤U x) (u : Times)
    (hg : g₁^2+g₂^2<1) (ha : a₁^2+a₂^2<1)
    (θ : X→B≃ᵐB) (y v : Y) (p : B→L[ℝ]ℝ) :
    let F := ScheduledComparisonLaw.posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hmode
    let U₀ := scaledPotential U (Precision.a A K)
    let μ := gibbs U₀
    let z := θ y.1 y.2
    let Q (b₁ b₂ : ℝ) := meanForce μ U₀ (r*noiseScale b₁ b₂)
      (y.1+r • (b₁ • z.1+b₂ • z.2))
    (∀x z,θ x z=z+correction F hr hr1 u x z) →
      pairMark μ r g₁ g₂ θ y p v-pairMark μ r a₁ a₂ θ y p v=
        inner ℝ (Q g₁ g₂-Q a₁ a₂) v.1+
        inner ℝ ((r*g₁) • Q g₁ g₂-(r*a₁) • Q a₁ a₂) v.2.1+
        inner ℝ ((r*g₂) • Q g₁ g₂-(r*a₂) • Q a₁ a₂) v.2.2 := by
  intro F U₀ μ z Q hθ
  have H := VisitFreshScheduledLag.local_row hA hK hdy hCut hk hr hr1 hsc hU hLip x₀ hmode
    u hg θ hθ y v
  have J := VisitFreshScheduledLag.local_row hA hK hdy hCut hk hr hr1 hsc hU hLip x₀ hmode
    u ha θ hθ y v
  simp only [pairMark,mark,_root_.add_apply]
  change ((fderiv ℝ (pairLog μ r g₁ g₂ θ) y).comp (liftMap (fun a : Y=>θ a.1 a.2) y)) v+_-
    (((fderiv ℝ (pairLog μ r a₁ a₂ θ) y).comp (liftMap (fun a : Y=>θ a.1 a.2) y)) v+_)=_
  rw [show ((fderiv ℝ (pairLog μ r g₁ g₂ θ) y).comp (liftMap (fun a : Y=>θ a.1 a.2) y)) v=_ from H,
    show ((fderiv ℝ (pairLog μ r a₁ a₂ θ) y).comp (liftMap (fun a : Y=>θ a.1 a.2) y)) v=_ from J]
  simp only [inner_sub_left,inner_add_left,Q,z,μ,U₀]
  ring

/-- Literal actual-gain derivative of a single observed conditional
reference factor. No coefficient price is attached to this identity. -/
theorem pair_pull {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (μ : Measure X) (r g₁ g₂ : ℝ) (θ : X→B≃ᵐB)
    (out : S→L[ℝ]Y) (y v : S) (p : B→L[ℝ]ℝ)
    (hF : ContDiff ℝ 1 (fun a : Y=>θ a.1 a.2))
    (hI : ContDiff ℝ 1 (fun a : Y=>(θ a.1).symm a.2))
    (hJ : Differentiable ℝ (pairLog μ r g₁ g₂ θ))
    (hD : ∀z,(jac (fun a : Y=>θ a.1 a.2) z).det≠0) :
    let z := (chart (fun x=>(θ x).toEquiv)).symm (out y)
    let j := fun w : S=>pairDefect μ r g₁ g₂ (θ (out w).1) (out w).1 (out w).2
    fderiv ℝ j y v=pairMark μ r g₁ g₂ θ z p (out v)+
      p ((out v).2-(fderiv ℝ ((chart (fun x=>(θ x).toEquiv)).symm ∘ out) y v).2) := by
  intro z j
  let e := chart (fun x=>(θ x).toEquiv)
  have hF' : Differentiable ℝ e := (contDiff_fst.prodMk hF).differentiable (by simp)
  have hI' : Differentiable ℝ e.symm := (contDiff_fst.prodMk hI).differentiable (by simp)
  have K := pull (fun x=>(θ x).toEquiv) (pairLog μ r g₁ g₂ θ) out y p
    out.differentiableAt (hF' _) (hI' _) (hJ _) (hD _) v
  have hEq : j=pairLog μ r g₁ g₂ θ ∘ (e.symm ∘ out) := rfl
  rw [hEq]
  simpa only [ContinuousLinearMap.fderiv, pairMark, Function.comp_apply, e, z] using K
end
end ColdStartV13.VisitStackActualGainLag
#print axioms ColdStartV13.VisitStackActualGainLag.reference_shift
#print axioms ColdStartV13.VisitStackActualGainLag.pair_pull
