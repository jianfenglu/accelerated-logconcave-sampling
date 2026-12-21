import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitActualAngularMixed
import ColdStartV13.VisitGainTimeSideLogRead
import ColdStartV13.V0808GainSignedMixedTrace

/-! The two literal pure-gain mixed terms, with the original physical
radius scaling and the raw-to-normalized precision gain. -/
namespace ColdStartV13.V0808GainPhysicalMixedSplit
open ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitNativeArrayBilinear (B G)
open ColdStartV13.VisitActualAngularMixed (Z correction mixed)
open ColdStartV13.VisitJointPairAdjoint (bil)
open ColdStartV13.VisitChartDivergence (push)
open ColdStartV13.VisitAmbientGainPDE (full)
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitNativeTraceRead (atom)
open ColdStartV13.VisitNativeBracketNormalization (fibreMap fixed_side)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitGeneralSideFrame (Frame)
open ColdStartV13.VisitPositionMixedScore (momScore)
open scoped RealInnerProductSpace ContDiff
noncomputable section

section Scaling
variable {Y F : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem scalar_left {f : Y→F} (g : Y→F) (a : ℝ) (q u v : Y)
    (hf : DifferentiableAt ℝ f q) :
    B (fun x=>a • f x) g q u v=a*B f g q u v := by
  unfold B
  have hDeriv : fderiv ℝ (fun x=>a • f x) q = a • fderiv ℝ f q :=
    (hf.hasFDerivAt.const_smul a).fderiv
  rw [hDeriv]
  simp only [smul_apply,real_inner_smul_left]
  ring

theorem scalar_right (f : Y→F) {g : Y→F} (a : ℝ) (q u v : Y)
    (hg : DifferentiableAt ℝ g q) :
    B f (fun x=>a • g x) q u v=a*B f g q u v := by
  unfold B
  have hDeriv : fderiv ℝ (fun x=>a • g x) q = a • fderiv ℝ g q :=
    (hg.hasFDerivAt.const_smul a).fderiv
  rw [hDeriv]
  simp only [smul_apply,real_inner_smul_right]
  ring

theorem scalar_direction (f g : Y→F) (a : ℝ) (q u v : Y) :
    B f g q u (a • v)=a*B f g q u v := by
  unfold B
  simp only [map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

end Scaling

variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n

/-- Reuse the native continuity identity and move the frozen precision
factor onto the first projected perturbation. Radius scaling is literal
on the two native array covectors, not an operator bound. -/
theorem native_point (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hk₀ : ∀x,0<k x)
    (b t : Fin n→ℝ) (hbt : ∑ i,b i*t i=0)
    (E : S≃S) (hE : ContDiff ℝ 2 E) (hE' : ContDiff ℝ 2 E.symm)
    (hX : ∀y,(E y).1=y.1) (L : S→ℝ) (hL : ContDiff ℝ 2 L)
    (β : ℝ) (z : S→X) (hz : Differentiable ℝ z)
    (hNorm : Z k b E=fun x=>β • z x)
    (R Ri : A→L[ℝ]A) (hRad : R.adjoint.comp Ri=ContinuousLinearMap.id ℝ A)
    (q u v : S) :
    let h := fun y=>G L y-lift b (Z k b E y)
    let W := correction k b t E
    let F₁ := fun y=>(lift b).adjoint (W y)+(lift t).adjoint (h y)
    Differentiable ℝ h → Differentiable ℝ W →
    let V := push E (full k b t)
    bil L V u v q+bil L V v u q =
      B z (fun y=>β • F₁ y) q u v+B (R ∘ W) (Ri ∘ h) q u v := by
  intro h W F₁ hh hw V
  have hF₁ : Differentiable ℝ F₁ :=
    ((lift b).adjoint.differentiable.comp hw).add ((lift t).adjoint.differentiable.comp hh)
  have he := mixed k hk hk₀ b t hbt E hE hE' hX L hL q u v
  change bil L V u v q+bil L V v u q=B (Z k b E) F₁ q u v+B h W q u v at he
  rw [he]
  have h₁ : B (Z k b E) F₁ q u v=B z (fun y=>β • F₁ y) q u v := by
    rw [hNorm,scalar_left F₁ β q u v (hz q),scalar_right z β q u v (hF₁ q)]
  rw [h₁,VisitAngularMixedSplit.radial_scale R Ri hRad h W hh hw]

/-- Physical spare normalization of the original mixed trace into a
same-side lower-pay field. The two inverse-radius factors come separately
from the λ direction and from the exact lower conditional score. -/
theorem canonical_trace {K : Type*} [Fintype K] [DecidableEq K]
    (E₁ E₂ : S→ColdStartV13.GaussianSobolev.V K)
    (hE₁ : Differentiable ℝ E₁) (hE₂ : Differentiable ℝ E₂)
    (R : Frame (Fin d) K) (v p r : ℝ) (j : Fin n) (a : A) (q : X×X)
    (hG : E₁ ∘ fibreMap j a=fun z=>r⁻¹ • ((R.N z.1).adjoint (momScore (R.lo v p) z)))
    (hF : E₂ ∘ fibreMap j a=R.φ p)
    (hDiff : DifferentiableAt ℝ (fun z=>(R.N z.1).adjoint (momScore (R.lo v p) z)) q) :
    (∑ i : Fin d,B E₁ E₂ (fibreMap j a q) (std i,0) (r⁻¹ • atom j (std i)))=
      (r⁻¹)^2*R.pay v p q := by
  let F := fun z : X×X=>(R.N z.1).adjoint (momScore (R.lo v p) z)
  have hDiffF : DifferentiableAt ℝ (R.φ p) q := by
    rw [←hF]
    exact (hE₂ _).comp q (VisitNativeBracketNormalization.fibreMap_derivative j a q).differentiableAt
  rw [←V0808GainSignedMixedTrace.identity R v p q hDiff hDiffF,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [scalar_direction E₁ E₂,←fixed_side j a q E₁ E₂ hE₁ hE₂]
  rw [hG,hF,scalar_left (R.φ p) r⁻¹ q _ _ hDiff]
  ring

end
end ColdStartV13.V0808GainPhysicalMixedSplit

#assert_standard_axioms ColdStartV13.V0808GainPhysicalMixedSplit.native_point
#assert_standard_axioms ColdStartV13.V0808GainPhysicalMixedSplit.canonical_trace
#print axioms ColdStartV13.V0808GainPhysicalMixedSplit.native_point
#print axioms ColdStartV13.V0808GainPhysicalMixedSplit.canonical_trace
