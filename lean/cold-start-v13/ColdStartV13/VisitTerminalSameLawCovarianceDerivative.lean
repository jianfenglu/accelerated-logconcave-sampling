import ColdStartV13.VisitTerminalLiteralMixedTrace
import ColdStartV13.VisitTerminalIntegratedPhysicalBracket
namespace ColdStartV13.VisitTerminalSameLawCovarianceDerivative
open Set MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitTerminalLiteralMixedTrace (dx dO)
open scoped RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 550000
variable {I:Type*}[Fintype I]
local notation "X" => V I
local notation "S" => X×X
local notation "b" => (std (I:=I))

/-- Smooth versions on a positive same Haar law can be matched pointwise
before differentiating any of their original coordinate projections. -/
theorem unique {T E:Type*}[TopologicalSpace T][MeasurableSpace T][OpensMeasurableSpace T]
    [TopologicalSpace E][T2Space E](μ:Measure T)[μ.IsOpenPosMeasure]
    (m:T→ℝ)(mm:Measurable m)(hpos:∀z,0<m z)(f g:T→E)(hf:Continuous f)(hg:Continuous g)
    (e:f=ᵐ[ColdStartV13.RelativeDeBruijn.densityLaw μ m] g):f=g:=by
  apply Measure.eq_of_ae_eq (μ:=μ) _ hf hg
  have h:μ≪ColdStartV13.RelativeDeBruijn.densityLaw μ m:=by
    unfold ColdStartV13.RelativeDeBruijn.densityLaw
    exact withDensity_absolutelyContinuous' mm.ennreal_ofReal.aemeasurable
      (ae_of_all _ (fun z=>(ENNReal.ofReal_pos.mpr (hpos z)).ne'))
  exact h.ae_eq e

/-- Upgrade the actual Y-covariance derivative to the exact derivative
of the lower signed mark, and at the same time identify its D_o
coordinate. Both identities use the original common velocity version. -/
theorem coordinates (φ:S→X)(hφ:Differentiable ℝ φ)(z:S)(β:ℝ)
    (V₀:I→S→ℝ)(C:I→I→ℝ)
    (hV:∀j x,V₀ j x=β*⟪φ x,b j⟫_ℝ)
    (hC:∀i j,HasDerivAt (fun t:ℝ=>V₀ j (z.1+t • b i,z.2)) (C i j) 0):
    (∀i j,C i j=β*⟪dx φ z (b i),b j⟫_ℝ) ∧
    ∀i j,fderiv ℝ (fun o=>V₀ j (z.1,o)) z.2 (b i)=β*⟪dO φ z (b i),b j⟫_ℝ:=by
  have X₁:HasFDerivAt (fun y:X=>φ (y,z.2)) (dx φ z) z.1:=
    (((hφ z).hasFDerivAt.comp z.1 ((hasFDerivAt_id z.1).prodMk
      (hasFDerivAt_const z.2 z.1))).differentiableAt).hasFDerivAt
  have X₂:HasFDerivAt (fun o:X=>φ (z.1,o)) (dO φ z) z.2:=
    (((hφ z).hasFDerivAt.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk
      (hasFDerivAt_id z.2))).differentiableAt).hasFDerivAt
  constructor
  · intro i j
    let Ij:=innerSL ℝ (b j)
    let T:=fun t:ℝ=>z.1+t • b i
    have hT:HasDerivAt T (b i) 0:=by
      simpa only [T,id_eq,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const (b i)).const_add z.1)
    have T0:T 0=z.1:=by simp [T]
    have h0:HasFDerivAt (fun y:X=>Ij (φ (y,z.2))) (Ij.comp (dx φ z)) (T 0):=by
      rw [T0]
      exact Ij.hasFDerivAt.comp z.1 X₁
    have h1:=((h0.comp_hasDerivAt (0:ℝ) hT).const_mul β)
    have e:(fun t:ℝ=>V₀ j (z.1+t • b i,z.2))=
        (fun t:ℝ=>β*Ij (φ (T t,z.2))):=by
      funext t
      simpa only [Ij,T,innerSL_apply_apply,real_inner_comm (b j)] using hV j (z.1+t • b i,z.2)
    have H:=hC i j
    rw [e] at H
    simpa only [T,Ij,comp_apply,innerSL_apply_apply,real_inner_comm (b j)] using H.unique h1
  · intro i j
    let Ij:=innerSL ℝ (b j)
    have e:(fun o:X=>V₀ j (z.1,o))=(fun o=>β*Ij (φ (z.1,o))):=by
      funext o
      simpa only [Ij,innerSL_apply_apply,real_inner_comm (b j)] using hV j (z.1,o)
    have hd:HasFDerivAt (fun o=>β*Ij (φ (z.1,o)))
        (β • (Ij.comp (dO φ z))) z.2:=
      (Ij.hasFDerivAt.comp z.2 X₂).const_mul β
    rw [e,hd.fderiv,smul_apply,smul_eq_mul,comp_apply]
    change β*⟪b j,dO φ z (b i)⟫_ℝ=_
    rw [real_inner_comm (b j)]
end
end ColdStartV13.VisitTerminalSameLawCovarianceDerivative
#print axioms ColdStartV13.VisitTerminalSameLawCovarianceDerivative.coordinates
