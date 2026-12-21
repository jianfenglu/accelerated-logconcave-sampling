import ColdStartV13.VisitTerminalOriginalFibreReads
import ColdStartV13.VisitTerminalLiteralMassDerivative
namespace ColdStartV13.VisitTerminalMassReadNativeFibre
open Set Filter MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitTerminalNativeConservativeMass (mass)
open ColdStartV13.VisitTerminalActualScalarTransport (normal)
open ColdStartV13.VisitTerminalPosteriorMixedMass (s)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped MeasureTheory ProbabilityTheory
noncomputable section
set_option maxHeartbeats 820000
variable {A X K:Type*}[MeasurableSpace A][StandardBorelSpace A][Nonempty A]
 [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]

/-- The entire original h curve of each scalar mass-normal product
transfers to the same canonical Haar nuisance fibre; thus the derivative
transfers without intersecting precision-dependent conull sets. -/
theorem actual (τ:Measure A)[IsProbabilityMeasure τ](T:A≃ᵐ((X×X)×K))
    (g:(X×X)×K→ℝ){j:ℕ}(ht:TameRatio g j)
    (hτ:τ.map T=densityLaw (((volume:Measure X).prod volume).prod (volume:Measure K)) g)
    (R:A→X×X)(mR:Measurable R)(U:A→ℝ)(mU:Measurable U):
    let S:=Prod.fst ∘ T
    let κ:=condDistrib id S τ
    let ν:=fun yn:(X×X)=>densityLaw (volume:Measure K) (fun k=>g (yn,k)/(∫u:K,g (yn,u)))
    let r:=fun yn k=>R (T.symm (yn,k))
    let u:=fun yn k=>U (T.symm (yn,k))
    ∀ᵐ yn∂τ.map S,∀b χ p:ℝ,∀q o:X,
      (fun h:ℝ=>mass (κ yn) R U b χ p h o*(inner ℝ q o+normal (κ yn) R b χ p h q o))=
      (fun h:ℝ=>mass (ν yn) (r yn) (u yn) b χ p h o*(inner ℝ q o+normal (ν yn) (r yn) b χ p h q o)):=by
  intro S κ ν r u
  have H:=VisitTerminalSamePhysicalFibrePosterior.actual τ T g ht hτ R mR
  filter_upwards [H] with yn hYn
  intro b χ p q o
  funext h
  let U₁:=U ∘ T.symm
  have hU₁:Measurable U₁:=mU.comp T.symm.measurable
  have eU:U₁ ∘ T=U:=funext (fun a=>by simp [U₁])
  have eM:mass (κ yn) R U b χ p h o=mass (ν yn) (r yn) (u yn) b χ p h o:=by
    have H:=(hYn b χ p h o U₁ hU₁).1
    rw [eU] at H
    unfold mass
    exact congrArg (fun x=>ColdStartV13.HeatEquation.prefactor X
      (ColdStartV13.VisitTerminalRowLikelihood.var b χ p h)*x) H
  let F:=fun a:((X×X)×K)=>s b χ p h o q (R (T.symm a))
  have mF:Measurable F:=by
    have c:Continuous (s b χ p h o q : X×X→ℝ):=by
      unfold s ColdStartV13.VisitTerminalKernelContinuity.sp ColdStartV13.VisitTerminalRowLikelihood.residual
      fun_prop
    exact c.measurable.comp (mR.comp T.symm.measurable)
  have eF:F ∘ T=(fun a=>s b χ p h o q (R a)):=funext (fun a=>by simp [F])
  have eN:normal (κ yn) R b χ p h q o=normal (ν yn) (r yn) b χ p h q o:=by
    have H:=(hYn b χ p h o F mF).2
    rw [eF] at H
    exact H
  rw [eM,eN]
end
end ColdStartV13.VisitTerminalMassReadNativeFibre
#print axioms ColdStartV13.VisitTerminalMassReadNativeFibre.actual
