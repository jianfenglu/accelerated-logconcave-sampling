import ColdStartV13.VisitTerminalBetaFlatWeakJoin
import ColdStartV13.VisitTerminalBetaFlatWeakVectorField
import ColdStartV13.VisitTerminalBetaCompactCEWeak
import ColdStartV13.VisitTerminalBetaFlatTrueMoments

namespace ColdStartV13.VisitTerminalBetaFlatCEWeakActual
open Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped RealInnerProductSpace
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitTerminalComplementLift (vec)
open ColdStartV13.VisitTerminalBetaReadVelocity (row)
open ColdStartV13.VisitTerminalBetaRowNormal (betaPath betaSpeed)
open ColdStartV13.VisitTerminalBetaFlatWeakFrame (Tape Obs dir line read)
open ColdStartV13.VisitTerminalBetaFlatWeakScore (source)
open ColdStartV13.VisitTerminalBetaFlatWeakVectorField (field signed)
open ColdStartV13.VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
noncomputable section

variable {I J Y : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- Exact beta weak drift on the single original old flat law:
the true beta trajectory speed and the conditional original old
z₁−β⁻²F have the same compact vector test. No position component
is introduced, and both old and observed readouts are unchanged. -/
theorem actual (m : Measure (Y×vec (I×J))) [m.IsAddHaarMeasure] (hm : HasGaussianMass m)
    (f : Y×vec (I×J)→ℝ) (hf : TameRatio f 1) (hp : ∀x,0<f x)
    [IsFiniteMeasure (densityLaw m f)]
    (n l e : vec I) (b : ℝ)
    (he : inner ℝ e n=0) (hl : inner ℝ l n=0)
    (hV : 0<1-inner ℝ (row e (e-l) b) (row e (e-l) b))
    (φ : Obs Y J→ℝ) (hφ : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) :
    let μ := (densityLaw m f).prod (stdGaussian (vec J))
    let T := read (Y:=Y) (J:=J) n (betaPath e (e-l) b)
    let R := line (Y:=Y) (J:=J) (betaSpeed e (e-l) b)
    let Z := fun x : Tape Y I J=>field f x l-(b^2)⁻¹ • field f x (e-l)
    (∫x,fderiv ℝ φ (T x) ((0,0),R x) ∂μ)=
      (∫x,fderiv ℝ φ (T x) ((0,0),μ[Z|(inferInstance : MeasurableSpace (Obs Y J)).comap T] x) ∂μ) := by
  intro μ T R Z
  obtain ⟨_,hR,hZ₂⟩ := VisitTerminalBetaFlatTrueMoments.actual (J:=J) m hm f hf l e b
  have hZ : Integrable Z μ := hZ₂.integrable (by norm_num)
  let Q : vec J→L[ℝ]Obs Y J :=
    (0 : vec J→L[ℝ]Y×vec J).prod (ContinuousLinearMap.id ℝ (vec J))
  let B := stdOrthonormalBasis ℝ (vec J)
  apply VisitTerminalBetaCompactCEWeak.actual μ (m₁:=(inferInstance : MeasurableSpace (Obs Y J)).comap T) B Q T T.continuous R Z hR hZ φ hφ hs
  intro q ψ hψ hK
  obtain ⟨K,hK⟩ := hK
  let z := fun x : Tape Y I J=>source f x l q-(b^2)⁻¹*source f x (e-l) q
  have hEq : (fun x=>inner ℝ q (Z x))=ᵐ[μ] z :=
    ae_of_all _ (fun x=>signed f x l e b q)
  have hZi : Integrable z μ := ((innerSL ℝ q).integrable_comp hZ).congr hEq
  have hRi : Integrable (fun x=>inner ℝ q (R x)) μ := (innerSL ℝ q).integrable_comp hR
  have H := VisitTerminalBetaFlatWeakJoin.actual m f hf.1 hp n l e b q he hl hV ψ hψ K hK
    hZi hRi
  refine H.trans ?_
  apply integral_congr_ae
  filter_upwards [condExp_congr_ae (m:=(inferInstance : MeasurableSpace (Obs Y J)).comap T) hEq] with x hx
  exact congrArg (fun t : ℝ=>ψ (T x)*t) hx.symm

end
end ColdStartV13.VisitTerminalBetaFlatCEWeakActual
#print axioms ColdStartV13.VisitTerminalBetaFlatCEWeakActual.actual
