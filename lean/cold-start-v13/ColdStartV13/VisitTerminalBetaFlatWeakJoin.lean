import ColdStartV13.VisitTerminalBetaFlatWeakMark
import ColdStartV13.VisitTerminalBetaWeakZeroTest
import ColdStartV13.VisitTerminalBetaFlatFreshLaw

namespace ColdStartV13.VisitTerminalBetaFlatWeakJoin
open Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitTerminalComplementLift (vec)
open ColdStartV13.VisitTerminalBetaReadVelocity (row)
open ColdStartV13.VisitTerminalBetaRowNormal (betaPath betaSpeed)
open ColdStartV13.VisitTerminalBetaFlatWeakFrame (Tape Obs dir line read)
open ColdStartV13.VisitTerminalBetaFlatWeakScore (source)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity stdDensity_pos
  stdDensity_contDiff stdGaussian_eq_densityLaw)
open scoped ENNReal
noncomputable section
variable {I J Y : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- Compact scalar weak source equality for the same physical flattened
old law and one independent G as the normalized scheduled marginal.
The weighted mark is always the literal old z₁−β⁻²F. -/
theorem actual (m : Measure (Y×vec (I×J))) [m.IsAddHaarMeasure]
    (f : Y×vec (I×J)→ℝ) (hf : ContDiff ℝ 1 f) (hp : ∀x,0<f x)
    [IsFiniteMeasure (densityLaw m f)]
    (n l e : vec I) (b : ℝ) (q : vec J)
    (he : inner ℝ e n=0) (hl : inner ℝ l n=0)
    (hV : 0<1-inner ℝ (row e (e-l) b) (row e (e-l) b))
    (φ : Obs Y J→ℝ) (hφ : ContDiff ℝ 1 φ) (K : ℝ)
    (hK : ∀x,‖φ x‖≤K ∧ ‖fderiv ℝ φ x‖≤K) :
    let μ := (densityLaw m f).prod (stdGaussian (vec J))
    let T := read (Y:=Y) (J:=J) n (betaPath e (e-l) b)
    let R := fun x : Tape Y I J=>inner ℝ q (line (betaSpeed e (e-l) b) x)
    let Z := fun x : Tape Y I J=>source f x l q-(b^2)⁻¹*source f x (e-l) q
    Integrable Z μ → Integrable R μ →
    (∫x,φ (T x)*R x ∂μ)=(∫x,φ (T x)*
      μ[Z|(inferInstance : MeasurableSpace (Obs Y J)).comap T] x ∂μ) := by
  intro μ T R Z hZ hR
  let V : Measure (Tape Y I J) := m.prod (volume : Measure (vec J))
  let : V.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure m _
  let p := pairDensity (E:=vec J) f
  have hμ : μ=densityLaw V p :=
    VisitTerminalBetaFlatFreshLaw.actual m f hf.continuous.measurable (fun x=>(hp x).le)
  let : IsFiniteMeasure (densityLaw V p) := hμ ▸ (inferInstance : IsFiniteMeasure μ)
  have hC : Differentiable ℝ p := (hf.differentiable_one.comp differentiable_fst).mul
    ((stdDensity_contDiff.differentiable (by norm_num)).comp differentiable_snd)
  have hpos (x : Tape Y I J) : 0<p x := mul_pos (hp x.1) (stdDensity_pos x.2)
  let u : Tape Y I J := dir (betaSpeed e (e-l) b) q
  have hd : inner ℝ (e-l) n=0 := by rw [inner_sub_left,he,hl,sub_zero]
  have hT : T u=0 := VisitTerminalBetaFlatWeakFrame.tangent n e (e-l) he hd hV q
  have hScore (x : Tape Y I J) : Z x=fderiv ℝ (log ∘ p) x u+R x :=
    VisitTerminalBetaFlatWeakMark.actual f hf.differentiable_one hp l e b q x
  rw [hμ] at hZ hR ⊢
  exact VisitTerminalBetaWeakZeroTest.actual V p hpos hC T u hT φ hφ K hK R Z hZ hR hScore

end
end ColdStartV13.VisitTerminalBetaFlatWeakJoin
#print axioms ColdStartV13.VisitTerminalBetaFlatWeakJoin.actual
