import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitNativeTraceRead
import ColdStartV13.RelativeDeBruijn
import ColdStartV13.VisitComplementDensity

/-! Thin input adapter for the original conditional Haar law. No need to
import the broad side-log derivative package merely to identify the held
position derivative: equality of the two continuous densities gives the
pointwise logarithm before differentiating. -/
namespace ColdStartV13.V0808InitialHeldConditional
open Filter MeasureTheory ProbabilityTheory
open scoped Gradient ENNReal
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift lift_apply)
open ColdStartV13.VisitSparePhysical (basis basis_adjoint)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos)
open ColdStartV13.HeatEquation (density gaussian_density_contDiff_pos)
open ColdStartV13.RelativeDeBruijn (densityLaw)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => (X×X)

private theorem sameDensity {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [SigmaFinite μ] [μ.IsOpenPosMeasure]
    (f g : E→ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf₀ : ∀x,0≤f x) (hg₀ : ∀x,0≤g x)
    (h : densityLaw μ f=densityLaw μ g) : f=g := by
  have he := (withDensity_eq_iff_of_sigmaFinite (μ:=μ)
    hf.measurable.ennreal_ofReal.aemeasurable hg.measurable.ennreal_ofReal.aemeasurable).mp h
  apply Measure.eq_of_ae_eq (μ:=μ) _ hf hg
  filter_upwards [he] with x hx
  have hr := congrArg ENNReal.toReal hx
  exact (ENNReal.toReal_ofReal (hf₀ x)).symm.trans (hr.trans (ENNReal.toReal_ofReal (hg₀ x)))

theorem actual (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (i j : Fin n) (hij : i≠j) (t : ℝ) (f : (X×A)→ℝ)
    (hf : Continuous f) (hpos : ∀y,0<f y) (Y : A) {B : ℝ} (hB : 0<B)
    (upper : S→ℝ) (x : X) :
    let R := lift (d:=d) (basis i)
    let L := lift (d:=d) (basis j)
    let v := readBlock j Y
    let a := Y-L v
    let q := fun y : S=>f (y.1,a+L y.2)/B
    let γ := fun y : S=>density P r (y.1+t • R.adjoint a)*stdDensity y.2
    let μ := (volume : Measure X).prod volume
    Continuous (fun y=>γ y*Real.exp (upper y)) →
    densityLaw μ q=densityLaw μ (fun y=>γ y*Real.exp (upper y)) →
    gradient (fun w=>upper (w,v)) x=
      gradient (fun w=>Real.log ((f (w,Y)/B)/(density P r (w+t • R.adjoint Y)*stdDensity v))) x := by
  intro R L v a q γ μ hU hLaw
  have hc : Continuous q :=
    (hf.comp (continuous_fst.prodMk (continuous_const.add (L.continuous.comp continuous_snd)))).div_const _
  have hp (y : S) : 0<γ y :=
    mul_pos ((gaussian_density_contDiff_pos P hr).2 _) (stdDensity_pos _)
  have hEq := sameDensity μ q (fun y=>γ y*Real.exp (upper y)) hc hU
    (fun y=>(div_pos (hpos _) hB).le) (fun y=>(mul_pos (hp y) (Real.exp_pos _)).le) hLaw
  have hCross : R.adjoint (L v)=0 := by
    ext k
    change (lift (basis i)).adjoint (lift (basis j) v) k=(0:X) k
    rw [basis_adjoint,lift_apply]
    simp [basis,hij]
  have hShift : R.adjoint a=R.adjoint Y := by
    change R.adjoint (Y-L v)=R.adjoint Y
    rw [map_sub,hCross,sub_zero]
  have hRow : a+L v=Y := sub_add_cancel Y (L v)
  have hUpper : (fun u=>upper (u,v))=
      (fun u=>Real.log ((f (u,Y)/B)/(density P r (u+t • R.adjoint Y)*stdDensity v))) := by
    funext u
    have hx := congrFun hEq (u,v)
    have hl : upper (u,v)=Real.log (q (u,v)/γ (u,v)) := by
      rw [hx,mul_div_cancel_left₀ (Real.exp (upper (u,v))) (hp (u,v)).ne',Real.log_exp]
    rw [hl]
    change Real.log ((f (u,a+L v)/B)/(density P r (u+t • R.adjoint a)*stdDensity v))=_
    rw [hRow,hShift]
  rw [hUpper]

end
end ColdStartV13.V0808InitialHeldConditional
#assert_standard_axioms ColdStartV13.V0808InitialHeldConditional.actual
#print axioms ColdStartV13.V0808InitialHeldConditional.actual
