import ColdStartV13.V0903ClockRemainderPrice
import ColdStartV13.V0903ClockRemainderBracket
import ColdStartV13.VisitTerminalActualPrecisionPrice

/-! The real precision-integrated three-row clock remainder on the
original lower/upper observations. Measurability of the upper budget
comes from the fixed old marks' genuine conditional kernels, never an
unproved Borel selection of a smooth upper likelihood. -/
namespace ColdStartV13.V0903ClockRemainderObservedBracket
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitTerminalPaddedFrame (act ncol)
open ColdStartV13.VisitTerminalComplementLift (vec)
open ColdStartV13.VisitTerminalProjectedLaw (cost)
open ColdStartV13.VisitCoefficientPhysicalPath (mass)
open ColdStartV13.V0903ClockRemainderSpare (high low yrow nrow orow)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open scoped ENNReal
noncomputable section
variable {A S:Type*}[MeasurableSpace A][MeasurableSpace S][MeasurableSpace.CountablyGenerated S]{d m:ℕ}
local notation "X" => Space d
local notation "W" => vec (Option (Fin (m+1))×Fin d)
local notation "γ" => stdGaussian X

theorem actual (μ:Measure A)[IsProbabilityMeasure μ](Y:A→S)(mY:Measurable Y)
    (D:A→Fin m→X)(mD:Measurable D)(Z:A→X)(mZ:Measurable Z)
    (a:Fin m→ℝ)(i:Fin m){s:ℝ}(hs:s∈Icc (0:ℝ) (1/16))(ha:mass a≤2)
    (R E:A→W)(mR:Measurable R)(mE:Measurable E)(iR:MemLp R 2 μ)(iE:MemLp E 2 μ)
    (L S₀:ℝ)(hL:1≤L)(hS:0≤S₀):
    let η:=fun t:ℝ=>fun j=>t*a j
    let e:=fun t=>act (η t)
    let n:=fun t=>ncol (η t) i
    let O:=fun p=>low Y D Z (η s) i p
    let B:=fun p=>high Y D Z (η s) p
    let G:=fun p (f:A→X)=>cost ((μ.prod γ).prod γ) (O p) (fun z=>f z.1.1)
    let U:=fun p (f:A→W)=>cost (μ.prod γ) (B p) (fun z=>f z.1)
    (∀p∈Icc 10 (endPoint L+2),U p R+U p E≤(2:ℝ)^(20*L)*S₀) →
    (∫⁻p,ENNReal.ofReal (G p (yrow (η s) i R E)+G p (nrow (η s) i (deriv n s) R E)+
      G p (orow (η s) (deriv e s) p R E)) ∂bracketMeasure L)≤
      ENNReal.ofReal (60*exp 2*((∫p,U p R+U p E ∂bracketMeasure L)+(2:ℝ)^(-4*L)*S₀)):=by
  intro η e n O B G U cap
  have mB:Measurable (fun z:ℝ×(A×X)=>B z.1 z.2):=
    VisitTerminalCalibratedDirect.measurable_hi Y mY D mD Z mZ (η s)
  have mU(f:A→W)(mf:Measurable f)(ifn:MemLp f 2 μ):Measurable (fun p=>U p f):=
    VisitTerminalPricedMeasurable.squared (μ.prod γ) _ mB (fun z=>f z.1)
      (mf.comp measurable_fst) ((ifn.comp_fst γ).integrable (by norm_num))
  have nu(p:ℝ)(f:A→W):0≤U p f:=integral_nonneg (fun _=>sq_nonneg _)
  apply V0903ClockRemainderBracket.shift L hL hS (fun p=>U p R+U p E)
    ((mU R mR iR).add (mU E mE iE)) (fun p=>add_nonneg (nu p R) (nu p E)) cap
  intro p hp
  exact ENNReal.ofReal_le_ofReal (V0903ClockRemainderPrice.actual μ Y mY D mD Z mZ a i hs ha R E
    mR mE iR iE hp.1.le)

/-- The precision integrated true lower g bill is paid by any upper nonnegative Ω satisfying the original pointwise comparison and endpoint bound; Ω itself need not be Borel in the chosen smooth witnesses. -/
theorem dominated (μ:Measure A)[IsProbabilityMeasure μ](Y:A→S)(mY:Measurable Y)
    (D:A→Fin m→X)(mD:Measurable D)(Z:A→X)(mZ:Measurable Z)
    (a:Fin m→ℝ)(i:Fin m){s:ℝ}(hs:s∈Icc (0:ℝ) (1/16))(ha:mass a≤2)
    (R E:A→W)(mR:Measurable R)(mE:Measurable E)(iR:MemLp R 2 μ)(iE:MemLp E 2 μ)
    (L S₀:ℝ)(hL:1≤L)(hS:0≤S₀)(Ω:ℝ→ℝ≥0∞):
    let η:=fun t:ℝ=>fun j=>t*a j
    let e:=fun t=>act (η t)
    let n:=fun t=>ncol (η t) i
    let O:=fun p=>low Y D Z (η s) i p
    let B:=fun p=>high Y D Z (η s) p
    let G:=fun p (f:A→X)=>cost ((μ.prod γ).prod γ) (O p) (fun z=>f z.1.1)
    let U:=fun p (f:A→W)=>cost (μ.prod γ) (B p) (fun z=>f z.1)
    (∀p∈Icc 10 (endPoint L+2),ENNReal.ofReal (U p R+U p E)≤Ω p) →
    (∀p∈Icc 10 (endPoint L+2),Ω p≤ENNReal.ofReal ((2:ℝ)^(20*L)*S₀)) →
    (∫⁻p,ENNReal.ofReal (G p (yrow (η s) i R E)+G p (nrow (η s) i (deriv n s) R E)+
      G p (orow (η s) (deriv e s) p R E)) ∂bracketMeasure L)≤
      ENNReal.ofReal (60*exp 2)*((∫⁻p,Ω p ∂bracketMeasure L)+ENNReal.ofReal ((2:ℝ)^(-4*L)*S₀)):=by
  intro η e n O B G U point cap
  have mB:Measurable (fun z:ℝ×(A×X)=>B z.1 z.2):=
    VisitTerminalCalibratedDirect.measurable_hi Y mY D mD Z mZ (η s)
  have mU(f:A→W)(mf:Measurable f)(ifn:MemLp f 2 μ):Measurable (fun p=>U p f):=
    VisitTerminalPricedMeasurable.squared (μ.prod γ) _ mB (fun z=>f z.1)
      (mf.comp measurable_fst) ((ifn.comp_fst γ).integrable (by norm_num))
  have nu(p:ℝ)(f:A→W):0≤U p f:=integral_nonneg (fun _=>sq_nonneg _)
  apply V0903ClockRemainderBracket.dominated L hL hS (fun p=>U p R+U p E)
    ((mU R mR iR).add (mU E mE iE)) (fun p=>add_nonneg (nu p R) (nu p E)) Ω point cap
  intro p hp
  exact ENNReal.ofReal_le_ofReal (V0903ClockRemainderPrice.actual μ Y mY D mD Z mZ a i hs ha R E
    mR mE iR iE hp.1.le)

end
end ColdStartV13.V0903ClockRemainderObservedBracket
#assert_standard_axioms ColdStartV13.V0903ClockRemainderObservedBracket.actual

#assert_standard_axioms ColdStartV13.V0903ClockRemainderObservedBracket.dominated
