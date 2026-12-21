import ColdStartV13.V0903ClockPhysicalReadSame
import ColdStartV13.V0903ClockRemainderObservedBracket

namespace ColdStartV13.V0903ClockRemainderNativeBracket
open Real Set MeasureTheory ProbabilityTheory
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State)
open VisitNativeTraceRead (peek)
open VisitTerminalRankLift (gain)
open VisitTerminalPaddedFrame (act ncol)
open VisitTerminalProjectedLaw (cost)
open V0903ClockRemainderSpare (high yrow nrow orow)
open V0903TimePhysicalKL (fullRead)
open OuterTableColumns (bracketMeasure)
open VisitPrecisionAverage (endPoint)
open scoped ENNReal
noncomputable section
variable {d m:ℕ}
local notation "X" => Space d
local notation "A" => State d (m+1)
local notation "W" => VisitTerminalComplementLift.vec (Option (Fin (m+1))×Fin d)
local notation "γ" => stdGaussian X

/-- Precision averaging on the exact fullRead used by the physical
continuity equation. The column derivative is differentiated on the
original η-path, not separately on each precision fibre. -/
theorem actual (μ:Measure A)[IsProbabilityMeasure μ]
    (η:ℝ→Fin m→ℝ)(a:Fin m→ℝ)(lin:η=fun t j=>t*a j)
    (ha:VisitCoefficientPhysicalPath.mass a≤2)(i:Fin m)
    {s:ℝ}(hs:s∈Icc (0:ℝ) (1/16))
    (R E:A→W)(mR:Measurable R)(mE:Measurable E)(iR:MemLp R 2 μ)(iE:MemLp E 2 μ)
    (L S₀:ℝ)(hL:1≤L)(hS:0≤S₀)(Ω:ℝ→ℝ≥0∞):
    let Y:=fun y:A=>y.1
    let D:=fun y:A=>fun j:Fin m=>peek j.castSucc y
    let Z:=peek (d:=d) (Fin.last m)
    let e:=fun t=>act (η t)
    let n:=fun t=>ncol (η t) i
    let U:=fun p (f:A→W)=>cost (μ.prod γ) (high Y D Z (η s) p) (fun z=>f z.1)
    let G:=fun p (f:A→X)=>cost ((μ.prod γ).prod γ) (fullRead (η s) i (gain p)) (fun z=>f z.1.1)
    (∀p∈Icc 10 (endPoint L+2),ENNReal.ofReal (U p R+U p E)≤Ω p) →
    (∀p∈Icc 10 (endPoint L+2),Ω p≤ENNReal.ofReal ((2:ℝ)^(20*L)*S₀)) →
    (∫⁻p,ENNReal.ofReal (G p (yrow (η s) i R E)+G p (nrow (η s) i (deriv n s) R E)+
      G p (orow (η s) (deriv e s) p R E)) ∂bracketMeasure L)≤
      ENNReal.ofReal (60*exp 2)*((∫⁻p,Ω p ∂bracketMeasure L)+ENNReal.ofReal ((2:ℝ)^(-4*L)*S₀)):=by
  intro Y D Z e n U G point cap
  subst η
  have b:=V0903ClockRemainderObservedBracket.dominated μ Y measurable_fst D
    (Measurable.of_eval (fun j:Fin m=>(peek j.castSucc).continuous.measurable))
    Z Z.continuous.measurable a i hs ha R E mR mE iR iE L S₀ hL hS Ω
  dsimp only at b
  have positive:∀ᵐp ∂bracketMeasure L,0<p:=by
    have h:∀ᵐp ∂bracketMeasure L,p∈Ioc 10 (endPoint L):=by
      dsimp only [bracketMeasure]
      exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
    exact h.mono (fun _ hp=>lt_trans (by norm_num) hp.1)
  apply le_trans _ (b point cap)
  apply lintegral_mono_ae
  filter_upwards [positive] with p hp
  dsimp only [G]
  rw [V0903ClockPhysicalReadSame.actual (fun j=>s*a j) i hp]
end
end ColdStartV13.V0903ClockRemainderNativeBracket
#assert_standard_axioms ColdStartV13.V0903ClockRemainderNativeBracket.actual
