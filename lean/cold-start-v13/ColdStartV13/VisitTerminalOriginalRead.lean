import ColdStartV13.VisitTerminalPhysicalPrice
import ColdStartV13.VisitTerminalNativeRows
import ColdStartV13.VisitTerminalPhysicalWeak
namespace ColdStartV13.VisitTerminalOriginalRead
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitTerminalSpatialMotion ColdStartV13.VisitTerminalReadGeometry
open ColdStartV13.ExponentialSquareMoment ColdStartV13.ComparisonMomentStep
noncomputable section
abbrev Raw (m d:ℕ) := (State d (m+1)×Space d)×Space d
def col {m d:ℕ} (i:Option (Fin (m+1))) : Raw m d→L[ℝ]Space d :=
  match i with
  | none => (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  | some j => (peek j).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))
def bank (m d:ℕ) : Raw m d→L[ℝ](C m→L[ℝ]Space d) :=
  ∑ j:Option (Fin (m+1)),(ContinuousLinearMap.smulRightL ℝ (C m) (Space d) (innerSL ℝ (ax j))).comp (col j)
def pack (m d:ℕ) : Raw m d→L[ℝ]Tape (Space d) (C m) (Space d) :=
  ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))).prod
    ((bank m d).prod (ContinuousLinearMap.snd ℝ _ _))
theorem read_col {m d:ℕ} (i:Option (Fin (m+1))) (x:Raw m d) : bank m d x (ax i)=col i x := by
  simp only [bank,sum_apply,ContinuousLinearMap.comp_apply]
  change (∑j:Option (Fin (m+1)),inner ℝ (ax j) (ax i) • col j x)=_
  simp [axes,ite_smul]
/-- Postchart raw (Y,A',S), untouched independent G0, second independent G; observes
exactly Y,N,O_h, retaining a joint exponential-square moment (and likewise for h-speed). -/
theorem original {m d:ℕ} (μ:Measure (State d (m+1))) [IsProbabilityMeasure μ] (hμ:HasMoment μ)
    (η:Fin m→ℝ) (i:Fin m) (h p:ℝ) :
    let γ := stdGaussian (Space d)
    let ν := (μ.prod γ).prod γ
    let χ := (rho η)⁻¹^2
    let l := ldir η
    let e := act η
    let n := ncol η i
    let T := (read (S:=Space d) (E:=Space d) n (path l e χ p h)).comp (pack m d)
    let V := (line (S:=Space d) (E:=Space d) (speed l e χ p h)).comp (pack m d)
    HasMoment (ν.map (T.prod V)) ∧ (∀x:Raw m d,(T x).1=x.1.1.1) ∧
      (∀x:Raw m d,bank m d x (sp m)=peek (Fin.last m) x.1.1 ∧ bank m d x (gs m)=x.1.2) := by
  intro γ ν χ l e n T V
  have hγ := std_hasMoment (E:=Space d)
  exact ⟨map_lipschitz (T.prod V).lipschitzWith (prod_hasMoment (prod_hasMoment hμ hγ) hγ),
    fun _=>rfl,fun x=>⟨read_col _ x,read_col _ x⟩⟩
end
end ColdStartV13.VisitTerminalOriginalRead
#print axioms ColdStartV13.VisitTerminalOriginalRead.original
