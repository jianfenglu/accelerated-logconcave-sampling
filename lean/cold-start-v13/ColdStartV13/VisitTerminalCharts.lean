import ColdStartV13.VisitTerminalNativeBudget
import ColdStartV13.VisitCoefficientQuietDirections
namespace ColdStartV13.VisitTerminalCharts
open MeasureTheory InformationTheory ProbabilityTheory Set Filter Real
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientQuietDirections ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitTerminalPhysicalPath ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientMaterialLaw ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientBlockExtraction
open private block from ColdStartV13.VisitCoefficientMaterialLaw
noncomputable section
variable {n H d : ℕ}

def clip (b t : ℝ) := max 0 (min t b)
theorem clip_mem {b : ℝ} (hb : 0≤b) (t : ℝ) : clip b t∈Icc 0 b :=
  ⟨le_max_left _ _,max_le hb (min_le_right _ _)⟩
theorem clip_eq {b t : ℝ} (h : t∈Icc 0 b) : clip b t=t :=
  (congrArg (max 0) (min_eq_left h.2)).trans (max_eq_right h.1)
theorem clip_meas (b : ℝ) : Measurable (clip b) := measurable_const.max (measurable_id.min measurable_const)
def localChart (ζ : Reduction n H) (j : Fin (size n H)) (θ : ℝ) : Reduction n H :=
  atReduction ζ j ⟨clip 1 θ,clip_mem (by norm_num) θ⟩

theorem local_chart_meas (ζ : Reduction n H) (j : Fin (size n H)) (s : ℝ) (k) :
    Measurable (fun θ=>retained n H (localChart ζ j θ) s k) := by
  have he (θ : ℝ) : retained n H (localChart ζ j θ) s =
      localRetained ζ j s (clip 1 θ) := (local_is_reduction ζ j ⟨clip 1 θ,clip_mem (by norm_num) θ⟩ s).symm
  simp only [he,localRetained]
  by_cases hh : k=active j <;> simp only [hh,ite_true,ite_false]
  · exact (clip_meas 1).mul_const _
  · exact measurable_const

theorem inactive (ζ : Reduction n H) (j : Fin (size n H)) :
    dir (start ζ j) (active j)=0 ∧ dir (start ζ j) (noise j)=0 := by
  constructor
  · simp [dir,direction,active_read,reduced,start,atReduction]
  · simp only [dir,direction,noise,bare,Fin.cases_succ,Fin.addCases_right,zero_div]

def supported (j : Fin (size n H)) (w : ArraySpace (Total n H) d) : Prop :=
  quiet j (ins w)
theorem support_zero (ζ : Reduction n H) (j : Fin (size n H))
    (w : ArraySpace (Total n H) d) (hw : supported j w) (k : Fin (Total n H)) :
    dir (start ζ j) k=0 ∨ block w k=0 := by
  by_cases hg : k=active j
  · exact Or.inl (hg ▸ (inactive ζ j).1)
  by_cases hn : k=noise j
  · exact Or.inl (hn ▸ (inactive ζ j).2)
  right
  have hh := hw k hg hn
  ext i
  have hcoord := congrArg (fun z : Space d=>z i) hh
  change w (k,i)=0
  simpa only [readBlock_apply,ins_read,PiLp.zero_apply] using hcoord

theorem supported_adj (j : Fin (size n H)) (w : ArraySpace (Total n H) d) (v)
    (h : ins w=(localP j).adjoint v) : supported j w := by
  unfold supported
  rw [h]
  exact adj_quiet j v

end
end ColdStartV13.VisitTerminalCharts
#print axioms ColdStartV13.VisitTerminalCharts.support_zero
#print axioms ColdStartV13.VisitTerminalCharts.local_chart_meas
