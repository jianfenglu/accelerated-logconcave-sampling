import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainMaximumReadback
import ColdStartV13.V0808GainChronologicalAngle
import ColdStartV13.InitialBlockJacobian

/-! The terminal root word is the closed endpoint of the entering word,
not an additional length branch. This is equality of the literal
original row, including an arbitrary retained reduction and clock. -/
namespace ColdStartV13.V0808GainChronologicalStarReduce
open Set MeasureTheory ProbabilityTheory
open VisitArrayConditioning
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (reads Reduction embedding normFactor)
open ClockScheduledPathRenderer (initialB initial_at_node amplitude)
open ClockActualSurvivalRows (phasePrices)
open VisitActualPathHessianPrice (pathPotential)
open scoped ContDiff
open InitialBlockJacobian (lastRoot lastRoot_node initialBlock_exact_endpoint)
open InitialBlockCoordinates (initialBlock)
open V0808GainMaximumReadback (Path t₀ rowZ Kpath)
open scoped ENNReal
noncomputable section

variable {d : ℕ}
local notation "X" => Space d
local notation "c" => (1/2:ℝ)

theorem initial_at_half (C : Data d) (x : X) (y : C.Y) :
    initialB C.frame (reads C.p C.H d) 1 (x,y)=
      initialBlock C.frame (x,(reads C.p C.H d).Z y) := by
  have h := initial_at_node C.frame (reads C.p C.H d) (x,y) (lastRoot C.p)
  rw [lastRoot_node,initialBlock_exact_endpoint C.frame C.p1] at h
  exact (smul_right_injective X (by norm_num : c≠0)) (add_left_cancel h)

/-- Exact equality of the observed centers before the Hessian, score
or precision integral is formed. Both words have the same length one. -/
theorem observe (C : Data d) (t : ℝ) (u : C.ClockChoice) :
    C.obs t u (some none) = C.obs c u none := by
  funext x y i
  change initialBlock C.frame (x,(reads C.p C.H d).Z y)=
    initialB C.frame (reads C.p C.H d) (2*c) (x,y)
  rw [show 2*c=1 by norm_num]
  exact (initial_at_half C x y).symm

theorem price (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) c)
    (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (s : ℝ) :
    C.Z ht u Λ ζ (some none) s=C.Z (show c∈Icc (0:ℝ) c by norm_num) u Λ ζ none s := by
  let w : Fin 1→ℝ := fun _=>c
  have hW : ContDiff ℝ 2 (pathPotential C.U C.a w) := C.reg ht u (some none)
  let value := fun A : X→C.Y→Fin 1→X=>
    (phasePrices Λ (embedding C.p C.H ζ)
      (amplitude (normFactor C.p C.H ζ) s) hW A C.L).2
  change value (C.obs t u (some none))=value (C.obs c u none)
  exact congrArg value (observe C t u)

def enterHalf (C : Data d) (r : Path C) : Path C :=
  {r with start:=⟨c,by norm_num⟩,row:=none}

theorem enterHalf_time (C : Data d) (r : Path C) : t₀ C (enterHalf C r)=c := rfl

theorem star_time (C : Data d) (r : Path C) (hr : r.row=some none) : t₀ C r=c := by
  (rw [t₀,hr]; rfl)

theorem star_row (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (r : Path C) (hr : r.row=some none) :
    rowZ C Λ r=rowZ C Λ (enterHalf C r) := by
  funext s
  unfold rowZ
  rw [hr]
  exact price C r.start.property r.clock Λ r.red s

theorem star_Kpath (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (r : Path C) (hr : r.row=some none) :
    Kpath C Λ r=Kpath C Λ (enterHalf C r) := by
  funext s
  exact congrArg ENNReal.toReal (congrFun (star_row C Λ r hr) s)

theorem zero_angle (C : Data d) (r : Path C) (hr : r.row=some none) :
    V0808GainChronologicalAngle.coefficient C r=0 := by
  simp only [V0808GainChronologicalAngle.coefficient,hr]

/-- Transport the whole native receiver row, not only a scalar upper
bound on its maximum. The recipient can choose the actual F/C₀/T
specialization without introducing a new law or coefficient. -/
theorem transfer (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (R : ℝ→(ℝ→ℝ)→Prop) (r : Path C) (hr : r.row=some none)
    (hEnter : ∀ p : Path C,p.row=none → R (t₀ C p) (Kpath C Λ p)) :
    R (t₀ C r) (Kpath C Λ r) := by
  rw [star_time C r hr,star_Kpath C Λ r hr]
  exact hEnter (enterHalf C r) rfl

end
end ColdStartV13.V0808GainChronologicalStarReduce
#assert_standard_axioms ColdStartV13.V0808GainChronologicalStarReduce.observe
#assert_standard_axioms ColdStartV13.V0808GainChronologicalStarReduce.price
#assert_standard_axioms ColdStartV13.V0808GainChronologicalStarReduce.star_Kpath
#assert_standard_axioms ColdStartV13.V0808GainChronologicalStarReduce.transfer
