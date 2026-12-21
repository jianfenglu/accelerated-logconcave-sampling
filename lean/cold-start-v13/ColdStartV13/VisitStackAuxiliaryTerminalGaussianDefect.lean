import ColdStartV13.VisitTerminalFullArrayPack
import ColdStartV13.VisitFreshPullback
import ColdStartV13.VisitComplementDensity

namespace ColdStartV13.VisitStackAuxiliaryTerminalGaussianDefect
open MeasureTheory ProbabilityTheory Real Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitFreshPullback ColdStartV13.GaussianPosterior
open private gaussianPDF'_pos from ColdStartV13.VisitFreshPullback
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000

private theorem log_diff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (x y : E) :
    Real.log (stdDensity x)-Real.log (stdDensity y)=(‖y‖^2-‖x‖^2)/2 := by
  have h (u : E) : Real.log (stdDensity u)=
      Real.log (((Real.sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E)-‖u‖^2/2 := by
    unfold stdDensity
    rw [Real.log_mul (by positivity [Real.pi_pos]) (Real.exp_pos _).ne',Real.log_exp]
    ring
  rw [h,h]
  ring

theorem energy {d m : ℕ} (y : ArraySpace m d) :
    ‖y‖^2=∑j,‖readBlock j y‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,readBlock_apply]

/-- The Gaussian reference correction of exactly the installed rows.
Padded chronological coordinates outside the true update support cancel
pointwise, before any expectation or further conditioning. -/
theorem actual {d m : ℕ} {I : Type*} [Fintype I]
    (slot : I→Fin m) (hSlot : Function.Injective slot)
    (x y : ArraySpace m d)
    (hOff : ∀ j, j∉Finset.univ.image slot → readBlock j x=readBlock j y) :
    Real.log (stdDensity x)-Real.log (stdDensity y)=
      ∑i,(Real.log (stdDensity (readBlock (slot i) x))-
        Real.log (stdDensity (readBlock (slot i) y))) := by
  classical
  rw [log_diff,energy y,energy x,←Finset.sum_sub_distrib,Finset.sum_div]
  simp_rw [log_diff]
  let F := fun j : Fin m=>(‖readBlock j y‖^2-‖readBlock j x‖^2)/2
  change (∑j,F j)=∑i,F (slot i)
  calc
    _ = ∑j ∈ Finset.univ.image slot,F j := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj=>by simp [F,hOff j hj])
    _ = _ := Finset.sum_image (fun _ _ _ _ he=>hSlot he)
theorem normal_eq {d : ℕ} (x : Space d) : stdDensity x=gaussianPDF' x := by
  simp [stdDensity,gaussianPDF',prefactor,weight]

/-- Group the exact Gaussian log ratio on this native compact chart
as the original root plus all paired W,G labels, while leaving the
unselected original coordinates (including spare) identical. -/
theorem native {p h d : ℕ} (E : B p h d≃B p h d) (x : State d (M p h)) :
    let y := native E x
    let R := fun z : State d (M p h)=>peek (slot (p:=p) (h:=h) none) z
    let P := fun (i : N p h) (z : State d (M p h))=>
      (peek (slot (some (.inl i))) z,peek (slot (some (.inr i))) z)
    Real.log (stdDensity x.2)-Real.log (stdDensity y.2)=
      (Real.log (gaussianPDF' (R x))-Real.log (gaussianPDF' (R y)))+
        ∑i,(Real.log (gaussianPairPDF (P i x))-Real.log (gaussianPairPDF (P i y))) := by
  intro y R P
  have hOut (j : Fin (M p h)) (hj : j∉Finset.univ.image (slot (p:=p) (h:=h))) :
      readBlock j x.2=readBlock j y.2 := by
    have h' (i : Ix p h) : slot i≠j := fun hi=>hj (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)
    have hz := outside j h' (E (pack p h d x)-pack p h d x)
    change peek j x=peek j (x+fill p h d (E (pack p h d x)-pack p h d x))
    rw [map_add,hz,add_zero]
  rw [VisitStackAuxiliaryTerminalGaussianDefect.actual (slot (p:=p) (h:=h)) slot_inj _ _ hOut,
    Fintype.sum_option,Fintype.sum_sum_type]
  simp only [normal_eq]
  have hep (z : Space d×Space d) : Real.log (gaussianPairPDF z)=
      Real.log (gaussianPDF' z.1)+Real.log (gaussianPDF' z.2) := by
    unfold gaussianPairPDF
    exact Real.log_mul (gaussianPDF'_pos _).ne' (gaussianPDF'_pos _).ne'
  simp_rw [hep]
  rw [←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (Real.log (gaussianPDF' (P i x).1)-Real.log (gaussianPDF' (P i y).1))+
    (Real.log (gaussianPDF' (P i x).2)-Real.log (gaussianPDF' (P i y).2))=
    Real.log (gaussianPDF' (P i x).1)+Real.log (gaussianPDF' (P i x).2)-
      (Real.log (gaussianPDF' (P i y).1)+Real.log (gaussianPDF' (P i y).2))
  ring

end
end ColdStartV13.VisitStackAuxiliaryTerminalGaussianDefect
#print axioms ColdStartV13.VisitStackAuxiliaryTerminalGaussianDefect.actual
#print axioms ColdStartV13.VisitStackAuxiliaryTerminalGaussianDefect.native
