import ColdStartV13.VisitCoefficientJointHessianPrice
import ColdStartV13.VisitCoefficientOmegaPrice
/-! The full physical coefficient of the interpolation and the coefficient
used by the source bracket agree in every retained coordinate and the spare,
including at zero length. Every actual whole-array row is charged to its
own selected table address. -/
namespace ColdStartV13.VisitCoefficientScheduledBank
open Finset Real Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientOmegaPrice
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitActualPathHessianPrice
open ColdStartV13.VisitActualPathPriceExternal ColdStartV13.ClockPathSpareRieszBank
open ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitMomentumRegression ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section
variable {p H d : ℕ}
local notation "X" => Space d

theorem physical_vector (hp : 1≤p) (ζ : Reduction p H) {s t : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (ht : 10≤t) :
    vector (direction p H ζ) (amplitude (normFactor p H ζ) s) t=full (gain t) (retained p H ζ s) := by
  have hn := (norm_sq_bounds hp H ζ).1.ne'
  have hβ : (gain t)^2=t/(1+t) := sq_sqrt (by apply div_nonneg <;> linarith)
  have hs' : clippedLength s=s := by simp only [clippedLength,min_eq_left hs.2,max_eq_right hs.1]
  have hmass : mass (retained p H ζ s)=(s*normFactor p H ζ)^2 := by
    simp only [mass,retained,mul_pow,←mul_sum,normFactor,sq_sqrt (sum_nonneg fun _ _=>sq_nonneg _)]
  funext i
  induction i using Fin.lastCases with
  | cast i =>
    simp only [vector,coeff,full,Fin.lastCases_castSucc,amplitude,hs',direction,retained]
    field_simp [hn]
  | last =>
    simp only [vector,coeff,full,Fin.lastCases_last,amplitude,hs',hβ,hmass,spareVariance]

theorem per_row (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) (s : ℝ)
    (hs : s∈Icc (0:ℝ) (1/16)) (j : C.Idx) :
    let v := direction C.p C.H ζ
    let b := amplitude (normFactor C.p C.H ζ) s
    let w := (C.w t u j).d
    let P := fun x=>Λ.condKernel x
    (∫⁻ x,∫⁻ z,let pp := max 10 z
                let e := full (gain pp) (retained C.p C.H ζ s)
                ∫⁻ y,rowPrice (P x) v b pp C.U C.a w x (C.obs t u j x) y
                  ∂(sourceRetainedJoint (P x) (axis (gain pp) e) (gain pp)).fst
                   ∂bracketMeasure C.L ∂Λ.fst) ≤ C.bank ht u Λ ζ j s := by
  intro v b w P
  unfold ClockScheduledHstarPrice.Data.bank wholeRow
  apply lintegral_mono;intro x
  refine le_trans ?_ (self_le_add_right _ _)
  let A' := C.obs t u j x
  have hA (k : Fin (C.w t u j).size) : Measurable (fun y=>A' y k) :=
    (render_continuous C.frame (reads C.p C.H d) C.p1 _).measurable.comp (measurable_const.prodMk measurable_id)
  have h := bracket (P x) v (normalized_unit C.p1 _ ζ) (amplitude_bound (norm_sq_bounds C.p1 C.H ζ).2 s)
    C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode w (C.gain ht u j) x A' hA C.L
  apply le_of_eq
  refine Eq.trans ?_ h
  apply lintegral_congr;intro z
  dsimp only [v,b,A']
  rw [physical_vector C.p1 ζ hs (le_max_left 10 z)]
end
end ColdStartV13.VisitCoefficientScheduledBank
#print axioms ColdStartV13.VisitCoefficientScheduledBank.per_row
