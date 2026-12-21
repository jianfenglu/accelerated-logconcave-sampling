import ColdStartV13.VisitCoefficientSplitArray
import ColdStartV13.VisitCoefficientPhysicalPath

namespace ColdStartV13.VisitMeanForceZeroGainRawMarginal
open MeasureTheory ProbabilityTheory Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitProjectionWeights
open ColdStartV13.ClockScheduledPathRenderer
noncomputable section
variable {m d p H : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "Z" => ArraySpace (m+1) d

/-- The zero-active-gain physical axial lift is literally the last
spare insertion, even when the physical reduction weights are arbitrary. -/
theorem original_axis (ζ : Reduction p H) {β : ℝ} (hβ : 0<β) :
    axis (d:=d) β (full β (retained p H ζ 0))=put (m:=Total p H) := by
  have hM : mass (retained p H ζ 0)=0 := by simp [mass,retained]
  ext u a
  rcases a with ⟨j,k⟩
  induction j using Fin.lastCases with
  | last =>
    rw [put_last]
    simp only [axis,lift_apply,full,Fin.lastCases_last,hM,sub_zero,Real.sqrt_sq hβ.le,
      div_self hβ.ne',one_mul]
  | cast j =>
    rw [put_cast]
    simp [axis,lift_apply,full,retained]

/-- For any refreshed momentum, the real separated spare insertion
leaves each of the original active root/local noise rows unchanged. -/
theorem keep_replacement (u : X) (z : Z) :
    keep (replaceProjection (put (m:=m)) u z)=keep z := by
  rw [replaceProjection_split, map_add, erase_last]
  have h0 : keep (put (m:=m) u)=0 := by
    ext ij
    rcases ij with ⟨i,j⟩
    exact put_cast u i j
  rw [h0,add_zero]

/-- Conditional on any original position-side history, the entire
retained raw tape at zero gain is exactly the standard Gaussian in its
original physical labels. The supplied latent read may depend on all of
the history: it is eliminated pointwise, not averaged or assumed independent. -/
theorem with_history {A : Type*} [MeasurableSpace A]
    (ν : Measure (A×X)) [SFinite ν] (obs : A×X→X) (ζ : Reduction p H) {β : ℝ} (hβ : 0<β) :
    let M := Total p H
    let J := axis (d:=d) β (full β (retained p H ζ 0))
    ((ν.prod (stdGaussian (ArraySpace (M+1) d))).map (fun z=>
      (z.1.1,keep (replaceProjection J (obs z.1) z.2))))=
      ν.fst.prod (stdGaussian (ArraySpace M d)) := by
  intro M J
  have hk : Measurable (keep : ArraySpace (M+1) d→ArraySpace M d) :=
    keep.continuous.measurable
  have hkeep : (stdGaussian (ArraySpace (M+1) d)).map keep=stdGaussian (ArraySpace M d) :=
    ins_adj ▸ projection_stdGaussian _ ins_unit
  have heq :
      (fun z : (A×X)×ArraySpace (M+1) d=>
        (z.1.1,keep (replaceProjection J (obs z.1) z.2)))=Prod.map Prod.fst keep := by
    funext z
    change (z.1.1,keep (replaceProjection J (obs z.1) z.2))=(z.1.1,keep z.2)
    rw [show J=put (m:=M) from original_axis ζ hβ,keep_replacement]
  rw [heq,←Measure.map_prod_map ν _ measurable_fst hk]
  exact congrArg (fun N : Measure (ArraySpace M d)=>ν.fst.prod N) hkeep

/-- Marginal-only receiver for the literal finite-precision source law. -/
theorem actual (μ : Measure X) [IsProbabilityMeasure μ] (ζ : Reduction p H)
    {β : ℝ} (hβ : 0<β) :
    let J := axis (d:=d) β (full β (retained p H ζ 0))
    ((sourceRetainedJoint μ J β).fst.map keep)
      = stdGaussian (ArraySpace (Total p H) d) := by
  intro J
  let M := Total p H
  let ν := μ.prod (stdGaussian X)
  let ω := fun y : X×X=>β • y.1+Real.sqrt (1-β^2) • y.2
  let F := fun y : (X×X)×ArraySpace (M+1) d=>(replaceProjection J (ω y.1) y.2,y.1.1)
  have hF : Measurable F := by unfold F ω replaceProjection; fun_prop
  have hK : Measurable (keep : ArraySpace (M+1) d→ArraySpace M d) :=
    keep.continuous.measurable
  change (((ν.prod (stdGaussian (ArraySpace (M+1) d))).map F).map Prod.fst).map keep = _
  rw [Measure.map_map hK measurable_fst,Measure.map_map (hK.comp measurable_fst) hF]
  have hP : Measurable (fun z : (X×X)×ArraySpace (M+1) d=>
      (z.1.1,keep (replaceProjection J (ω z.1) z.2))) := by unfold ω replaceProjection; fun_prop
  have h := congrArg (fun L : Measure (X×ArraySpace M d)=>L.map Prod.snd) (with_history ν ω ζ hβ)
  rw [Measure.map_map measurable_snd hP,Measure.map_snd_prod,measure_univ,one_smul] at h
  exact h
end
end ColdStartV13.VisitMeanForceZeroGainRawMarginal
#print axioms ColdStartV13.VisitMeanForceZeroGainRawMarginal.original_axis
#print axioms ColdStartV13.VisitMeanForceZeroGainRawMarginal.with_history
#print axioms ColdStartV13.VisitMeanForceZeroGainRawMarginal.actual
