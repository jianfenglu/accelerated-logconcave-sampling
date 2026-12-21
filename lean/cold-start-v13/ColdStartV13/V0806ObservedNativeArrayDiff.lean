import ColdStartV13.V0806ObservedPhysicalScores
import ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw
import ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector
import ColdStartV13.VisitStackAuxiliaryBPZeroPairRatio

/-! On the very same observed chart, the array component subtracted from
the original observed relative likelihood is the *physical* m z_beta,
not an arbitrary unmarked raw score. The position coordinate is untouched. -/
namespace ColdStartV13.V0806ObservedNativeArrayDiff
open Set MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackFullSourceLaw (fitted observedLog rawLog)
open ColdStartV13.VisitStackOriginalWeightedScore (difference dx dA)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open ColdStartV13.VisitStackConditionalReference (heat)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos)
open ColdStartV13.GaussianConvolution (smoothedPotential smoothedPotential_contDiff)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitArrayConditioning (lift)
open ColdStartV13.VisitNativeChronologicalBridge (assignedRadius assignedRadius_pos)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open scoped ENNReal ContDiff
noncomputable section
variable {n m d : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m

theorem source (μ : Measure X) [IsProbabilityMeasure μ] (k : Joint X→ℝ) (c : Fin m→ℝ) :
    rawLog μ (raw k c)=rel (smoothedPotential μ 1) k c := by
  funext x
  have hν : heat μ 1 x.1=Real.exp (-smoothedPotential μ 1 x.1) :=
    VisitStackAuxiliaryBPZeroPairRatio.heat_reference μ zero_lt_one x.1
  change Real.log (raw k c x)-Real.log (heat μ 1 x.1*stdDensity x.2)=_
  rw [hν,Real.log_mul (Real.exp_pos _).ne' (stdDensity_pos x.2).ne',Real.log_exp]
  unfold rel
  ring


theorem raw_smooth (μ : Measure X) [IsProbabilityMeasure μ] (c : Fin m→ℝ)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hPos : ∀w,0<k w) :
    ContDiff ℝ 2 (rawLog μ (raw k c)) := by
  have h0 := VisitAmbientGainPDE.raw_jets k hk hPos c
  have hμ : ContDiff ℝ 2 (smoothedPotential μ 1) := smoothedPotential_contDiff μ zero_lt_one
  have hγ : ContDiff ℝ 2 (stdDensity : A→ℝ) := VisitComplementDensity.stdDensity_contDiff
  rw [source μ k c]
  exact ((h0.1.log (fun y=>(h0.2 y).ne')).add (hμ.comp contDiff_fst)).sub
    ((hγ.log (fun y=>(stdDensity_pos y).ne')).comp contDiff_snd)

def inputPosition (μ : Measure X) (c : Fin m→ℝ) (k : Joint X→ℝ)
    (x : X) (y : A) : X :=
  gradient (fun w=>Real.log (stdDensity w)+smoothedPotential μ 1 w+
    VisitAmbientGainPDE.mid k (w,(lift c).adjoint y)) x

theorem raw_position (μ : Measure X) [IsProbabilityMeasure μ] (c : Fin m→ℝ)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hPos : ∀w,0<k w) (x : X) (y : A) :
    dx (fderiv ℝ (rawLog μ (raw k c)) (x,y))=inputPosition μ c k x y := by
  let F := rawLog μ (raw k c)
  have hf : HasFDerivAt F (fderiv ℝ F (x,y)) (x,y) :=
    ((raw_smooth μ c k hk hPos).differentiable (by norm_num) (x,y)).hasFDerivAt
  have hi : HasFDerivAt (fun w : X=>(w,y)) (ContinuousLinearMap.inl ℝ X A) x :=
    hasFDerivAt_prodMk_left (𝕜:=ℝ) x y
  have he (w : X) : F (w,y)=Real.log (stdDensity w)+smoothedPotential μ 1 w+
      VisitAmbientGainPDE.mid k (w,(lift c).adjoint y) := by
    dsimp only [F]
    rw [source μ k c]
    exact VisitStackAuxiliaryBPNativeRawCovector.form _ k hPos c (w,y)
  change (toDual ℝ X).symm ((fderiv ℝ F (x,y)).comp (ContinuousLinearMap.inl ℝ X A))=_
  let L : X→S := fun w=>(w,y)
  let I : X→L[ℝ]S := ContinuousLinearMap.inl ℝ X A
  have hcomp : HasFDerivAt (F ∘ L) ((fderiv ℝ F (x,y)).comp I) x :=
    HasFDerivAt.comp (𝕜:=ℝ) (f:=L) (g:=F) (f':=I) (g':=fderiv ℝ F (x,y)) x hf hi
  have hPD : fderiv ℝ (fun w : X=>F (w,y)) x=(fderiv ℝ F (x,y)).comp (ContinuousLinearMap.inl ℝ X A) := hcomp.fderiv
  exact (congrArg (fun m : X→L[ℝ]ℝ=>(toDual ℝ X).symm m) hPD.symm).trans
    (congrArg (fun g : X→ℝ=>(toDual ℝ X).symm (fderiv ℝ g x)) (funext he))

theorem actual (μ : Measure X) [IsProbabilityMeasure μ] (R : Radii n) (P : Program X n) (ρ : ℝ)
    (r : Slots m n) (hr : r.rows.Nodup) (e : Tape X n≃Tape X n)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] {p : ℝ} (hp : 10≤p)
    (c : Fin m→ℝ) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hPos : ∀y,0<k y)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    let E := fitted r hr e
    let f := raw k c
    let C := fun j=>precisionGain p*c j
    let D := scale (d:=d) (assignedRadius r R) (fun i=>(assignedRadius_pos r R i).ne')
    ∀ᵐ x ∂Λ.fst,∀ y : A,
      let ν := fderiv ℝ (observedLog μ P ρ r hr e f) (E (x,y))
      let u := inputPosition μ c k x y
      let Z := z (Λ.condKernel x) (precisionGain p) (normalizedRead (precisionGain p) C y)
      V0806ObservedPhysicalScores.cost μ R P ρ r hr e f (E (x,y)) =
        ENNReal.ofReal (‖dx ν-u‖^2+‖D.symm (dA ν-lift C Z)‖^2) := by
  intro E f C D
  have hJ : ContDiff ℝ 1 (smoothedPotential μ 1) :=
    (smoothedPotential_contDiff μ zero_lt_one).of_le (by norm_num)
  filter_upwards [VisitStackAuxiliaryBPNativeRawCovector.actual Λ _ hJ hp c k hk hPos hLaw] with x hx
  intro y ν u Z
  let τ := fderiv ℝ (rawLog μ f) (x,y)
  have he : dA τ=lift C Z := by
    apply ext_inner_right ℝ
    intro v
    change inner ℝ ((toDual ℝ A).symm (τ.comp (ContinuousLinearMap.inr ℝ X A))) v=_
    rw [toDual_symm_apply]
    change fderiv ℝ (rawLog μ (raw k c)) (x,y) (0,v)=_
    rw [source μ k c]
    exact hx y v
  have hd : difference μ P ρ r hr e f (E (x,y))=ν-τ := by
    change ν-fderiv ℝ (rawLog μ f) (E.symm (E (x,y)))=ν-τ
    rw [E.symm_apply_apply]
  have hs : dx (ν-τ)=dx ν-dx τ := by
    unfold dx
    rw [ContinuousLinearMap.sub_comp,map_sub]
  have ha : dA (ν-τ)=dA ν-dA τ := by
    unfold dA
    rw [ContinuousLinearMap.sub_comp,map_sub]
  change ENNReal.ofReal (‖dx (difference μ P ρ r hr e f (E (x,y)))‖^2+
    ‖D.symm (dA (difference μ P ρ r hr e f (E (x,y))))‖^2)=_
  rw [hd,hs,ha,he]
  change ENNReal.ofReal (‖dx ν-dx (fderiv ℝ (rawLog μ (raw k c)) (x,y))‖^2+_)=_
  rw [raw_position μ c k hk hPos x y]


theorem measurable_cost (μ : Measure X) (R : Radii n) (P : Program X n) (ρ : ℝ)
    (r : Slots m n) (hr : r.rows.Nodup) (e : Tape X n≃Tape X n)
    (hI : Measurable (fitted r hr e).symm) (f : S→ℝ) :
    Measurable (V0806ObservedPhysicalScores.cost μ R P ρ r hr e f) := by
  let D := scale (d:=d) (assignedRadius r R) (fun i=>(assignedRadius_pos r R i).ne')
  let q := difference μ P ρ r hr e f
  have hq : Measurable q := (measurable_fderiv ℝ (observedLog μ P ρ r hr e f)).sub
    ((measurable_fderiv ℝ (rawLog μ f)).comp hI)
  let Q := (compL ℝ X S ℝ).flip (ContinuousLinearMap.inl ℝ X A)
  let B := (compL ℝ A S ℝ).flip (ContinuousLinearMap.inr ℝ X A)
  have hx : Measurable (fun y=>dx (q y)) :=
    (toDual ℝ X).symm.continuous.measurable.comp (Q.continuous.measurable.comp hq)
  have ha : Measurable (fun y=>dA (q y)) :=
    (toDual ℝ A).symm.continuous.measurable.comp (B.continuous.measurable.comp hq)
  exact ((hx.norm.pow_const 2).add ((D.symm.continuous.measurable.comp ha).norm.pow_const 2)).ennreal_ofReal

open VisitStackAuxiliaryFixedLengthObservedLaw (observed compact_integral)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFullLabels (M)
open ClockScheduledRetainedColumn (Reduction)
open VisitRetainedArrayBayes (sourceRetainedJoint)

/-- The physical two-score bill evaluated on the *original* distribution of the
observed full compact array. The second relative score subtracts the actual
conditional momentum read, not a generic input covector. -/
theorem integrated {grid H h : ℕ} (hg : 1≤grid) (height : H=h+1)
    (μ : Measure X) [IsProbabilityMeasure μ] (R : Radii n) (P : Program X n) (ρ : ℝ)
    (r : Slots (M grid h) n) (hr : r.rows.Nodup) (e : Tape X n≃Tape X n)
    (hE : Measurable (fitted r hr e)) (hI : Measurable (fitted r hr e).symm)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction grid H)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hPos : ∀y,0<k y)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    let c := column (height ▸ ζ : Reduction grid (h+1)) s p
    let E := fitted r hr e
    let f := raw k c
    let β := precisionGain p
    let C := fun j=>β*c j
    let D := scale (d:=d) (assignedRadius r R) (fun i=>(assignedRadius_pos r R i).ne')
    (∫⁻w,V0806ObservedPhysicalScores.cost μ R P ρ r hr e f w ∂observed Λ ζ s p height E)=
      ∫⁻x,(∫⁻y, (let ν := fderiv ℝ (observedLog μ P ρ r hr e f) (E (x,y));
                  let u := inputPosition μ c k x y;
                  let Z := z (Λ.condKernel x) β (normalizedRead β C y);
                  ENNReal.ofReal (‖dx ν-u‖^2+‖D.symm (dA ν-lift C Z)‖^2))
          ∂(sourceRetainedJoint (Λ.condKernel x) (lift c) β).fst) ∂Λ.fst := by
  intro c E f β C D
  rw [compact_integral Λ hg ζ hs hp height E hE _ (measurable_cost μ R P ρ r hr e hI f)]
  refine lintegral_congr_ae ?_
  filter_upwards [actual μ R P ρ r hr e Λ hp c k hk hPos hLaw] with x hx
  exact lintegral_congr (fun y=>hx y)


/-- The term commonly expressed as a single scaled-gradient norm is exactly
the original score pair. The regularity of the old relative score is proved
from the actual likelihood rather than supplied. -/
theorem from_scaled (μ : Measure X) [IsProbabilityMeasure μ] (R : Radii n) (P : Program X n) (ρ : ℝ)
    (r : Slots m n) (hr : r.rows.Nodup) (e : Tape X n≃Tape X n)
    (j : Fin (n+1)→Tape X n→ℝ) (hj : VisitStackActualReferenceProduct.Book μ R P ρ e j)
    (hρ : 0<ρ) (hI : Measurable (fitted r hr e).symm) (c : Fin m→ℝ)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hPos : ∀y,0<k y) (Γ : Measure S) :
    (∫⁻w,ENNReal.ofReal (‖VisitStackFullSourceLaw.scaledScore μ R P ρ r hr e (raw k c) w‖^2)
      ∂Γ.map (VisitStackFullLagPrice.undo r R).symm)=
    ∫⁻y,V0806ObservedPhysicalScores.cost μ R P ρ r hr e (raw k c) y ∂Γ := by
  have h0 := VisitAmbientGainPDE.raw_jets k hk hPos c
  have hR := raw_smooth μ c k hk hPos
  exact V0806ObservedPhysicalScores.actual μ R P ρ r hr e j hj hρ hI (raw k c) h0.2 hR Γ

end
end ColdStartV13.V0806ObservedNativeArrayDiff
#assert_standard_axioms ColdStartV13.V0806ObservedNativeArrayDiff.actual
#print axioms ColdStartV13.V0806ObservedNativeArrayDiff.actual

#assert_standard_axioms ColdStartV13.V0806ObservedNativeArrayDiff.integrated
#print axioms ColdStartV13.V0806ObservedNativeArrayDiff.integrated

#assert_standard_axioms ColdStartV13.V0806ObservedNativeArrayDiff.from_scaled

#assert_standard_axioms ColdStartV13.V0806ObservedNativeArrayDiff.raw_position
