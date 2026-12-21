import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808OldBracketMeasurable
import ColdStartV13.V0808InitialSourceScoreMatch
import ColdStartV13.V0808InitialHEBReadEquality
import ColdStartV13.VisitParametricRetainedMap
import ColdStartV13.VisitTerminalPhysicalPath
import ColdStartV13.VisitInitialLengthAvPrimitive

/-! The actual old held position score in the native compact tape. Its
physical phase, observed Gaussian fibre and actual normalized tape
are matched exactly. Joint Borel old-score input is exposed for the
separate precision Tonelli bound. -/
namespace ColdStartV13.V0808InitialHeldOldFisherAv
open Set MeasureTheory ProbabilityTheory WithLp ContinuousLinearMap InnerProductSpace
open scoped Gradient ENNReal
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitObservedPhaseWhite (observeMomentum momentumObservedLaw)
open ColdStartV13.V0808OldPositionFisher (prior potential)
open ColdStartV13.V0808InitialSourceScoreMatch (score)
open ColdStartV13.V0808OldBracketL1 (likelihood bracket_probability)
open ColdStartV13.KineticCanonicalFisherHistory (canonicalFisher)
open ColdStartV13.RandomLengthDisintegration (pastLengths)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.VisitInitialLengthAvPrimitive (length_support)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained retained_mass fixed_norm)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitCoefficientSourceBochner (axis axis_unit axis_read)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.V0808InitialHEBRootProduct (zeroLocal)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw)
open ColdStartV13.FisherHeatPointwise (logDensity_contDiff)
open ColdStartV13.VisitParametricRetainedMap (retainingMap retainingMap_apply retainingMap_markov noisy_retainingMap_law)
open private source_read from ColdStartV13.V0808InitialHEBReadEquality
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => (X×X)
local notation "γ" => stdGaussian X

theorem score_borel (C : Data d) (k : ℝ→Joint X→ℝ)
    (hk : Measurable (Function.uncurry k))
    (hs : ∀p≥10,ContDiff ℝ 2 (k p) ∧ (∀v,0<k p v)) :
    Measurable (fun q : ℝ×S=>score (k (max 10 q.1)) (potential C) q.2) := by
  let T : S→Joint X := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  let M := fun (p : ℝ) (z : S)=>Real.log (k (max 10 p) (T z))
  have hP : Measurable (fun q : ℝ×S=>max 10 q.1) := measurable_const.max measurable_fst
  have mT : Measurable T := WithLp.measurable_toLp 2 _
  have mM : Measurable (Function.uncurry M) :=
    Real.measurable_log.comp (hk.comp (hP.prodMk (mT.comp measurable_snd)))
  have hC (p : ℝ) : ContDiff ℝ 2 (M p) := by
    obtain ⟨hkp,hpos⟩ := hs (max 10 p) (le_max_left _ _)
    exact (hkp.log (fun v=>(hpos v).ne')).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.contDiff
  let A := (compL ℝ X S ℝ).flip (inl ℝ X X)
  have mD : Measurable (fun q : ℝ×S=>fderiv ℝ (M q.1) q.2) :=
    V0808BorelSpatialJets.fderiv_joint M mM (fun p=>(hC p).differentiable (by norm_num))
  let : IsProbabilityMeasure (prior C) := (V0808OldPositionFisher.reference C).1
  have hG : Measurable (gradient (potential C)) :=
    (V0808OldPositionFisher.reference C).2.continuous.measurable
  change Measurable (fun q : ℝ×S=>(toDual ℝ X).symm (A (fderiv ℝ (M q.1) q.2)) -
    q.2.1 + gradient (potential C) q.2.1)
  exact (((toDual ℝ X).symm.continuous.measurable.comp
    (A.continuous.measurable.comp mD)).sub measurable_snd.fst).add
    (hG.comp measurable_snd.fst)

def observedFibre (Λ : Measure S) [IsProbabilityMeasure Λ]
    (p : ℝ) (x : X) (F : S→ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ a : S,F (x,precisionGain p • a.1+Real.sqrt (1-(precisionGain p)^2) • a.2)
    ∂((Λ.condKernel x).prod γ)

theorem observed_phase (Λ : Measure S) [IsProbabilityMeasure Λ] (p : ℝ)
    (F : S→ℝ≥0∞) (mF : Measurable F) :
    (∫⁻ x,observedFibre Λ p x F ∂Λ.fst)=
      ∫⁻ a,F a ∂momentumObservedLaw Λ (precisionGain p) (Real.sqrt (1-(precisionGain p)^2)) := by
  let b := precisionGain p
  let σ := Real.sqrt (1-b^2)
  let f : X×S→X := fun q=>b • q.2.1+σ • q.2.2
  have mf : Measurable f := (measurable_snd.fst.const_smul b).add (measurable_snd.snd.const_smul σ)
  let K := Λ.condKernel.prod (Kernel.const X γ)
  let : IsMarkovKernel (retainingMap K f) := retainingMap_markov K mf
  have hL : momentumObservedLaw Λ b σ=Λ.fst ⊗ₘ retainingMap K f := by
    have h := noisy_retainingMap_law Λ.fst Λ.condKernel γ mf
    rw [Λ.disintegrate Λ.condKernel] at h
    exact h
  refine (lintegral_congr fun x=>?_).trans
    ((Measure.lintegral_compProd (μ:=Λ.fst) (κ:=retainingMap K f) mF).symm.trans
      (congrArg (fun m=>∫⁻ a,F a ∂m) hL.symm))
  have mFx : Measurable (fun v : X=>F (x,v)) := mF.comp (measurable_const.prodMk measurable_id)
  have mfx : Measurable (fun a : S=>f (x,a)) := mf.comp (measurable_const.prodMk measurable_id)
  rw [retainingMap_apply K mf,lintegral_map mFx mfx]
  change (∫⁻ a : S,F (x,f (x,a)) ∂((Λ.condKernel x).prod γ))=∫⁻ a : S,F (x,f (x,a)) ∂K x
  rw [Kernel.prod_apply,Kernel.const_apply]

theorem tape_fibre (C : Data d) (Λ : Measure S) [IsProbabilityMeasure Λ]
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (x : X)
    (F : S→ℝ≥0∞) (mF : Measurable F) :
    let b := gain p
    let e := full b (retained C.p C.H (zeroLocal C.p C.H) s)
    (∫⁻ y,F (x,normalizedRead b e y) ∂(sourceRetainedJoint (Λ.condKernel x) (axis b e) b).fst)=
      observedFibre Λ p x F := by
  intro b e
  let μ := Λ.condKernel x
  let J := axis (d:=d) b e
  have hb : 0<b := (precisionGain_bounds hp).1
  have he : (∑ i,(e i)^2)=b^2 := by
    apply fixed_norm
    calc
      _ ≤ s^2*2 := retained_mass C.p1 (zeroLocal C.p C.H) s
      _ ≤ (1:ℝ)/2 := by nlinarith [hs.1,hs.2,mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
      _ ≤ _ := VisitTerminalPhysicalPath.bound hp
  have hJ := axis_unit (d:=d) hb e he
  have mFx : Measurable (fun v : X=>F (x,v)) := mF.comp (measurable_const.prodMk measurable_id)
  have mO : Measurable (fun a : S=>b • a.1+Real.sqrt (1-b^2) • a.2) :=
    (measurable_fst.const_smul b).add (measurable_snd.const_smul (Real.sqrt (1-b^2)))
  rw [←axis_read b e,←lintegral_map mFx J.adjoint.continuous.measurable,source_read μ J b hJ]
  exact lintegral_map (μ:=μ.prod γ) mFx mO

end
end ColdStartV13.V0808InitialHeldOldFisherAv
#assert_standard_axioms ColdStartV13.V0808InitialHeldOldFisherAv.score_borel
#print axioms ColdStartV13.V0808InitialHeldOldFisherAv.score_borel
#assert_standard_axioms ColdStartV13.V0808InitialHeldOldFisherAv.observed_phase
#print axioms ColdStartV13.V0808InitialHeldOldFisherAv.observed_phase
#assert_standard_axioms ColdStartV13.V0808InitialHeldOldFisherAv.tape_fibre
#print axioms ColdStartV13.V0808InitialHeldOldFisherAv.tape_fibre
