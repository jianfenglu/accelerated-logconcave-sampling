import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHEBRootProduct
import ColdStartV13.V0808InitialRawFibreShort
import ColdStartV13.V0808InitialRootReadLaw
import ColdStartV13.V0808OldMomentumIdentity

/-! Literal physical three-read law for the high hEB test, on the
same selected k / E, with the exact normalized conditional momentum.
Use the checked old momentum version A.E.; no fibre continuity
upgrade or arbitrary replacement of that version is assumed. -/
namespace ColdStartV13.V0808InitialHEBReadEquality
open Set Filter MeasureTheory ProbabilityTheory WithLp InnerProductSpace
open scoped ENNReal ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitSparePhysical (observedColumn precisionGain)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.ComparisonTableTree (Frame)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.V0808InitialRawPhase (rawRead rawRead_meas)
open ColdStartV13.V0808ZeroClockProduct (momentum)
open ColdStartV13.V0808InitialRawMomentumBudget (continuous_momentum)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.VisitRankOneGaussian (replaceProjection read_replacement)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw)
open ColdStartV13.VisitRetainedKernelLaw (lowerMomentumKernel lowerMomentumKernel_apply)
open ColdStartV13.VisitFullMomentumHeatScore (normalizedMomentumScore)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitCoefficientReadJets (z normalizedRead z_C1)
open ColdStartV13.ClockScheduledRetainedColumn (Total Reduction)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.V0808InitialHEBRootProduct (rootOnly zeroLocal pricedRead)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open private fibre_eq from ColdStartV13.V0808InitialRawMomentumBudget
noncomputable section
variable {d grid rows : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Q" => (Space d×(Space d×Space d))

private theorem source_read {m : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (J : X→L[ℝ] ArraySpace m d) (β : ℝ)
    (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X) :
    ((sourceRetainedJoint μ J β).fst).map J.adjoint=retainedLaw μ β := by
  rw [V0808InitialRawFibreShort.canonical μ J β]
  rw [Measure.map_map J.adjoint.continuous.measurable (by unfold replaceProjection; fun_prop)]
  have hEq :
      J.adjoint ∘ (fun a : X×ArraySpace m d=>replaceProjection J a.1 a.2)=Prod.fst := by
    funext a
    exact read_replacement J hJ a.1 a.2
  rw [hEq,Measure.map_fst_prod,measure_univ,one_smul]

/-- All nonnegative measurable tests of old X, physical root Gaussian,
and the already selected normalized old momentum have the genuine
compact source product law. No equality of full padded arrays. -/
theorem actual (F : Frame rows q L X) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    {p : ℝ} (hp : 10≤p) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y) :
    let Λ := phaseLaw F depth ξ hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ hist (step+1)).1
    let β := precisionGain p
    let ρ := momentumObservedLaw Λ β (√(1-β^2))
    let n := (paddedRows grid H nw g₁ g₂).length
    let ζ : Fin n→ℝ := rootOnly
    let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let b := observedColumn (spareCompletion η) (Fin.last n) β
    ρ.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    ∀ (E : State d (n+1)≃State d (n+1)), Continuous E → Continuous E.symm →
      let Γ := (rawLaw F depth ξ hist step H nw time g₁ g₂ paths ζ p).map E
      let Z := momentum k β ∘ (rawRead b ∘ E.symm)
      let s := sampleLength (1/16) g₁ g₂
      let R := fun y : State d (n+1)=>((E.symm y).1,(readBlock 0 (E.symm y).2,Z y))
      ∀ φ : Q→ℝ≥0∞,Measurable φ →
        (∫⁻y,φ (R y) ∂Γ)=pricedRead (grid:=grid) H Λ s p φ := by
  intro Λ β ρ n ζ η b hK E hE hi Γ Z s R φ hφ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ hist (step+1)).1
  let J := lift (d:=d) b
  let κ := lowerMomentumKernel Λ.condKernel (-Real.log β)
  let e := full β (retained grid H (zeroLocal grid H) s)
  let T := fun y : State d (n+1)=>φ (y.1,(readBlock 0 y.2,momentum k β (rawRead b y)))
  have hζ (i : Fin n) : 0≤ζ i∧ζ i≤1 := by
    unfold ζ rootOnly
    split_ifs <;> norm_num
  have hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X :=
    VisitActualMixedArrayDensity.actual_mixed_observed_isometry (d:=d) H nw hg g₁ g₂ ζ
      (fun i=>(hζ i).1) (fun i=>(hζ i).2) hp
  have mM := (continuous_momentum k hk hkP β).measurable
  have mT : Measurable T :=
    hφ.comp (measurable_fst.prodMk
      (((readBlock (d:=d) (0:Fin (n+1))).continuous.measurable.comp measurable_snd).prodMk
        (mM.comp (rawRead_meas b))))
  have mR : Measurable (fun y=>φ (R y)) :=
    hφ.comp ((measurable_fst.comp hi.measurable).prodMk
      (((readBlock (d:=d) (0:Fin (n+1))).continuous.measurable.comp
        (measurable_snd.comp hi.measurable)).prodMk
        (mM.comp ((rawRead_meas b).comp hi.measurable))))
  have hRaw := V0808InitialRawFibreShort.actual F depth hξ hist step H nw time hg
    g₁ g₂ paths hpaths ζ (fun i=>(hζ i).1) (fun i=>(hζ i).2) hp T mT
  have hb : 0<β := (precisionGain_bounds hp).1
  have hb₂ : β^2<1 := by
    change (Real.sqrt (p/(1+p)))^2<1
    rw [Real.sq_sqrt (div_nonneg (by linarith) (by linarith)),div_lt_one₀ (by linarith)]
    linarith
  have hb₁ : β≤1 := by nlinarith only [hb₂,sq_nonneg (β-1)]
  let : IsMarkovKernel κ := by
    constructor
    intro x
    change IsProbabilityMeasure (lowerMomentumKernel Λ.condKernel (-Real.log β) x)
    rw [fibre_eq Λ hb hb₁ x]
    let Tβ := fun w : X×X=>β • w.1+Real.sqrt (1-β^2) • w.2
    have mTβ : Measurable Tβ :=
      (measurable_fst.const_smul β).add (measurable_snd.const_smul (Real.sqrt (1-β^2)))
    change IsProbabilityMeasure (((Λ.condKernel x).prod (stdGaussian X)).map Tβ)
    exact (Measure.isProbabilityMeasure_map_iff mTβ.aemeasurable).2 inferInstance
  have hρ : ρ=Λ.fst ⊗ₘ κ := V0808OldMomentumIdentity.disintegration Λ hb hb₁
  have hMom : (fun w=>momentum k β w) =ᵐ[ρ]
      (fun w=>z (Λ.condKernel w.1) β w.2) := by
    have h := V0808OldMomentumIdentity.actual Λ hp k hk hkP hK
    filter_upwards [h] with w hw
    change momentum k β w=(toDual ℝ X).symm (normalizedMomentumScore (Λ.condKernel w.1) p w.2) at hw
    simpa only [normalizedMomentumScore,z,map_smul] using hw
  rw [hρ] at hMom
  have hMomSide := Measure.ae_ae_of_ae_compProd hMom
  unfold Γ
  rw [lintegral_map mR hE.measurable]
  calc
    _ = ∫⁻y,T y ∂rawLaw F depth ξ hist step H nw time g₁ g₂ paths ζ p := by
      apply lintegral_congr
      intro y
      dsimp only [R,Z,T,Function.comp_apply]
      rw [E.symm_apply_apply]
    _ = ∫⁻ x,∫⁻y,T (x,y) ∂(sourceRetainedJoint (Λ.condKernel x) J β).fst ∂Λ.fst := hRaw
    _ = pricedRead (grid:=grid) H Λ s p φ := by
      unfold pricedRead
      apply lintegral_congr_ae
      filter_upwards [hMomSide] with x hx
      let N := (sourceRetainedJoint (Λ.condKernel x) J β).fst
      let N' := (sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst
      have hOne : N.map J.adjoint=κ x :=
        (source_read (Λ.condKernel x) J β hJ).trans (fibre_eq Λ hb hb₁ x).symm
      have hx' : ∀ᵐ y ∂N,momentum k β (x,J.adjoint y)=z (Λ.condKernel x) β (J.adjoint y) :=
        ae_of_ae_map J.adjoint.continuous.measurable.aemeasurable (hOne.symm ▸ hx)
      let A := fun y : ArraySpace (n+1) d=>(readBlock 0 y,J.adjoint y)
      let B := fun y : ArraySpace (Total grid H+1) d=>(readBlock 0 y,normalizedRead β e y)
      let C := fun w : X×X=>φ (x,(w.1,z (Λ.condKernel x) β w.2))
      have mA : Measurable A := (readBlock (d:=d) (0:Fin (n+1))).continuous.measurable.prodMk
        J.adjoint.continuous.measurable
      have mB : Measurable B := (readBlock (d:=d) (0:Fin (Total grid H+1))).continuous.measurable.prodMk
        (normalizedRead β e).continuous.measurable
      have mC : Measurable C := hφ.comp (measurable_const.prodMk (measurable_fst.prodMk
        (((z_C1 (Λ.condKernel x) hb₂).continuous.measurable).comp measurable_snd)))
      have hPair : N.map A=N'.map B :=
        V0808InitialRootReadLaw.actual (Λ.condKernel x) grid H nw hg g₁ g₂ hp
      calc
        _ = ∫⁻y,C (A y) ∂N := by
          apply lintegral_congr_ae
          filter_upwards [hx'] with y hy
          change φ (x,(readBlock 0 y,momentum k β (x,J.adjoint y)))=
            φ (x,(readBlock 0 y,z (Λ.condKernel x) β (J.adjoint y)))
          rw [hy]
        _ = ∫⁻w,C w ∂N.map A := (lintegral_map mC mA).symm
        _ = ∫⁻w,C w ∂N'.map B := by rw [hPair]
        _ = _ := lintegral_map mC mB

end
end ColdStartV13.V0808InitialHEBReadEquality

#assert_standard_axioms ColdStartV13.V0808InitialHEBReadEquality.actual
#print axioms ColdStartV13.V0808InitialHEBReadEquality.actual
