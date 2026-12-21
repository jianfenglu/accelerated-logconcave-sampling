import ColdStartV13.VisitRecoordinateMarginal

namespace ColdStartV13.VisitActualTameRetained
open Set MeasureTheory ProbabilityTheory ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTraceExtension
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitArrayConditioning ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.VisitStackPriceCalculus ColdStartV13.VisitTameChartDensity
open ColdStartV13.VisitFiniteGaussianProjection ColdStartV13.VisitActualRawGaussianBounds
open ColdStartV13.VisitActualNativeAncestralChart ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitSpareRead ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.RelativeDeBruijn ColdStartV13.PrefixCoordinates
open ColdStartV13.VisitFiniteGaussianMarginalLaw ColdStartV13.VisitRecoordinateMarginal
open ColdStartV13.VisitFullArrayTameDensity
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1300000

theorem rawLaw_probability {grid rows d : ℕ} {q L : ℝ} (F : Frame rows q L (Space d))
    (depth : ℕ) (ξ : ℝ) (history : ℕ → ℝ×ℝ) (jstep H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw → List (Edge grid))
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length → ℝ) (p : ℝ) :
    IsProbabilityMeasure (rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p) := by
  let μ := phaseLaw F depth ξ history (jstep+1)
  let : IsProbabilityMeasure μ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let ρ := μ.map (Prod.swap : Space d×Space d → Space d×Space d)
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let tags := actualMixedTags H time g₁ g₂ paths
  let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
  let e := spareCompletion η
  let β := precisionGain p
  let j := Fin.last (paddedRows grid H nw g₁ g₂).length
  let a := spareGain e j β
  let Q := lift (d:=d) e
  let J := lift (d:=d) (basis j)
  let Y := fun z : (Space d×Space d)×(Realization d×Space d) =>
    (z.1.2,attenuateSample Q J a (√(1-a^2)) z.1.1 (taggedArray tags z.2.1,z.2.2))
  have hY : Measurable Y := by
    let n := (paddedRows grid H nw g₁ g₂).length
    let Lr := fun z : (Space d×Space d)×(ArraySpace (n+1) d×Space d) =>
      (z.1.2,attenuateSample Q J a (√(1-a^2)) z.1.1 z.2)
    have hc : Continuous Lr := by unfold Lr attenuateSample replaceProjection; fun_prop
    let K := fun z : (Space d×Space d)×(Realization d×Space d) =>
      (z.1, taggedArray (d:=d) tags z.2.1,z.2.2)
    have hK : Measurable K := measurable_fst.prodMk
      (((taggedArray_measurable (d:=d) tags).comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
    exact hc.measurable.comp hK
  exact (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2
    (inferInstance : IsProbabilityMeasure (ρ.prod ((baseMeasure d).prod (stdGaussian (Space d)))))

private theorem tame_law_integrable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [MeasurableSpace S] [BorelSpace S] (μ : Measure S) (g : S→ℝ) {k : ℕ}
    (hg : TameRatio g k) (hf : (densityLaw μ g) Set.univ < ∞) : Integrable g μ := by
  obtain ⟨hD,_,L,_,b,_,_,hL,_,_,_,_,hLow,_⟩ := hg
  have hp (x : S) : 0 ≤ g x := (mul_nonneg hL.le (Real.exp_nonneg _)).trans (hLow x)
  refine ⟨hD.continuous.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm,show (fun x => ENNReal.ofReal ‖g x‖) =
    (fun x => ENNReal.ofReal (g x)) from funext (fun x => by rw [Real.norm_of_nonneg (hp x)])]
  simpa only [densityLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] using hf

private theorem reindex_probability {d n m : ℕ} (h : n=m) (μ : Measure (State d n))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (reindex h μ) := by
  subst m
  change IsProbabilityMeasure μ
  infer_instance

/-- Finite retained subfamilies of the literal transported law use
their actual marginal, with two-sided Gaussian bounds and a linear
relative density derivative ratio in the retained coordinates. -/
theorem actual_full_endpoint_tame_retained {d A K s : ℕ} {κ : ℝ}
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s) (hCut : A^2 ≤ K)
    {U : Space d → ℝ} (hk : 1 ≤ κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀ ≤ U x) (depth nw : ℕ)
    (i : Clock (s*A)) (hi : i ∈ rootIndices (s*A)) (j : Clock (s*A)) (l : List (Clock (s*A)))
    (hn : l.length+1 ≤ nw) (hd : l.length+1 ≤ depth) (u : UBox) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    let w := rayAt i l (Nat.le_of_succ_le hd)
    let r := slots depth nw i (j::l) hn
    let M := dim (s*A) depth nw
    ∃ C : State d M ≃ State d M,
      ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧
      (∀ k, k ∉ r.rows → ∀ y, peek k (C y) = peek k y ∧ peek k (C.symm y) = peek k y) ∧
      (∀ y, peek (Fin.last (physicalCount (s*A) depth+nw)) (C y) =
        peek (Fin.last (physicalCount (s*A) depth+nw)) y) ∧
      (∀ g₁ g₂ (z : Input (s*A) (depth+1) d) y,
        C (write r y (rawTrace g₁ g₂ i z l,actualW w z,actualG g₁ g₂ w z)) =
          write r y (obsTrace F hp g₁ g₂ i z l (Nat.le_of_succ_le hd),actualLocalReadout F g₁ g₂ w u z)) ∧
      ∀ {ξ : ℝ} (_ : 0 < ξ) (history : ℕ → ℝ×ℝ) (jstep time : ℕ) (g₁ g₂ : ℝ)
        (paths : Fin nw → List (Edge (s*A))) (_ : Function.Injective paths)
        (ζ : Fin (paddedRows (s*A) (depth+1) nw g₁ g₂).length → ℝ)
        (_ : ∀ k, 0 ≤ ζ k) (_ : ∀ k, ζ k ≤ 1) {p : ℝ} (_ : 10 ≤ p) {m r : ℕ}
        (W : State d M ≃L[ℝ] PrefixCoordinates.Vec (m+r)),
        let hN := congrArg (· + 1) (paddedRows_length (s*A) (depth+1) nw g₁ g₂)
        let μ := reindex hN (rawLaw F depth ξ history jstep (depth+1) nw time g₁ g₂ paths ζ p)
        ∃ g : PrefixCoordinates.Vec m→ℝ, (μ.map C).map (prefixMap m r ∘ W) = law g ∧ TameRatio g 1 := by
  intro F hp w r M
  obtain ⟨C,hC,hI,_,hOff,hSp,hChart,hT⟩ :=
    actual_full_endpoint_tame_density hA hK hdy hCut hk hSC hU hLip x₀ hmode depth nw i hi j l hn hd u
  refine ⟨C,hC,hI,hOff,hSp,hChart,?_⟩
  intro ξ hξ history jstep time g₁ g₂ paths hPaths ζ hζ₀ hζ₁ p he m k W hN μ
  obtain ⟨f,_,_,hL,hDif,hR⟩ := hT hξ history jstep time g₁ g₂ paths hPaths ζ hζ₀ hζ₁ he
  let g := fun y => |(fderiv ℝ C.symm y).det| * f (C.symm y)
  let ρ := rawLaw F depth ξ history jstep (depth+1) nw time g₁ g₂ paths ζ p
  let : IsProbabilityMeasure ρ := rawLaw_probability F depth ξ history jstep (depth+1) nw time g₁ g₂ paths ζ p
  let : IsProbabilityMeasure μ := reindex_probability hN ρ
  let : IsProbabilityMeasure (μ.map C) :=
    (Measure.isProbabilityMeasure_map_iff hC.continuous.measurable.aemeasurable).2 inferInstance
  let : (vol d M).IsAddHaarMeasure := by unfold vol; infer_instance
  have hFinite : densityLaw (vol d M) g univ < ∞ := by
    rw [← hL]
    exact measure_lt_top _ _
  have hG := tame_law_integrable (vol d M) g hR hFinite
  obtain ⟨z,hZ,hZT,_⟩ := recoordinate_drop_density (vol d M) W g hR hG
  exact ⟨z,by rw [hL,hZ],hZT⟩

#print axioms actual_full_endpoint_tame_retained
end
end ColdStartV13.VisitActualTameRetained
