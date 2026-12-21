import ColdStartV13.V0106SeedPrior
import ColdStartV13.ComparisonEntropySchedule
import ColdStartV13.KineticLengthHistoryLaw
import ColdStartV13.KineticSourceClockSelectorCore
import ColdStartV13.VisitEdropCurrentKernelRead
import ColdStartV13.VisitEdropActualPreNoiseMeasurable
import ColdStartV13.VisitEdropNativePreNoiseLaw
import ColdStartV13.VisitEdropNativeReadTransfer
import ColdStartV13.VisitImpulseNativeExactLocalReads
import ColdStartV13.VisitImpulseNativeExactHeadShape
import ColdStartV13.VisitImpulseNativeCompactDefectRead
import ColdStartV13.VisitImpulseNativeStaticDefectSplit
import ColdStartV13.VisitImpulseEntropyFollow
import ColdStartV13.ModerateInitializationBudget
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitEdropNativeSeedGaussian

/-! Direct treatment of the missing zeroth native entrance. At time zero the
native old pair and retained array have product standard Gaussian law; it
is not a time-(j+1) smoothed phase law. Run the actual localized chart and
root shear on this Gaussian source, then apply the genuine projection. -/
namespace ColdStartV13.V0106SeedEntropy

open ColdStartV13.VisitImpulseNativeCompactDefectRead
open Filter Set MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalAllLayers ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitTerminalAllVisitChart ColdStartV13.VisitTerminalRealizeInput
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitTerminalUnitMoment
open ColdStartV13.VisitTerminalInputProbability ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitImpulseActualSourceParameters ColdStartV13.VisitImpulseSourceEntropy
open ColdStartV13.VisitImpulseEntropyChain ColdStartV13.VisitImpulseReferenceRead
open ColdStartV13.VisitImpulseScheduledFibrePrice ColdStartV13.VisitImpulsePhysicalFibreDefect
open ColdStartV13.ExponentialSquareMoment ColdStartV13.FisherHeatPointwise
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableBounds
open ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.GibbsCurvature
open ColdStartV13.InitialBlockCoordinates ColdStartV13.LocalZeroGainBlock
open ColdStartV13.VisitEdropActualNoiseColumn ColdStartV13.VisitEdropActualNoiseLayout
open ColdStartV13.VisitEdropRawGaussianCoupling ColdStartV13.VisitMeanForceOriginalPairProjection
open ColdStartV13.ComparisonLengthContinuous
open ColdStartV13.VisitEdropOriginalPairPack ColdStartV13.VisitRankOneGaussian
open ColdStartV13.PhysicalLengthReplay
open ColdStartV13.ComparisonMomentStep
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitImpulseNativeRootAvLog
open ColdStartV13.VisitEdropActualPreNoisePoint ColdStartV13.VisitEdropNativePreNoiseLaw
open ColdStartV13.KineticSourceClockSelector ColdStartV13.KineticLengthHistoryLaw
open ColdStartV13.ComparisonEndpointKernels
open ColdStartV13.RandomLengthDisintegration ColdStartV13.ComparisonEntropySchedule
open ColdStartV13.VisitEdropCurrentKernelRead ColdStartV13.VisitImpulseOriginalProjection
open ColdStartV13.V0106NativeSourceEntropy ColdStartV13.VisitImpulseTreeRestriction
open ColdStartV13.VisitImpulseCompactClockReads
open ColdStartV13.ModerateInitializationEntropy ColdStartV13.ModerateInitializationBudget
open InnerProductSpace
open scoped ENNReal NNReal BigOperators
noncomputable section

variable {d h : ℕ}
local notation "X" => Space d

private theorem fresh_scalar_supported : ∀ᵐ s ∂lengthScalarLaw, s ∈ Ico (1/32 : ℝ) (1/16) := by
  have hm : Measurable (fun z : ℝ×ℝ => sampleLength (1/16) z.1 z.2) := by unfold sampleLength; fun_prop
  exact (ae_map_iff hm.aemeasurable measurableSet_Ico).mpr
    (Eventually.of_forall fun z => sampleLength_mem_Ico z.1 z.2)

theorem entrance_native_law (C : Data d) (hh : h ≤ C.k) (ξ : ℝ)
    (k : Fin 0 → ℝ) (g₁ g₂ : ℝ) :
    preNoiseKernel C.frame h ξ 0 (k,sampleLength (1/16) g₁ g₂) =
      ((stdGaussian X).prod (stdGaussian (ArraySpace (M C.p h) d))).map
        (nativeRead C.frame g₁ g₂) := by
  let H : ℕ → ℝ×ℝ := fun _ => (0,0)
  rw [show k=pastLengths 0 H from Subsingleton.elim _ _,
    VisitEdropCurrentKernelRead.entrance]
  let μ := (stdGaussian X).prod (stdGaussian (ArraySpace (M C.p h) d))
  have hRead := VisitEdropActualPreNoiseMeasurable.actual C hh g₁ g₂ μ
    (prod_hasMoment std_hasMoment std_hasMoment)
  exact (to_beforeNoise C.frame C.p1 g₁ g₂ (seedLaw d) μ hRead
    (VisitEdropNativeSeedGaussian.actual C.p1 g₁ g₂)).symm

theorem seed_fixed_entropy (C : Data d) (hh : h ≤ C.k) (ξ : ℝ)
    (k : Fin 0 → ℝ) (g₁ g₂ : ℝ) :
    letI : IsProbabilityMeasure (ref C) := prior_probability C
    let s := sampleLength (1/16) g₁ g₂
    let H := klDiv (seedLaw d) ((heatLaw (ref C) 1).prod (stdGaussian X))
    let A := preNoiseEntropy C.frame h ξ (ref C) 0 (k,s)
    let J₀ := lift (d:=d) (basis (slot (p:=C.p) (h:=h) none))
    let μ := (stdGaussian X).prod (stdGaussian (ArraySpace (M C.p h) d))
    H ≠ ⊤ →
      A ≠ ⊤ ∧ A.toReal-H.toReal ≤
      ∫ z, (∑ w : N C.p h, rawDefect C.frame g₁ g₂ 1 w z) +
        VisitImpulseNativeStaticRootPack.rootDefect C.frame (ref C) J₀ z ∂μ := by
  intro s H A J₀ μ hH
  let : IsProbabilityMeasure (ref C) := prior_probability C
  let hμ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let : IsProbabilityMeasure μ := hμ
  let p := C.p
  let n := M p h
  let F := C.frame
  let e := nativeAxis p h g₁ g₂
  let root := slot (p:=p) (h:=h) none
  let Q := lift (d:=d) e
  let b := (1/2:ℝ)*s
  let Y := (id : ArraySpace n d → ArraySpace n d)
  have hYL : HasLaw Y (stdGaussian (ArraySpace n d)) (stdGaussian (ArraySpace n d)) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hA : 90 ≤ C.A := by have := C.hA; omega
  have hp : 1 ≤ p := C.p1
  have hMom : HasMoment μ := prod_hasMoment std_hasMoment std_hasMoment
  let l := (paddedRows p (h+1) (size p h) g₁ g₂).length
  let eqn : l+1=n := congrArg (·+1) (paddedRows_length p (h+1) (size p h) g₁ g₂)
  let a := paddedCoeff p (h+1) (size p h) g₁ g₂
  let i₀ : Fin l := ⟨0,by simp [l,paddedRows]⟩
  have hMass : ∑ i,a i^2≤1 := (paddedCoeff_mass p (h+1) (size p h) hp g₁ g₂).trans (by norm_num)
  have he : ∑ i,e i^2=1 :=
    (cast_coeff eqn (spareCompletion a) (Fin.last l)).1.trans (spareCompletion_unit a hMass)
  have hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X := lift_isometry _ he
  have hej : e root=s := by
    have hi : i₀.castSucc.cast eqn=root := Fin.ext rfl
    rw [← hi]
    exact (cast_coeff eqn (spareCompletion a) i₀.castSucc).2.trans
      ((Fin.snoc_castSucc _ _ i₀).trans (paddedCoeff_initial _ _ _ _ _))
  have hs : s ∈ Ioo (-1:ℝ) 1 := by
    obtain ⟨hlo,hhi⟩ := sampleLength_mem_Ico g₁ g₂
    exact ⟨by linarith,by linarith⟩
  have hRaw : liftInput (seedLaw d) (stdGaussian (ArraySpace n d)) Y Q = μ :=
    lift_reference (stdGaussian X) (stdGaussian (ArraySpace n d)) Y measurable_id hYL Q hQ
  have hJ := lift_isometry (d:=d) (basis root) (basis_unit root)
  have hF (u : ℝ) (hu : 0<u) (_ : u≤1) : ContDiff ℝ 1 (F.force u) :=
    (scheduled (r:=1) hA C.k16 rfl C.cut C.hk one_pos le_rfl C.hU C.hsc C.hlip C.x₀ C.hmode).2.1 u hu
  have hsmall := root_small hA C.k16 rfl C.cut C.hk C.hU C.hsc C.hlip C.x₀ C.hmode
  obtain ⟨tape,hT,hRun,hDef⟩ :=
    @VisitImpulseNativeExactLocal.actual d C.A C.k C.s C.κ hA C.k16 rfl C.cut C.U C.hk C.hU C.hsc C.hlip
      C.x₀ C.hmode h hh g₁ g₂ (ref C) (prior_probability C) μ hμ hMom
  obtain ⟨head,hHead,hHeadRead,hHeadRN⟩ :=
    VisitImpulseInitialAmbientRN.shear F hp hsmall hF (ref C) J₀ hJ (c:=1/2) (by norm_num)
  have hExact := VisitImpulseNativeExactHead.shape F J₀ hJ head hHeadRead
  obtain ⟨_,_,_,_,hRI,hJM⟩ :=
    VisitImpulseNativeStaticRootPack.actual F hp hsmall hF (ref C) J₀ hJ μ hMom
  let jRoot := VisitImpulseNativeStaticRootPack.rootDefect F (ref C) J₀
  have hRootEq (z : State d n) :
      jRoot z=VisitImpulseInitialBlockRN.defect F z.1 (J₀.adjoint z.2)+
        (logDensity (ref C) 1 z.1-logDensity (ref C) (1-(1/2:ℝ)^2) (head z).1) := by
    unfold jRoot VisitImpulseNativeStaticRootPack.rootDefect
    rw [(hHeadRead z).1]
  have hHeadDef := hHeadRN.trans (ae_of_all _ fun z=>(hRootEq z).symm)
  have sameRun (z : State d n) : (run tape : State d n→State d n) z=
      VisitImpulseNativeExactLocal.formula F g₁ g₂ z := congrFun hRun z
  have hJR (z : State d n) : jRoot (run tape z)=jRoot z := by
    have hZ := VisitImpulseNativeExactLocalReads.root (h:=h) F g₁ g₂ z
    calc
      jRoot (run tape z)=jRoot (VisitImpulseNativeExactLocal.formula F g₁ g₂ z) :=
        congrArg jRoot (sameRun z)
      _=jRoot z := by
        unfold jRoot VisitImpulseNativeStaticRootPack.rootDefect
        rw [hZ.1,hZ.2]
  have hRIT : Integrable jRoot (μ.map (run tape)) := by
    apply (integrable_map_measure hJM.aestronglyMeasurable (run_measurable tape).aemeasurable).2
    exact hRI.congr (ae_of_all _ fun z=>(hJR z).symm)
  have hsrc := VisitImpulseEntropyEndpoint.fixed_length (seedLaw d) (ref C)
    (stdGaussian (ArraySpace n d)) Y measurable_id hYL e root he
    (show (1/2:ℝ)∈Icc 0 1 by constructor <;> norm_num) hs hej hH
  dsimp only at hsrc
  rw [hRaw] at hsrc
  obtain ⟨hFin,hUpper⟩ := hsrc tape hT head hHead jRoot hHeadDef hRIT
  let read : State d n → X×X := fun z =>
    (z.1+b • Q.adjoint z.2-(1/2:ℝ) • J₀.adjoint z.2,Q.adjoint z.2)
  have hmRead : Measurable read := by unfold read; fun_prop
  have hTRead : Measurable (head ∘ run tape) := head.measurable.comp (run_measurable tape)
  have hLaw : (μ.map (head ∘ run tape)).map read = preNoiseKernel C.frame h ξ 0 (k,s) := by
    rw [Measure.map_map hmRead hTRead,entrance_native_law C hh ξ k g₁ g₂]
    have hEq : read ∘ (head ∘ run tape) = nativeRead (h:=h) F g₁ g₂ := by
      funext z
      let w := VisitImpulseNativeExactLocal.formula F g₁ g₂ z
      let v := VisitImpulseNativeExactHead.formula F J₀ w
      change read (head (run tape z))=nativeRead F g₁ g₂ z
      have hp' : head (run tape z)=v :=
        (congrArg (⇑head) (sameRun z)).trans (congrFun hExact w)
      refine (congrArg read hp').trans ?_
      change (v.1+b • Q.adjoint v.2-(1/2:ℝ) • J₀.adjoint v.2,Q.adjoint v.2)=
        (v.1+(s/2) • Q.adjoint v.2-(1/2:ℝ) • J₀.adjoint v.2,Q.adjoint v.2)
      rw [show b=s/2 by dsimp [b]; ring]
    exact congrArg (fun f => μ.map f) hEq
  have hKL : klDiv ((μ.map (head ∘ run tape)).map read)
      ((heatLaw (ref C) (1-b^2)).prod (stdGaussian X)) = A := by
    rw [hLaw]
    unfold A preNoiseEntropy
    rw [preNoiseReference_apply]
    dsimp only
    rw [show b=s/2 by dsimp [b];ring]
  have hSum (z : State d n) : VisitImpulseEntropyChain.defect tape z=
      ∑ w : N p h,rawDefect F g₁ g₂ 1 w z :=
    (hDef z).trans (VisitImpulseNativeStaticDefectSplit.descending_sum _)
  have hAvg : (∫ z,VisitImpulseEntropyChain.defect tape z+jRoot (run tape z) ∂μ)=
      ∫ z,(∑ w : N p h,rawDefect F g₁ g₂ 1 w z)+jRoot z ∂μ :=
    integral_congr_ae (ae_of_all _ (fun z=>congrArg₂ (·+·) (hSum z) (hJR z)))
  let K := klDiv ((μ.map (head ∘ run tape)).map read)
    ((heatLaw (ref C) (1-b^2)).prod (stdGaussian X))
  have hFint : K≠⊤ := hFin
  have hUp : K.toReal-H.toReal≤∫ z,VisitImpulseEntropyChain.defect tape z+jRoot (run tape z) ∂μ :=
    hUpper
  exact ⟨fun hTop=>hFint (hKL.trans hTop),by
    calc
      A.toReal-H.toReal = K.toReal-H.toReal := congrArg (fun v:ℝ≥0∞=>v.toReal-H.toReal) hKL.symm
      _ ≤ _ := hUp.trans_eq hAvg⟩

/-- The local static defect is independent of the two length addresses once
the physical row values are fixed. Extend the compact state by inserting
zeros in all omitted padded rows and use the exact restriction theorem. -/
theorem raw_defect_no_length {p : ℕ} {q L : ℝ} (F : Frame p q L X)
    (g₁ g₂ t : ℝ) (w : N p h) (z : State d (M p h)) :
    rawDefect F g₁ g₂ t w z = rawDefect F 0 0 t w z := by
  let i := select (p:=p) (h:=h)
  let y := (keep (d:=d) i).adjoint z.2
  have hk : keep i y=z.2 :=
    DFunLike.congr_fun (keep_coisometry (d:=d) i) z.2
  have hz : compactState (h:=h) (p:=p) z.1 y=z := Prod.ext rfl hk
  have h₁ := VisitImpulseNativeCompactDefectRead.pointwise F g₁ g₂ z.1 t w y
  have h₂ := VisitImpulseNativeCompactDefectRead.pointwise F 0 0 z.1 t w y
  rw [hz] at h₁ h₂
  exact h₁.trans h₂.symm

/-- The source before the first physical length is exactly the original
normalized seed; no finite-incoming-KL hypothesis is needed. -/
theorem normalized_seed_finite (C : Data d) (h0 : C.U 0 = 0) (hMode : ∀x, C.U 0 ≤ C.U x) :
    klDiv (seedLaw d) ((heatLaw (ref C) 1).prod (stdGaussian X)) ≠ ⊤ := by
  let a' : NNReal := ⟨C.a,C.pars.1.le⟩
  have ha' : 0 < a' := by exact_mod_cast C.pars.1
  have hLip : LipschitzWith 1 (gradient C.U) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    change ‖(toDual ℝ X).symm (fderiv ℝ C.U x) - (toDual ℝ X).symm (fderiv ℝ C.U y)‖ ≤ _
    rw [← map_sub, (toDual ℝ X).symm.norm_map]
    exact C.hlip x y
  obtain ⟨hD,_,_,_,hlo,hhi⟩ := scaled_initial_assumptions C.hU.differentiable_one ha'
    C.hk C.hsc hLip h0 hMode
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (initial_phase_entropy hD.continuous
    (show 0 < (a':ℝ) by exact_mod_cast ha') C.hk hlo hhi).2

/-- One literal signed bill suffices for *all* lengths at the Gaussian
entrance. Unlike later times there is no dependence of the full native
input law on the old momentum axis: the native source is a product of
standard Gaussians. -/
theorem seed_preNoise_integral_le (C : Data d) (hh : h ≤ C.k) (ξ : ℝ)
    (h0 : C.U 0 = 0) (hMode : ∀x, C.U 0 ≤ C.U x) (k : Fin 0 → ℝ) :
    letI : IsProbabilityMeasure (ref C) := prior_probability C
    let H := klDiv (seedLaw d) ((heatLaw (ref C) 1).prod (stdGaussian X))
    let J₀ := lift (d:=d) (basis (slot (p:=C.p) (h:=h) none))
    let μ := (stdGaussian X).prod (stdGaussian (ArraySpace (M C.p h) d))
    let bill := ∫ z,(∑ w : N C.p h,rawDefect C.frame 0 0 1 w z) +
      VisitImpulseNativeStaticRootPack.rootDefect C.frame (ref C) J₀ z ∂μ
    (∫⁻ s, preNoiseEntropy C.frame h ξ (ref C) 0 (k,s) ∂lengthScalarLaw) ≤
      ENNReal.ofReal (H.toReal+bill) := by
  intro H J₀ μ bill
  let : IsProbabilityMeasure (ref C) := prior_probability C
  have old := normalized_seed_finite C h0 hMode
  have he : ∀ᵐ s ∂lengthScalarLaw, preNoiseEntropy C.frame h ξ (ref C) 0 (k,s)
      ≤ ENNReal.ofReal (H.toReal+bill) := by
    filter_upwards [fresh_scalar_supported] with s hs
    obtain ⟨g,rfl⟩ := exists_sampleLength_eq hs
    obtain ⟨hf,hr⟩ := seed_fixed_entropy C hh ξ k g.1 g.2 old
    let A := preNoiseEntropy C.frame h ξ (ref C) 0 (k,sampleLength (1/16) g.1 g.2)
    have h : A.toReal-H.toReal ≤ bill := by
      simpa only [raw_defect_no_length C.frame g.1 g.2] using hr
    exact (ENNReal.ofReal_toReal hf).symm.le.trans
      (ENNReal.ofReal_le_ofReal (show A.toReal ≤ H.toReal+bill by linarith))
  exact (lintegral_mono_ae he).trans_eq (by rw [lintegral_const, measure_univ, mul_one])

theorem seed_preNoise_finite (C : Data d) (hh : h ≤ C.k) (ξ : ℝ)
    (h0 : C.U 0 = 0) (hMode : ∀x, C.U 0 ≤ C.U x) (k : Fin 0 → ℝ) :
    letI : IsProbabilityMeasure (ref C) := prior_probability C
    (∫⁻ s, preNoiseEntropy C.frame h ξ (ref C) 0 (k,s) ∂lengthScalarLaw) ≠ ⊤ := by
  let : IsProbabilityMeasure (ref C) := prior_probability C
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (seed_preNoise_integral_le C hh ξ h0 hMode k)

end
end ColdStartV13.V0106SeedEntropy

#assert_standard_axioms ColdStartV13.V0106SeedEntropy.seed_fixed_entropy

#assert_standard_axioms ColdStartV13.V0106SeedEntropy.seed_preNoise_integral_le
#assert_standard_axioms ColdStartV13.V0106SeedEntropy.seed_preNoise_finite

#print axioms ColdStartV13.V0106SeedEntropy.seed_fixed_entropy
#print axioms ColdStartV13.V0106SeedEntropy.seed_preNoise_finite
