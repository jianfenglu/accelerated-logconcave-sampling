import ColdStartV13.VisitImpulsePhysicalTreeEntropyPlan
import ColdStartV13.VisitTerminalUnitTaggedDensity
import ColdStartV13.VisitImpulseEntropyFollow
import ColdStartV13.VisitTerminalSharpAll
import ColdStartV13.VisitTerminalAllVisitChart
import ColdStartV13.VisitActualMixedGainTape


namespace ColdStartV13.VisitImpulseActualSourceParameters
open MeasureTheory ProbabilityTheory Set InformationTheory
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.VisitImpulseEntropyChain
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitTerminalUnitSource
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitController ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitSparePhysical ColdStartV13.VisitRankOneGaussian
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree ColdStartV13.ExponentialSquareMoment
open ColdStartV13.VisitImpulseSourceEntropy ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitGaussianDirection
open scoped ENNReal
noncomputable section

/-- At the full/reduced native source with the root retained, the
original root coordinate of the unit completed projection is exactly
the actual length draw s, not a separately normalized coefficient. -/
theorem source {grid rows d : ℕ} {q L ξ : ℝ}
    (F : Frame rows q L (Space d)) (depth : ℕ) (history : ℕ→ℝ×ℝ)
    (jstep H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hi : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀ i,0≤ζ i) (hζ₁ : ∀ i,ζ i≤1)
    (hζr : ζ ⟨0,by simp [paddedRows]⟩=1) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let j : Fin (n+1) := (⟨0,by simp [n,paddedRows]⟩ : Fin n).castSucc
    let e := spareCompletion (reduced (paddedCoeff grid H nw g₁ g₂) ζ)
    let s := sampleLength (1/16) g₁ g₂
    let U := taggedArray (d:=d) (actualMixedTags H time g₁ g₂ paths)
    let P := phaseLaw F depth ξ history (jstep+1)
    ∑ i,e i^2=1 ∧ e j=s ∧ s∈Ioo (-1:ℝ) 1 ∧
      HasLaw U (stdGaussian (ArraySpace (n+1) d)) (baseMeasure d) ∧
      inputLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ =
        liftInput P (baseMeasure d) U (lift (d:=d) e) := by
  intro n j e s U P
  have hM := (reduced_mass (paddedCoeff grid H nw g₁ g₂) ζ hζ₀ hζ₁).trans
    ((paddedCoeff_mass grid H nw hg g₁ g₂).trans (show (1:ℝ)/128≤1 by norm_num))
  have he : ∑ i,e i^2=1 := spareCompletion_unit _ hM
  have hj : e j=s := by
    change spareCompletion _ (Fin.castSucc (⟨0,_⟩ : Fin n))=_
    simp only [spareCompletion,Fin.snoc_castSucc,reduced,hζr,one_mul]
    exact paddedCoeff_initial grid H nw g₁ g₂
  have hs := sampleLength_small g₁ g₂
  have hs' : s∈Ioo (-1:ℝ) 1 := ⟨by change -1<s; linarith [hs.1],by change s<1; linarith [hs.2]⟩
  exact ⟨he,hj,hs',taggedArray_standard _ (actualMixedTags_injective H time g₁ g₂ paths hi),rfl⟩



/-- Change only the dependent finite-array size proof. The real
standard Gaussian, the real tagged renderer, and the same projection
lift are unchanged by this type-level reindexing. -/
theorem cast_source {Ω : Type*} [MeasurableSpace Ω] {n m d : ℕ} (h : n=m)
    (P : Measure (Space d×Space d)) (γ : Measure Ω)
    (U : Ω→ArraySpace n d) (e : Fin n→ℝ) :
    let U' : Ω→ArraySpace m d := h ▸ U
    let e' := fun j : Fin m=>e (j.cast h.symm)
    reindex h (liftInput P γ U (lift e))=liftInput P γ U' (lift e') := by
  subst m
  rfl

theorem cast_standard {Ω : Type*} [MeasurableSpace Ω] {n m d : ℕ} (h : n=m)
    (γ : Measure Ω) (U : Ω→ArraySpace n d)
    (hU : HasLaw U (stdGaussian (ArraySpace n d)) γ) :
    HasLaw (h ▸ U : Ω→ArraySpace m d) (stdGaussian (ArraySpace m d)) γ := by
  subst m
  exact hU


theorem cast_measurable {Ω : Type*} [MeasurableSpace Ω] {n m d : ℕ} (h : n=m)
    (U : Ω→ArraySpace n d) (hU : Measurable U) :
    Measurable (h ▸ U : Ω→ArraySpace m d) := by
  subst m
  exact hU

theorem cast_coeff {n m : ℕ} (h : n=m) (e : Fin n→ℝ) (j : Fin n) :
    (∑ i : Fin m, (e (i.cast h.symm))^2)=∑ i,e i^2 ∧
      e ((j.cast h).cast h.symm)=e j := by
  subst m
  exact ⟨rfl,rfl⟩

end
end ColdStartV13.VisitImpulseActualSourceParameters
#print axioms ColdStartV13.VisitImpulseActualSourceParameters.source
#print axioms ColdStartV13.VisitImpulseActualSourceParameters.cast_source


namespace ColdStartV13.VisitImpulseRootRawIntegrable
open MeasureTheory ProbabilityTheory ContinuousLinearMap Set
open ColdStartV13.VisitImpulseRawLogIntegrable ColdStartV13.VisitImpulseClockTame
open ColdStartV13.ExponentialSquareMoment ColdStartV13.HeatTail ColdStartV13.FisherHeatPointwise
open ColdStartV13.VisitComplementDensity ColdStartV13.VisitImpulseInitialBlockRN
open ColdStartV13.InitialBlockCoordinates ColdStartV13.ComparisonTableTree
open scoped NNReal
noncomputable section

variable {X S : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup S] [MeasurableSpace S] [BorelSpace S] {p : ℕ} {q L : ℝ}

omit [MeasurableSpace S] [BorelSpace S] in
theorem growth_lip {Y : Type*} [NormedAddCommGroup Y] (f : S→Y)
    {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∃ M≥(0:ℝ),∀ z,‖f z‖≤M*(1+‖z‖) := by
  let M := (K:ℝ)+‖f 0‖
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  intro z
  have h := hf.norm_sub_le z 0
  rw [sub_zero] at h
  have h' := norm_add_le (f z-f 0) (f 0)
  rw [sub_add_cancel] at h'
  calc
    _ ≤ ‖f z-f 0‖+‖f 0‖ := h'
    _ ≤ (K:ℝ)*‖z‖+‖f 0‖ := add_le_add h le_rfl
    _ ≤ ((K:ℝ)*‖z‖+‖f 0‖)+((K:ℝ)+‖f 0‖*‖z‖) :=
      le_add_of_nonneg_right (by positivity)
    _ = M*(1+‖z‖) := by dsimp only [M];ring

omit [CompleteSpace X] in
theorem heat_log {μ : Measure S} [IsFiniteMeasure μ] (hμ : HasMoment μ)
    (P : Measure X) [IsProbabilityMeasure P] {t : ℝ} (ht : 0<t)
    (Q : S→X) (hQ : ∃ K : ℝ≥0,LipschitzWith K Q) :
    Integrable (fun z=>logDensity P t (Q z)) μ := by
  obtain ⟨K,hK⟩ := hQ
  obtain ⟨M,hM,hB⟩ := growth_lip Q hK
  obtain ⟨C,hC,hLog⟩ := log_density_le_growth P ht le_rfl
  refine ((quadraticMoment' hμ).const_mul (C*(1+M)^2)).mono'
    ((logDensity_contDiff P ht 1).continuous.comp hK.continuous).measurable.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  refine (hLog t ⟨le_rfl,le_rfl⟩ (Q z)).trans ?_
  change C*(1+‖Q z‖)^2≤C*(1+M)^2*(1+‖z‖)^2
  rw [mul_assoc,←mul_pow]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply pow_le_pow_left₀ (by positivity)
  nlinarith only [hB z,norm_nonneg z]

omit [CompleteSpace X] in
theorem std_log {μ : Measure S} [IsFiniteMeasure μ] (hμ : HasMoment μ)
    (Q : S→X) (hQ : ∃ K : ℝ≥0,LipschitzWith K Q) :
    Integrable (fun z=>Real.log (stdDensity (Q z))) μ := by
  obtain ⟨K,hK⟩ := hQ
  obtain ⟨M,hM,hB⟩ := growth_lip Q hK
  let c := ((Real.sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ X
  have hc : 0<c := by dsimp [c]; positivity [Real.pi_pos]
  have he (z : S) : Real.log (stdDensity (Q z))=Real.log c-‖Q z‖^2/2 := by
    unfold stdDensity
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
    change Real.log c + -‖Q z‖^2/2=_
    ring
  have hI : Integrable (fun z=>‖Q z‖^2) μ := by
    refine ((quadraticMoment' hμ).const_mul (M^2)).mono'
      (hK.continuous.measurable.aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB z) 2
  exact ((integrable_const (Real.log c)).sub (hI.div_const _)).congr (ae_of_all _ fun z=>(he z).symm)

/-- The genuine root signed defect, including the changed position
reference under X+cB_c, is integrable on the original incoming
array. This is a qualitative consequence of the actual raw
quadratic moment, not a numerical dimension-dependent charge. -/
theorem initial_sheared_raw {μ : Measure S} [IsFiniteMeasure μ] (hμ : HasMoment μ)
    (F : Frame p q L X) (hp : 1≤p)
    (hsmall : F.lip*(1-F.lip*F.rootBound)⁻¹<1)
    (hF : ∀ v : ℝ,0<v→v≤1→ContDiff ℝ 1 (F.force v))
    (P₀ : Measure X) [IsProbabilityMeasure P₀] {c : ℝ} (hc : 0<1-c^2)
    (Z : S→X×X) (hZ : ∃ K : ℝ≥0,LipschitzWith K Z) :
    Integrable (fun z=>defect F (Z z).1 (Z z).2+
      (logDensity P₀ 1 (Z z).1-logDensity P₀ (1-c^2) ((Z z).1+c • initialBlock F (Z z)))) μ := by
  obtain ⟨K,hK⟩ := hZ
  let k := F.lip*(1-F.lip*F.rootBound)⁻¹
  let B := initialBlock F
  let D := fun x : X×X=>fderiv ℝ (fun y=>B (x.1,y)) x.2
  have hCorr : LipschitzWith k (rootCorrection F) := rootCorrection_lipschitz F hp
  have hSnd : LipschitzWith 1 (Prod.snd : X×X→X) := by
    refine (ContinuousLinearMap.snd ℝ X X).lipschitzWith.weaken ?_
    apply NNReal.coe_le_coe.mp
    change ‖ContinuousLinearMap.snd ℝ X X‖≤1
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖z.2‖≤1*‖z‖
    simpa only [one_mul] using norm_snd_le z
  have hFst : LipschitzWith 1 (Prod.fst : X×X→X) := by
    refine (ContinuousLinearMap.fst ℝ X X).lipschitzWith.weaken ?_
    apply NNReal.coe_le_coe.mp
    change ‖ContinuousLinearMap.fst ℝ X X‖≤1
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖z.1‖≤1*‖z‖
    simpa only [one_mul] using norm_fst_le z
  have hLip : LipschitzWith (1+k) B := hSnd.sub hCorr
  have hD : Integrable (fun z=>Real.log (D (Z z)).det) μ := by
    obtain ⟨M,hM,hDet⟩ := logdet (A:=X) (show (0:ℝ)≤k from k.coe_nonneg) (by exact_mod_cast hsmall)
    have hB : ContDiff ℝ 1 B := initialBlock_contDiff F hF one_ne_zero
    let J := ContinuousLinearMap.inr ℝ X X
    have hD' (x : X×X) : D x=(fderiv ℝ B x).comp J := by
      have hS : HasFDerivAt (fun y : X=>(x.1,y)) J x.2 := hasFDerivAt_prodMk_right x.1 x.2
      exact (((hB.differentiable one_ne_zero) x).hasFDerivAt.comp x.2 hS).fderiv
    have hM' : Measurable (fun x=>Real.log (D x).det) := by
      simp_rw [hD']
      have hJ : Continuous (fun _ : X×X=>J) := continuous_const
      exact (ContinuousLinearMap.continuous_det.comp
        ((hB.continuous_fderiv (by norm_num)).clm_comp hJ)).measurable.log
    refine Integrable.of_bound (hM'.comp hK.continuous.measurable).aestronglyMeasurable M ?_
    filter_upwards with z
    let x := Z z
    let g := fun y : X=>rootCorrection F (x.1,y)
    have hCg : ContDiff ℝ 1 g := (rootCorrection_contDiff F hF one_ne_zero).comp
      (contDiff_const.prodMk contDiff_id)
    have hLg : LipschitzWith k g :=
      (hCorr.comp ((LipschitzWith.const x.1).prodMk LipschitzWith.id)).weaken (by simp)
    have hg := ((hCg.differentiable one_ne_zero) x.2).hasFDerivAt
    have he : D x=1-fderiv ℝ g x.2 := ((hasFDerivAt_id x.2).sub hg).fderiv
    rw [Real.norm_eq_abs]
    exact he.symm ▸ hDet _ (hg.le_of_lipschitz hLg)
  have h₁ := std_log hμ (fun z=>(Z z).2) ⟨_,hSnd.comp hK⟩
  have h₂ := std_log hμ (fun z=>B (Z z)) ⟨_,hLip.comp hK⟩
  have h₃ := heat_log hμ P₀ (by norm_num : (0:ℝ)<1) (fun z=>(Z z).1)
    ⟨_,hFst.comp hK⟩
  let C := c • ContinuousLinearMap.id ℝ X
  have hC' : LipschitzWith (‖C‖₊ * ((1+k)*K)) (fun z=>c • B (Z z)) :=
    C.lipschitzWith.comp (hLip.comp hK)
  have h₄ := heat_log hμ P₀ hc (fun z=>(Z z).1+c • B (Z z))
    ⟨_,(hFst.comp hK).add hC'⟩
  exact ((h₁.sub h₂).sub hD).add (h₃.sub h₄)

end
end ColdStartV13.VisitImpulseRootRawIntegrable
#print axioms ColdStartV13.VisitImpulseRootRawIntegrable.initial_sheared_raw


namespace ColdStartV13.VisitImpulseNativeEntropy
open Set MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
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
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 2400000

/-- Actual entropy of the native impulse at its sampled length. The
full original tree and all other array slots participate in the
triangular signed RN proof. Only the original physical W and
Y=X+bW are projected after the true root B_c and shear. -/
theorem actual {d A K s : ℕ} {κ : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : Space d→ℝ} (hk : 1≤κ) (hU : ContDiff ℝ 1 U)
    (hSC : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : Space d) (hmode : ∀x,U x₀≤U x)
    (depth : ℕ) (hd : depth≤K) (ξ : ℝ)
    (history : ℕ→ℝ×ℝ) (jstep time : ℕ) (g₁ g₂ : ℝ)
    (Pbase : Measure (Space d)) [IsProbabilityMeasure Pbase] :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let n := M p depth
    let nw := size p depth
    let H := depth+1
    let n₀ := (paddedRows p H nw g₁ g₂).length
    let ζ : Fin n₀→ℝ := fun _=>1
    let eqn : n₀+1=n :=
      congrArg (·+1) (paddedRows_length p H nw g₁ g₂)
    let μ := reindex eqn (inputLaw F depth ξ history jstep H nw time g₁ g₂ (paths p depth) ζ)
    let P := phaseLaw F depth ξ history (jstep+1)
    let e₀ := spareCompletion (reduced (paddedCoeff p H nw g₁ g₂) ζ)
    let e := fun j : Fin n=>e₀ (j.cast eqn.symm)
    let b := (1/2:ℝ)*sampleLength (1/16) g₁ g₂
    let root := slot (p:=p) (h:=depth) none
    let Q := lift (d:=d) e
    let J := lift (d:=d) (basis root)
    let R := (heatLaw Pbase 1).prod (stdGaussian (ArraySpace n d))
    klDiv P ((heatLaw Pbase 1).prod (stdGaussian (Space d)))≠⊤ →
      ∃ chartLocal : State d n≃State d n, ∃ head : State d n≃ᵐState d n,
        ∃ tape : List (Step (State d n)), ∃ jRoot : State d n→ℝ,
        run tape=chartLocal ∧ valid R μ tape ∧
        (∀ z,(head z).1=z.1+(1/2:ℝ) • initialBlock F (z.1,J.adjoint z.2) ∧
          J.adjoint (head z).2=initialBlock F (z.1,J.adjoint z.2)) ∧
        (∀ (z : State d n) (w : N p depth),
          let v := draw g₁ g₂ (pack p depth d z)
          (peek (slot (some (.inl w))) (chartLocal z),peek (slot (some (.inr w))) (chartLocal z)) =
            actualLocalReadout F g₁ g₂ w.val zeroGain v) ∧
        (∀ z v,
          VisitImpulseEntropyChain.defect tape (z+atom (Fin.last (physicalCount p depth+nw)) v)+
            jRoot (z+atom (Fin.last (physicalCount p depth+nw)) v)=VisitImpulseEntropyChain.defect tape z+jRoot z) ∧
        let Φ := head ∘ chartLocal
        let read := fun z : State d n=>(z.1+b • Q.adjoint z.2-(1/2:ℝ) • J.adjoint z.2,Q.adjoint z.2)
        let law := (μ.map Φ).map read
        (klDiv law ((heatLaw Pbase (1-b^2)).prod (stdGaussian (Space d))))≠⊤ ∧
        (klDiv law ((heatLaw Pbase (1-b^2)).prod (stdGaussian (Space d)))).toReal -
          (klDiv P ((heatLaw Pbase 1).prod (stdGaussian (Space d)))).toReal ≤
          ∫ z,VisitImpulseEntropyChain.defect tape z+jRoot z ∂μ := by
  intro p F n nw H n₀ ζ eqn μ P e₀ e b root Q J R hH
  have hp := (scheduled_row_inputs hA hK hdy hCut).1
  have hζ₀ (i : Fin n₀) : 0≤ζ i := by norm_num [ζ]
  have hζ₁ (i : Fin n₀) : ζ i≤1 := by norm_num [ζ]
  let Y (w : Realization d) := taggedArray (actualMixedTags H time g₁ g₂ (paths p depth)) w
  let Y' : Realization d→ArraySpace n d := eqn ▸ Y
  obtain ⟨he₀,hroot,hs,hY,hμ₀⟩ := VisitImpulseActualSourceParameters.source (ξ:=ξ) F depth history jstep H nw time hp g₁ g₂
    (paths p depth) (paths_inj p depth) ζ hζ₀ hζ₁ rfl
  let i₀ : Fin (n₀+1) := (⟨0,by simp [n₀,paddedRows]⟩ : Fin n₀).castSucc
  have hri : i₀.cast eqn=root := Fin.ext rfl
  have hc := cast_coeff eqn e₀ i₀
  have he : ∑ i,e i^2=1 := hc.1.trans he₀
  have hej : e root=sampleLength (1/16) g₁ g₂ := by rw [←hri]; exact hc.2.trans hroot
  have hν : μ=liftInput P (baseMeasure d) Y' Q := by
    change reindex eqn (inputLaw F depth ξ history jstep H nw time g₁ g₂ (paths p depth) ζ)=_
    rw [hμ₀]
    exact cast_source eqn P (baseMeasure d) Y e₀
  let : IsProbabilityMeasure P := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let : IsProbabilityMeasure μ := VisitTerminalInputProbability.idx eqn _
    (VisitTerminalInputProbability.actual F depth ξ history jstep H nw time g₁ g₂ (paths p depth) ζ)
  have hMom : HasMoment μ := by
    have Hm {m n : ℕ} (eq : m=n) (ν : Measure (State d m)) (hm : HasMoment ν) :
        HasMoment (reindex eq ν) := by subst n; exact hm
    exact Hm eqn _ (VisitTerminalUnitMoment.actual F depth ξ history jstep H nw time g₁ g₂ (paths p depth) (paths_inj p depth) ζ)
  obtain ⟨center,f,hC,hErase,_hf,_hfi,hPhi,_hcenter,hObs⟩ :=
    VisitImpulseActualAllBank.actual hA hK hdy hCut hk hU hSC hLip x₀ hmode depth hd
  let rad := fun w : N p depth=>radius (Precision.q A K) w.val.2.1 (rayPath w.val)
  let hb := fun w : N p depth=>radius_bounds F.q_pos F.q_ceil w.val.2.1 (rayPath w.val)
  let k := VisitTerminalBlockPrice.D A K hK
  have hSch (r : ℝ) (hr : 0<r) (hr₁ : r≤1) :=
    scheduled (r:=r) hA hK hdy hCut hk hr hr₁ hU hSC hLip x₀ hmode
  have hF (v : ℝ) (hv : 0<v) (_ : v≤1) : ContDiff ℝ 1 (F.force v) :=
    (hSch 1 one_pos le_rfl).2.1 v hv
  have hSmall : k<1 := (hSch 1 one_pos le_rfl).1
  have hLp (w : N p depth) : LipschitzWith k (correction F (hb w).1 (hb w).2 1) :=
    (hSch (rad w) (hb w).1 (hb w).2).2.2 1 (by constructor <;> norm_num)
  let : IsProbabilityMeasure (heatLaw Pbase 1) := isProbabilityMeasure_heatLaw Pbase 1
  obtain ⟨tape,hT,hRun,hDef⟩ := VisitImpulseTreeRNPlan.actual F rad (fun w=>(hb w).1)
    (fun w=>(hb w).2) hF center (fun w=>⟨_,(hC w).2⟩) hErase f hPhi hSmall hLp (heatLaw Pbase 1) μ hMom
  let chartLocal := native (full level center f depth)
  have hJ := lift_isometry (d:=d) (basis root) (basis_unit root)
  have hFsmall := root_small hA hK hdy hCut hk hU hSC hLip x₀ hmode
  obtain ⟨head,hHead,hHeadRead,hHeadDef⟩ :=
    VisitImpulseInitialAmbientRN.shear F hp hFsmall hF Pbase J hJ (c:=1/2) (by norm_num)
  let jRoot := fun z : State d n=>VisitImpulseInitialBlockRN.defect F z.1 (J.adjoint z.2)+
    (logDensity Pbase 1 z.1-logDensity Pbase (1-(1/2:ℝ)^2) (head z).1)
  have hRootRead (z : State d n) : J.adjoint z.2=peek root z := by
    change (lift (d:=d) (basis root)).adjoint z.2=readBlock root z.2
    ext a
    rw [basis_adjoint,readBlock_apply]
  have hFixed (z : State d n) : (chartLocal z).1=z.1 ∧ J.adjoint (chartLocal z).2=J.adjoint z.2 := by
    have hl : pack p depth d (chartLocal z)=full level center f depth (pack p depth d z) :=
      VisitTraceExtension.read_replace _ _ (right_inv p depth d) _ _
    have he := congrArg Prod.fst hl
    rw [unchanged level center f depth] at he
    refine ⟨?_,?_⟩
    · exact congrArg (fun v : Space d×Space d=>v.1) he
    · rw [hRootRead,hRootRead]
      exact congrArg (fun v : Space d×Space d=>v.2) he
  have hJR (z : State d n) : jRoot (chartLocal z)=jRoot z := by
    have hh (y : State d n) := (hHeadRead y).1
    unfold jRoot
    rw [hh (chartLocal z),hh z,(hFixed z).1,(hFixed z).2]
  let Z := (ContinuousLinearMap.fst ℝ (Space d) (ArraySpace n d)).prod
    (J.adjoint.comp (ContinuousLinearMap.snd ℝ (Space d) (ArraySpace n d)))
  have hRI : Integrable jRoot μ := by
    have hraw := VisitImpulseRootRawIntegrable.initial_sheared_raw hMom F hp hFsmall hF Pbase (c:=1/2)
      (by norm_num) (fun z : State d n=>Z z) ⟨_,Z.lipschitzWith⟩
    apply hraw.congr
    filter_upwards with z
    change _ = VisitImpulseInitialBlockRN.defect F z.1 (J.adjoint z.2) +
      (logDensity Pbase 1 z.1-logDensity Pbase (1-(1/2:ℝ)^2) (head z).1)
    rw [(hHeadRead z).1]
    rfl
  have hJM : Measurable jRoot :=
    ((VisitImpulseInitialAmbientRN.defect_joint_measurable F hF).comp Z.continuous.measurable).add
      (((logDensity_contDiff Pbase (by norm_num) 1).continuous.measurable.comp measurable_fst).sub
        ((logDensity_contDiff Pbase (by norm_num) 1).continuous.measurable.comp
          (measurable_fst.comp head.measurable)))
  have hRIT : Integrable jRoot (μ.map (run tape)) := by
    apply (integrable_map_measure hJM.aestronglyMeasurable (run_measurable tape).aemeasurable).2
    refine hRI.congr (ae_of_all _ fun z=>?_)
    change jRoot z=jRoot (run tape z)
    rw [hRun,hJR]
  have hsrc := VisitImpulseEntropyEndpoint.fixed_length P Pbase (baseMeasure d) Y'
    (cast_measurable eqn Y (taggedArray_measurable _))
    (cast_standard eqn (baseMeasure d) Y hY) e root he
    (show (1/2:ℝ)∈Icc 0 1 by constructor <;> norm_num) hs hej hH
  dsimp only at hsrc
  rw [←hν] at hsrc
  obtain ⟨hfin,hbound⟩ := hsrc tape hT head hHead jRoot hHeadDef hRIT
  refine ⟨chartLocal,head,tape,jRoot,hRun,hT,?_,?_,?_,?_⟩
  · intro z
    exact ⟨(hHeadRead z).1,(hHeadRead z).2.2⟩
  · intro z w
    let v := draw g₁ g₂ (pack p depth d z)
    have hz : source g₁ g₂ v=pack p depth d z := realized g₁ g₂ _
    have hl : pack p depth d (chartLocal z)=full level center f depth (pack p depth d z) :=
      VisitTraceExtension.read_replace _ _ (right_inv p depth d) _ _
    have ho := hObs g₁ g₂ v w
    rw [hz,←hl] at ho
    exact ho
  · intro z v
    let last := Fin.last (physicalCount p depth+nw)
    let z' := z+atom last v
    have hRow (j : Ix p depth) : getRow j (atom last v)=0 := by
      rw [getRow,peek_atom]
      simp only [show slot j≠last from not_spare j,ite_false]
    have hAtom : pack p depth d (atom last v)=0 := by
      refine Prod.ext (Prod.ext rfl (hRow none)) ?_
      funext w
      exact Prod.ext (hRow (some (.inl w))) (hRow (some (.inr w)))
    have hPack : pack p depth d z'=pack p depth d z := by
      dsimp only [z']; rw [map_add,hAtom,add_zero]
    have h1 : z'.1=z.1 := congrArg (fun v : B p depth d=>v.1.1) hPack
    have h2 : J.adjoint z'.2=J.adjoint z.2 := by
      rw [hRootRead,hRootRead]
      exact congrArg (fun b : B p depth d=>b.1.2) hPack
    let Jbank := fun v : B p depth d=>
      ((VisitImpulseRawDefectOrder.descending level).map fun w : N p depth=>
        VisitImpulsePhysicalFibreDefect.defect F (hb w).1 (hb w).2 1
          (center w (earlier level (level w) v),v.2 w)).sum
    have hD (z : State d n) : VisitImpulseEntropyChain.defect tape z=Jbank (pack p depth d z) :=
      hDef z
    have hd : VisitImpulseEntropyChain.defect tape z'=VisitImpulseEntropyChain.defect tape z := by
      rw [hD z',hD z,hPack]
    have hR' : jRoot z'=jRoot z := by
      unfold jRoot
      rw [(hHeadRead z').1,(hHeadRead z).1,h1,h2]
    exact congrArg₂ (·+·) hd hR'
  · rw [hRun] at hfin hbound
    have hEq : (∫ z,VisitImpulseEntropyChain.defect tape z+jRoot (chartLocal z) ∂μ)=
        ∫ z,VisitImpulseEntropyChain.defect tape z+jRoot z ∂μ :=
      integral_congr_ae (ae_of_all _ fun z=>congrArg (VisitImpulseEntropyChain.defect tape z+·) (hJR z))
    exact ⟨hfin,hbound.trans_eq hEq⟩

end
end ColdStartV13.VisitImpulseNativeEntropy
#print axioms ColdStartV13.VisitImpulseNativeEntropy.actual


namespace ColdStartV13.VisitImpulseOriginalProjection
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitTerminalAllVisitChart ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitSparePhysical
noncomputable section

def terminalGain : UBox :=
  (⟨1,by constructor <;> norm_num⟩,⟨1,by constructor <;> norm_num⟩,⟨1/2,by constructor <;> norm_num⟩)

/-- Original Φ and Φ⁰ have exactly the same physical G output
at the terminal time. W may change but has no projection weight. -/
theorem same_terminal_G {p h d : ℕ} {q L : ℝ} (F : Frame p q L (Space d))
    (g₁ g₂ : ℝ) (w : Ray p h) (z : Input p (h+1) d) :
    (actualLocalReadout F g₁ g₂ w terminalGain z).2 =
      (actualLocalReadout F g₁ g₂ w zeroGain z).2 := rfl

/-- Auxiliary W tags have literal zero native projection weight. -/
theorem auxiliary_zero {p h : ℕ} (g₁ g₂ : ℝ)
    (ζ : Fin (paddedRows p (h+1) (size p h) g₁ g₂).length→ℝ) (w : N p h) :
    let eqn : (paddedRows p (h+1) (size p h) g₁ g₂).length+1=M p h :=
      congrArg (·+1) (paddedRows_length p (h+1) (size p h) g₁ g₂)
    let e := fun j : Fin (M p h)=>spareCompletion (reduced (paddedCoeff p (h+1) (size p h) g₁ g₂) ζ)
      (j.cast eqn.symm)
    e (slot (some (.inl w)))=0 := by
  intro eqn e
  let i := Fin.natAdd ((physicalWeights p (h+1)).length + 1) (ord w)
  let j := i.cast (paddedRows_length p (h+1) (size p h) g₁ g₂).symm
  have he : (slot (some (.inl w))).cast eqn.symm=j.castSucc := Fin.ext rfl
  rw [show e (slot (some (.inl w)))=spareCompletion _ ((slot (some (.inl w))).cast eqn.symm) from rfl,he]
  rw [show spareCompletion (reduced (paddedCoeff p (h+1) (size p h) g₁ g₂) ζ) j.castSucc=
      reduced (paddedCoeff p (h+1) (size p h) g₁ g₂) ζ j from Fin.snoc_castSucc _ _ j]
  have hj : paddedCoeff p (h+1) (size p h) g₁ g₂ j=0 :=
    paddedCoeff_zero_aux (h+1) g₁ g₂ (ord w)
  simp only [reduced,hj,mul_zero]

/-- The genuine array projection reads only rows whose original
weight is nonzero; zero-tag coordinate changes are not charged or
silently removed from the input law. -/
theorem projection_congr {n d : ℕ} (e : Fin n→ℝ) (a b : ArraySpace n d)
    (h : ∀ i, e i ≠ 0 → readBlock i a = readBlock i b) :
    (lift (d:=d) e).adjoint a=(lift (d:=d) e).adjoint b := by
  ext k
  rw [adjoint_apply_coord,adjoint_apply_coord]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hz : e i=0
  · simp [hz]
  · have he := congrArg (fun z : Space d=>z k) (h i hz)
    change a (i,k)=b (i,k) at he
    rw [he]

end
end ColdStartV13.VisitImpulseOriginalProjection
#print axioms ColdStartV13.VisitImpulseOriginalProjection.same_terminal_G
#print axioms ColdStartV13.VisitImpulseOriginalProjection.auxiliary_zero
#print axioms ColdStartV13.VisitImpulseOriginalProjection.projection_congr

