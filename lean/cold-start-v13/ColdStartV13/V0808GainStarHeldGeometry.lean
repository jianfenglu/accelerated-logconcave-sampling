import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarPhysicalFrames
import ColdStartV13.V0808GainStarUnitJets
import ColdStartV13.V0808GainStarNativeB2
import ColdStartV13.VisitPricedObservedScore

/-! The actual held geometric fields have the required smoothness and
polynomial growth, independently of any of their observations or prices. -/
namespace ColdStartV13.V0808GainStarHeldGeometry
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryFullLabels (M)
open VisitStackWholeTreePhysicalRadius (physicalRadius bounds)
open VisitPhysicalDiagonalMark (scale)
open VisitActualAngularMixed (arrayJac)
open VisitNativeArrayAffineScore (offset pull logJac)
open VisitNativeArrayBilinear (G)
open VisitNativeTranslatedReference (ref)
open VisitComplementDensity (stdDensity stdDensity_pos)
open VisitStackPriceCalculus (Priced)
open VisitStackThirdCalculus (PricedThird)
open VisitTerminalAllNodeFiniteJets (FiniteJet)
open VisitPricedGainFlux (djet tr)
open VisitPricedObservedScore (priced_logdet jet_const jet_add jet_sub)
open VisitJetPolyPrice (Jet)
open VisitHardPolynomialInputs (C1Poly)
open VisitNativeAugmentedTest (intoN)
open V0808GainStarHeldWitness (heldCol mat₁ mat₂ off₁ off₂)
open V0808GainStarPhysicalFrames (HeldJet)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808GainNormalizedAngularMarks (hMatrix wMatrix)
open V0808GainNativeHighCostSplit (fixedMultiplier)
open V0808GainUniformPhysicalTangent (test test_mass)
open V0808PaidGainHessian (prior)
open scoped ContDiff NNReal
noncomputable section

section Basic
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
private theorem toPoly {f : E→F} (h : Jet f) : C1Poly f := by
  obtain ⟨A,hA,n,ha⟩ := h.val
  obtain ⟨B,hB,k,hb⟩ := h.grad
  refine ⟨h.smooth,⟨A,hA,n,?_⟩,⟨B,hB,k,?_⟩⟩
  · intro x
    simpa only [Real.norm_of_nonneg (norm_nonneg (f x))] using ha x
  · intro x
    simpa only [Real.norm_of_nonneg (norm_nonneg (fderiv ℝ f x))] using hb x

private structure Field (f : E→F) : Prop where
  c2 : ContDiff ℝ 2 f
  jets : Jet f
  bounded : ∃ B : ℝ,0≤B ∧ ∀x,‖f x‖≤B

private theorem Field.constant (u : F) : Field (fun _ : E=>u) :=
  ⟨contDiff_const,jet_const u,‖u‖,norm_nonneg _,fun _=>le_rfl⟩

private theorem Field.linear (T : F→L[ℝ]G) {f : E→F} (h : Field f) : Field (T ∘ f) := by
  obtain ⟨B,hB,he⟩ := h.bounded
  exact ⟨T.contDiff.comp h.c2,Jet.linear_after T h.jets,‖T‖*B,by positivity,
    fun x=>(T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (he x) (norm_nonneg T))⟩

private theorem Field.add {f g : E→F} (hf : Field f) (hg : Field g) : Field (fun x=>f x+g x) := by
  obtain ⟨B,hB,hb⟩ := hf.bounded
  obtain ⟨D,hD,hd⟩ := hg.bounded
  exact ⟨hf.c2.add hg.c2,jet_add hf.jets hg.jets,B+D,by positivity,
    fun x=>(norm_add_le _ _).trans (add_le_add (hb x) (hd x))⟩

private theorem Field.sub {f g : E→F} (hf : Field f) (hg : Field g) : Field (fun x=>f x-g x) := by
  obtain ⟨B,hB,hb⟩ := hf.bounded
  obtain ⟨D,hD,hd⟩ := hg.bounded
  exact ⟨hf.c2.sub hg.c2,jet_sub hf.jets hg.jets,B+D,by positivity,
    fun x=>(norm_sub_le _ _).trans (add_le_add (hb x) (hd x))⟩

private theorem Field.comp {f : F→G} {u : E→F} (hf : Field f) (hu : ContDiff ℝ 2 u)
    {L : ℝ≥0} (hL : LipschitzWith L u) : Field (f ∘ u) := by
  obtain ⟨B,hB,hb⟩ := hf.bounded
  exact ⟨hf.c2.comp hu,hf.jets.comp_lip hL (hu.of_le (by norm_num)),B,hB,fun x=>hb _⟩

private theorem Field.deriv (f : E→E) (hC : ContDiff ℝ 3 f) (h : Priced f) :
    Field (fderiv ℝ f) := by
  obtain ⟨L,M,hP⟩ := h
  exact ⟨hC.fderiv_right (by norm_num),djet hC ⟨L,M,hP⟩,L,L.coe_nonneg,
    fun x=>norm_fderiv_le_of_lipschitz ℝ hP.lip⟩

private theorem third (f : E→E) (h₂ : FiniteJet 2 f) (h₃ : FiniteJet 3 f) : PricedThird f := by
  obtain ⟨B,hB,hj⟩ := h₃.2
  exact ⟨h₃.1.of_le (by simp),VisitTerminalSameDensityTame.priced f h₂,
    ⟨B,zero_le_one.trans hB⟩,hj 3 (by norm_num) le_rfl⟩

private theorem logdet_d2 [FiniteDimensional ℝ E] (T : E≃E)
    (hT : ContDiff ℝ 4 T) (hI : ContDiff ℝ 3 T.symm) :
    ContDiff ℝ 2 (fderiv ℝ (VisitChartDivergence.logdet T)) := by
  let U := fun x=>fderiv ℝ T.symm (T x)
  let V := fderiv ℝ (fderiv ℝ T)
  let K := ContinuousLinearMap.compL ℝ E E E
  have hU : ContDiff ℝ 2 U :=
    (hI.fderiv_right (by norm_num)).comp (hT.of_le (by norm_num))
  have hV : ContDiff ℝ 2 V :=
    (hT.fderiv_right (m:=3) (by norm_num)).fderiv_right (by norm_num)
  have he : fderiv ℝ (VisitChartDivergence.logdet T)=fun x=>((tr (E:=E)).comp (K (U x))).comp (V x) := by
    funext x
    ext v
    exact VisitChartDivergence.chart_logdet_dir T (hT.of_le (by norm_num))
      (hI.differentiable (by norm_num)) x v
  rw [he]
  exact (contDiff_const.clm_comp (K.contDiff.comp hU)).clm_comp hV
end Basic

variable {d n h : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n
private def extract : (S→L[ℝ]S)→L[ℝ](A→L[ℝ]A) :=
  ((compL ℝ A S A) (snd ℝ X A)).comp ((compL ℝ A S S).flip (inr ℝ X A))

private def restrict (a : A) : X→S := fun x=>(x,a)

private theorem restrict_lip (a : A) : LipschitzWith 1 (restrict a) := by
  intro x y
  simp [restrict,Prod.edist_eq]

private theorem restrict_c2 (a : A) : ContDiff ℝ 2 (restrict a) :=
  contDiff_id.prodMk contDiff_const

private def starL : (A→L[ℝ]A)→L[ℝ](A→L[ℝ]A) :=
  (ContinuousLinearMap.adjoint : (A→L[ℝ]A)≃ₗᵢ[ℝ](A→L[ℝ]A)).toContinuousLinearEquiv.toContinuousLinearMap

private def gradL : (S→L[ℝ]ℝ)→L[ℝ]A :=
  ((toDual ℝ A).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((compL ℝ A S ℝ).flip (inr ℝ X A))

private theorem held_offset (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : A→L[ℝ]X) (T : S≃S) (hC : ContDiff ℝ 4 T.symm)
    (hP : Priced T) (hI : PricedThird T.symm) (hF : ContDiff ℝ 3 T) :
    ContDiff ℝ 2 (offset P r D T) ∧ Jet (offset P r D T) := by
  let xInv := fun y=>((T.symm y).2 : A)
  have hXa : ContDiff ℝ 2 xInv := (contDiff_snd.comp (hC.of_le (by norm_num)))
  obtain ⟨L,M,hLip⟩ := hI.price
  have hInv := hI.price
  have hXJ : Jet xInv := by
    apply Jet.linear_after (snd ℝ X A)
    exact ⟨hI.smooth.of_le (by norm_num),VisitJetPolyPrice.grows_lip hLip.lip,
      VisitJetPolyPrice.bounded L L.coe_nonneg (fun x=>norm_fderiv_le_of_lipschitz ℝ hLip.lip)⟩
  have hpull : Field (fun y=>((pull T y).adjoint : A→L[ℝ]A)) :=
    ((Field.deriv T.symm hI.smooth hInv).linear extract).linear starL
  have hjc : ContDiff ℝ 2 (G (logJac T)) :=
    gradL.contDiff.comp (logdet_d2 T.symm hC hF)
  have hj : Jet (G (logJac T)) := Jet.linear_after gradL (priced_logdet T.symm hI hP hF)
  let P₀ := (fst ℝ X A)+D.comp (snd ℝ X A)
  have hlog : (Real.log ∘ ref P r D)=(fun y:S=>FisherHeatPointwise.logDensity P r (P₀ y))+
      (fun y:S=>Real.log (stdDensity y.2)) := by
    funext y
    exact Real.log_mul ((HeatEquation.gaussian_density_contDiff_pos P hr).2 _).ne' (stdDensity_pos _).ne'
  have hStd : ContDiff ℝ 3 (stdDensity (E:=A)) := by
    unfold stdDensity
    have hQ : ContDiff ℝ 3 (fun x : A => -(1/2:ℝ)*‖x‖^2) :=
      contDiff_const.mul (contDiff_norm_sq ℝ)
    have hf : (fun x : A => -‖x‖^2/2) = (fun x => -(1/2:ℝ)*‖x‖^2) :=
      funext (fun _ => by ring)
    rw [show (fun x : A => _ * Real.exp (-‖x‖^2/2)) = _ from congrArg
      (fun q : A → ℝ => fun x => ((Real.sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ A * Real.exp (q x)) hf]
    exact contDiff_const.mul hQ.exp
  have hLC : ContDiff ℝ 3 (Real.log ∘ ref P r D) := by
    rw [hlog]
    exact ((FisherHeatPointwise.logDensity_contDiff P hr 3).comp P₀.contDiff).add
      ((hStd.comp contDiff_snd).log (fun y=>(stdDensity_pos y.2).ne'))
  have hRC : ContDiff ℝ 2 (G (Real.log ∘ ref P r D)) :=
    gradL.contDiff.comp (hLC.fderiv_right (by norm_num))
  have hRJ : Jet (G (Real.log ∘ ref P r D)) :=
    Jet.linear_after gradL (VisitRawLogPrice.ratio_jet (VisitTestedScorePrice.reference_ratio P hr D))
  exact ⟨(hjc.sub (hpull.c2.clm_apply hXa)).sub hRC,jet_sub (jet_sub hj (hpull.jets.apply hXJ)) hRJ⟩

/-- Actual proof of the geometric inputs of the two physical row
constructors. The exact native B2 multiplier is kept in both its
analytic and contraction fields. -/
theorem actual (C : Data d) (H : C.H=h+1)
    (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (hStar : StarMaterial C H E c) (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1)
    {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (a : ArraySpace (M C.p h) d) :
    let R := (scale (d:=d) (physicalRadius C.q) (fun i=>(bounds C.frame i).1.ne'))
    let N₂ := intoN (fixedMultiplier E R.toContinuousLinearMap a (test ζ s))
    HeldJet (mat₁ C E ζ θ s a) (off₁ C E c ζ s a) ∧
    HeldJet (mat₂ C E ζ θ s a) (off₂ C E c a) ∧
    ContDiff ℝ 2 N₂ ∧ C1Poly N₂ ∧ (∀x,‖N₂ x‖≤1) := by
  intro R N₂
  let : IsProbabilityMeasure (prior C) := (V0808OldPositionFisher.reference C).1
  let η := heldCol C ζ θ s
  let w := test ζ s
  let Z := ArraySpace (M C.p h) d
  let M₁ := State d (M C.p h)
  let B₁ := lift (d:=d) η
  let B₂ := lift (d:=d) w
  let Ri := R.symm.toContinuousLinearMap
  let t := restrict a
  obtain hJ := V0808GainStarUnitJets.chart_jets C H E c hStar
  have hF := third E (hJ 2).1 (hJ 3).1
  have hI := third E.symm (hJ 2).2 (hJ 3).2
  obtain ⟨L,Q,hILip⟩ := hI.price
  have hInv : ContDiff ℝ 2 (E.symm ∘ t) := (hI.smooth.of_le (by norm_num)).comp (restrict_c2 a)
  have hD : Field (fun y=>arrayJac E y) := (Field.deriv E hF.smooth hF.price).linear extract
  have hDi : Field (fun y=>arrayJac E.symm y) := (Field.deriv E.symm hI.smooth hI.price).linear extract
  have hp : Field (fun x=>((pull E (x,a)).adjoint : Z→L[ℝ]Z)) :=
    (hDi.linear starL).comp (restrict_c2 a) (restrict_lip a)
  have hExp : Field (fun x=>arrayJac E (E.symm (x,a))) :=
    hD.comp hInv (hILip.lip.comp (restrict_lip a))
  let comp₁ := (compL ℝ X Z Z).flip B₁
  let comp₂ := (compL ℝ X Z Z).flip B₂
  have hη : Field (fun x=>hMatrix E η (x,a)) := (hp.sub (Field.constant (ContinuousLinearMap.id ℝ Z))).linear comp₁
  have hw : Field (fun x=>wMatrix E w (x,a)) := (hExp.sub (Field.constant (ContinuousLinearMap.id ℝ Z))).linear comp₂
  have hM₁ : Field (mat₁ C E ζ θ s a) :=
    (hw.linear ((compL ℝ X Z X) B₁.adjoint)).add (hη.linear ((compL ℝ X Z X) B₂.adjoint))
  have hM₂ : Field (mat₂ C E ζ θ s a) := hη.linear ((compL ℝ X Z Z) Ri)
  have hRW : Field (fixedMultiplier E R.toContinuousLinearMap a w) :=
    hw.linear ((compL ℝ X Z Z) R.toContinuousLinearMap)
  let adjR : (X→L[ℝ]Z)→L[ℝ](Z→L[ℝ]X) :=
    (ContinuousLinearMap.adjoint : (X→L[ℝ]Z)≃ₗᵢ[ℝ](Z→L[ℝ]X)).toContinuousLinearEquiv.toContinuousLinearMap
  have hN₂ : Field N₂ := hRW.linear adjR
  have hO := held_offset (prior C) (by norm_num : 0<1-(1/2:ℝ)^2) (lift c).adjoint E
    ((hJ 0).2.1.of_le (by simp)) hF.price hI hF.smooth
  have hOC := hO.1.comp (restrict_c2 a)
  have hOJ := hO.2.comp_lip (restrict_lip a) ((restrict_c2 a).of_le (by norm_num))
  obtain ⟨B,_,hb⟩ := hM₁.bounded
  obtain ⟨B',_,hb'⟩ := hM₂.bounded
  refine ⟨⟨hM₁.c2,B₂.adjoint.contDiff.comp hOC,toPoly hM₁.jets,
      toPoly (Jet.linear_after B₂.adjoint hOJ),B,hb⟩,
    ⟨hM₂.c2,Ri.contDiff.comp hOC,toPoly hM₂.jets,
      toPoly (Jet.linear_after Ri hOJ),B',hb'⟩,hN₂.c2,toPoly hN₂.jets,?_⟩
  apply V0808GainStarNativeB2.contraction C H E c hStar a w
  exact (test_mass C.p1 ζ s).trans ((pow_le_pow_left₀ hs.1 hs.2 2).trans (by norm_num))

end
end ColdStartV13.V0808GainStarHeldGeometry
#assert_standard_axioms ColdStartV13.V0808GainStarHeldGeometry.actual
#print axioms ColdStartV13.V0808GainStarHeldGeometry.actual
