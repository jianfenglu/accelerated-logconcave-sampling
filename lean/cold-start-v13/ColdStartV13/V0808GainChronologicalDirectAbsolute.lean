import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalDirectObserved
import ColdStartV13.V0808GainChronologicalDirectProfile
import ColdStartV13.V0808GainDirectAbsorbAbsolute
import ColdStartV13.V0808GainChronologicalDirectRateRead
import ColdStartV13.V0808GainRawCosts
import ColdStartV13.VisitStackAuxiliaryFixedLengthNativeMark
import ColdStartV13.V0808GainDirectCauchy
import ColdStartV13.V0808GainAllChartBook
import ColdStartV13.V0808GainMaximumReadback

/-! The absolute direct Hessian price before the precision average,
on the exact same original chronological path. -/
namespace ColdStartV13.V0808GainChronologicalDirectAbsolute
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.V0808PaidGainHessian (root)
open ColdStartV13.VisitTranslatedReferenceHessian (center)
open ColdStartV13.V0808GainRawKernel (Param β e)
open ColdStartV13.V0808GainRawJoint (Tape score)
open ColdStartV13.V0808GainRawCosts (state perturb)
open ColdStartV13.VisitTerminalCharts (clip_eq)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.VisitTerminalRoughSourceKernel (source apply_source)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open V0808GainChronologicalDirectObserved (native)
local notation "rawDirect" => V0808GainChronologicalDirectObserved.raw
open V0808GainChronologicalSideFrames (testedVector)
open V0808GainAllChartBook (height)
open V0808GainMaximumReadback (Path t₀)
open V0808GainB2SelectedAv (oldLikelihood)
open V0808GainAvTail (bill)
open VisitLengthDensity (law)
open ClockSurvivalTablePrice (survivalMeasure)
open VisitNativeTraceRead (atom peek)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryFullLabels (size)
open VisitTerminalCharts (clip clip_meas)
open VisitCoefficientWeightedTable (weighted)
open VisitCoefficientSplitArray (keep)
open VisitActualPathHessianPrice (pathRadius pathRead)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open InformationTheory
open scoped ContDiff RealInnerProductSpace MeasureTheory ProbabilityTheory ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1200000
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "A" C:max => ArraySpace (M (Data.p C) h) d

private theorem transfer (C : Data d) (H : C.H=h+1) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (q : ℝ) (D : A C→L[ℝ]X) (E : S C≃S C) (hE : Measurable E)
    {ρ : ℝ} (hρ : 0<ρ) (τ : ℝ) (w : ℝ→ℝ→Fin (M C.p h)→ℝ)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x) :
    let p := max 10 q
    let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
    let F := native C D E ρ hρ τ (w s p) b k p
    let Γ := observed Λ ζ s p H E
    (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    Measurable F →
    (∫⁻ y,ENNReal.ofReal |F y| ∂Γ)=
      ∫⁻x,let a : Param d := ((s,x),q)
        ∫⁻y,ENNReal.ofReal |rawDirect C H Λ ζ D E ρ hρ τ w (a,y)|
          ∂(sourceRetainedJoint (Λ.condKernel x) (axis (β a) (e C ζ a)) (β a)).fst ∂Λ.fst := by
  intro p b F Γ hLaw mF
  have hp : 10≤p := le_max_left _ _
  have mFa : Measurable (fun y=>ENNReal.ofReal |F y|) := by
    simpa only [Real.norm_eq_abs] using mF.norm.ennreal_ofReal
  rw [VisitStackAuxiliaryFixedLengthObservedLaw.wide_integral Λ ζ s p H E hE
    (fun y=>ENNReal.ofReal |F y|) mFa]
  have hKeep := VisitStackAuxiliaryFixedLengthNativeMark.at_keep Λ C.p1 ζ H hs hp E k hk hkP hLaw
  apply lintegral_congr_ae
  filter_upwards [hKeep] with x hx
  let a : Param d := ((s,x),q)
  have he : e C ζ a=full (precisionGain p) (retained C.p C.H ζ s) := by
    change full (β a) (retained C.p C.H ζ (VisitTerminalCharts.clip (1/16) s))=_
    rw [clip_eq hs]
    rfl
  have hβ : β a=precisionGain p := rfl
  change _=∫⁻y,ENNReal.ofReal |rawDirect C H Λ ζ D E ρ hρ τ w (a,y)|
    ∂(sourceRetainedJoint (Λ.condKernel x) (axis (β a) (e C ζ a)) (β a)).fst
  rw [he,hβ]
  apply lintegral_congr
  intro y
  have hRead : score C Λ ζ (a,y)=observedMark k p b E (E (take H (x,y))) := by
    unfold score
    rw [hβ,he]
    exact (hx y).symm
  have hClip : V0808GainRawKernel.s a=s := clip_eq hs
  have hValue : F (E (take H (x,y)))=rawDirect C H Λ ζ D E ρ hρ τ w (a,y) := by
    change native C D E ρ hρ τ (w s p) b k p (E (take H (x,y)))=_
    unfold native V0808GainChronologicalDirectObserved.raw perturb
    rw [hRead,hClip,E.symm_apply_apply]
    rfl
  rw [hValue]

local notation "S₀" C:max => State d (M (Data.p C) (Data.H C-1))
local notation "N₀" C:max => physicalCount (Data.p C) (Data.H C-1)+size (Data.p C) (Data.H C-1)
local notation "T" => ℝ×ℝ

def direct (C : Data d) (p : Path C) (history : ℕ→ℝ×ℝ) (step : ℕ)
    (ζ : Reduction C.p C.H) (u : ℝ→Fin (Total C.p ((C.H-1)+1))→ℝ)
    (E : S₀ C≃S₀ C) (c : Fin (M C.p (C.H-1))→ℝ)
    (hr : 0<pathRadius (C.w p.start p.clock p.row).d) (q : T) : ℝ :=
  let h := C.H-1
  let ξ := Precision.ξ C.A C.k C.κ
  let Λ := phaseLaw C.frame h ξ history (step+1)
  letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  let k := oldLikelihood C h ξ history step
  let s := clip (1/16) q.1
  let v := max 10 q.2
  let b := column (height C ▸ ζ : Reduction C.p (h+1)) s v
  ∫y,native C (lift (d:=d) c).adjoint E _ hr (t₀ C p) (testedVector C (u s)) b (k v) v y
    ∂observed Λ ζ s v (height C) E

private theorem tested_meas (C : Data d)
    (u : ℝ→Fin (Total C.p (h+1))→ℝ) (mu : ∀i,Measurable (fun s=>u s i))
    (i : Fin (M C.p h)) : Measurable (fun q : T=>testedVector C (u q.1) i) := by
  let n := physicalCount C.p h+size C.p h
  change Fin (n+1) at i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · have eq : (fun q : T=>testedVector C (u q.1) (Fin.last n))=fun _=>0 := by
      funext q
      unfold testedVector
      exact Fin.snoc_last _ _
    rw [eq]
    exact measurable_const
  · have eq : (fun q : T=>testedVector C (u q.1) (Fin.castSucc j))=
        (fun q : T=>u q.1 (VisitStackAuxiliaryTreeRestriction.body (p:=C.p) (h:=h) j)) := by
      funext q
      unfold testedVector
      exact Fin.snoc_castSucc _ _ _
    rw [eq]
    exact (mu _).comp measurable_fst

private theorem raw_meas (C : Data d) (H : C.H=h+1) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (D : A C→L[ℝ]X) (E : S C≃S C) (hE : ContDiff ℝ 3 E)
    {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (τ : ℝ)
    (V : ℝ→ℝ→Fin (M C.p h)→ℝ) (mV : ∀i,Measurable (fun q : T=>V q.1 q.2 i)) :
    Measurable (rawDirect C H Λ ζ D E r hr τ V) := by
  let B := fun z : Tape C=>root C r hr (center D (E (state C H z)))
  let Z := fun (z : Tape C)=>τ • score C Λ ζ z
  let V' := fun z=>D (perturb C H Λ ζ E V z)
  have hState : Measurable (state C H) := (measurable_take H).comp
    (measurable_fst.fst.snd.prodMk measurable_snd)
  have hB : Measurable B := (V0808PaidGainHessian.root_geometry C hr hr₁).1.measurable.comp
    ((center D).continuous.measurable.comp (hE.continuous.measurable.comp hState))
  have hτ : Measurable (fun _ : Tape C=>τ) := measurable_const
  have hZ : Measurable Z := hτ.smul (V0808GainRawJoint.measurable_score C Λ ζ)
  have hV : Measurable V' := D.continuous.measurable.comp
    (V0808GainVelocityBorel.perturb_meas C H Λ ζ E hE V mV)
  let Ev := (continuous_fst.clm_apply continuous_snd :
    Continuous (fun z : (X→L[ℝ]X)×X=>z.1 z.2)).measurable
  have hInner : Measurable (fun z : X×X=>inner ℝ z.1 z.2) := continuous_inner.measurable
  exact hInner.comp ((Ev.comp (hB.prodMk hZ)).prodMk (Ev.comp (hB.prodMk hV)))

private theorem measurable_section {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (F : Ω×Y→ℝ) (mF : Measurable F) (q : Ω) : Measurable (fun y=>F (q,y)) :=
  mF.comp (measurable_const.prodMk measurable_id)

private theorem native_bracket_abs (C : Data d) (H : C.H=h+1) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (D : A C→L[ℝ]X) (E : S C≃S C) (hE : Measurable E)
    {r : ℝ} (hr : 0<r) (τ : ℝ) (V : ℝ→ℝ→Fin (M C.p h)→ℝ)
    (k : ℝ→Joint X→ℝ) (hk : V0808GainStockScoreChronological.Admissible Λ k)
    (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16))
    (mF : Measurable (rawDirect C H Λ ζ D E r hr τ V))
    (mO : ∀ v : ℝ, Measurable (native C D E r hr τ (V s (max 10 v))
      (column (H ▸ ζ : Reduction C.p (h+1)) s (max 10 v)) (k (max 10 v)) (max 10 v))) :
    let ρ := bracketMeasure C.L
    let Q := fun v=>let α := max 10 v
      ∫y,native C D E r hr τ (V s α) (column (H ▸ ζ : Reduction C.p (h+1)) s α)
        (k α) α y ∂observed Λ ζ s α H E
    (∫⁻p,ENNReal.ofReal |Q p| ∂ρ)≤
      V0808GainRawCosts.average C Λ ζ (fun a=>ENNReal.ofReal |rawDirect C H Λ ζ D E r hr τ V a|) s := by
  intro ρ Q
  obtain ⟨K,hK,hLaw⟩ := V0808GainRawKernel.actual C Λ ζ
  let : IsMarkovKernel K := hK
  let : SFinite ρ := by unfold ρ bracketMeasure; infer_instance
  let H₀ (z : Tape C) := ENNReal.ofReal |rawDirect C H Λ ζ D E r hr τ V z|
  have mH₀ : Measurable H₀ := by
    simpa only [H₀,Real.norm_eq_abs] using mF.norm.ennreal_ofReal
  let Aq (q : ℝ×X) := ∫⁻y,H₀ (((s,q.2),q.1),y) ∂K ((s,q.2),q.1)
  have mA : Measurable Aq := mH₀.lintegral_kernel_prod_right'.comp
    (measurable_const.prodMk measurable_snd |>.prodMk measurable_fst)
  calc
    _ ≤ ∫⁻p,∫⁻x,Aq (p,x) ∂Λ.fst ∂ρ := by
      apply lintegral_mono
      intro v
      let α := max 10 v
      let b := column (H ▸ ζ : Reduction C.p (h+1)) s α
      let O := native C D E r hr τ (V s α) b (k α) α
      let Γ := observed Λ ζ s α H E
      have hNorm : ENNReal.ofReal |∫y,O y ∂Γ|≤∫⁻y,ENNReal.ofReal |O y| ∂Γ := by
        simpa only [Real.enorm_eq_ofReal_abs] using (enorm_integral_le_lintegral_enorm (μ:=Γ) O)
      change ENNReal.ofReal |∫y,O y ∂Γ|≤_
      refine hNorm.trans ?_
      obtain ⟨hC,hP,hL⟩ := hk α (le_max_left _ _)
      have hTransfer := transfer C H Λ ζ hs v D E hE hr τ V (k α) hC hP hL (mO v)
      rw [hTransfer]
      apply le_of_eq
      apply lintegral_congr
      intro x
      unfold Aq H₀
      rw [hLaw]; rfl
    _ = ∫⁻x,∫⁻p,Aq (p,x) ∂ρ ∂Λ.fst := lintegral_lintegral_swap mA.aemeasurable
    _ = _ := by
      unfold V0808GainRawCosts.average
      apply lintegral_congr
      intro x
      apply lintegral_congr
      intro v
      unfold Aq H₀
      rw [hLaw]; rfl

theorem actual (C : Data d) (p : Path C) (history : ℕ→ℝ×ℝ) (step : ℕ)
    (ν : Measure X) [IsProbabilityMeasure ν] (ζ : Reduction C.p C.H)
    (u : ℝ→Fin (Total C.p ((C.H-1)+1))→ℝ) (mu : ∀i,Measurable (fun s=>u s i))
    (hu : ∀s∈Icc (0:ℝ) (1/16),∑i,(testedVector C (u s) i)^2≤4)
    (E : S₀ C≃S₀ C) (c : Fin (M C.p (C.H-1))→ℝ) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hX : ∀y,(E y).1=y.1) (hSp : ∀y,peek (Fin.last (N₀ C)) (E y)=peek (Fin.last (N₀ C)) y)
    (hShift : ∀y z,E (y+atom (Fin.last (N₀ C)) z)=E y+atom (Fin.last (N₀ C)) z)
    (hc : c (Fin.last (N₀ C))=0)
    (hRad : (pathRadius (C.w p.start p.clock p.row).d)^2=1-∑i,(c i)^2)
    (hr : 0<pathRadius (C.w p.start p.clock p.row).d) (hr₁ : pathRadius (C.w p.start p.clock p.row).d≤1)
    (hCtr : ∀x y,center (lift (d:=d) c).adjoint (E (take (height C) (x,y)))=
      pathRead x (C.w p.start p.clock p.row).d (C.obs p.start p.clock p.row x) (keep y))
    (hDis : ∀ (x z : X) (y : ArraySpace (Total C.p C.H+1) d) (b : Fin (M C.p (C.H-1))→ℝ),
      (∑i,(b i)^2)≤4 →
      ENNReal.ofReal (‖displacement E b (take (height C) (x,y)) z‖^2)≤
        ENNReal.ofReal (C.q⁻¹^100*C.a)*
          weighted p.start (fun i=>ENNReal.ofReal
            (VisitCoefficientRetainedRows.row C p.start p.clock x i y z)))
    (μ : Measure ℝ) [SFinite μ] (hμ : μ=survivalMeasure d step ∨ μ=law d step) :
    let h := C.H-1
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    klDiv Λ (ν.prod (stdGaussian X))≠⊤ →
    let I := ENNReal.ofReal (KineticCanonicalFisherHistory.canonicalFisher C.frame h ξ
      (V0808OldPositionFisher.potential C) (step+1) (RandomLengthDisintegration.pastLengths (step+1) history))
    let T₀ := (bill C step Λ ν I).toReal
    let Q := direct C p history step ζ u E c hr
    let P := (V0808GainSquareBills.P C).toReal+(V0808GainSquareBills.A C).toReal
    Integrable Q (μ.prod (bracketMeasure C.L)) ∧
      (∫z,|Q z| ∂μ.prod (bracketMeasure C.L))≤P*√C.a*T₀ := by
  intro h ξ Λ hKL I T₀ Q P
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  let k := oldLikelihood C h ξ history step
  let D := (lift (d:=d) c).adjoint
  let r := pathRadius (C.w p.start p.clock p.row).d
  let H := height C
  let τ := t₀ C p
  let ζ₀ := (H ▸ ζ : Reduction C.p (h+1))
  let s' := fun q : T=>clip (1/16) q.1
  let v' := fun q : T=>max 10 q.2
  let V := fun s (_ : ℝ)=>testedVector C (u s)
  let W := native C D E r hr τ
  let F := rawDirect C H Λ ζ D E r hr τ V
  have hD : ∀z,D (atom (Fin.last (N₀ C)) z).2=0 := by
    change ∀z,(lift (d:=d) c).adjoint (atom (Fin.last (N₀ C)) z).2=0
    intro z
    rw [V0808GainNativeSplitOrigin.Split.read_atom c _ _,hc,zero_smul]
  have hD₁ : ‖D‖≤1 := by
    change ‖(lift (d:=d) c).adjoint‖≤1
    rw [LinearIsometryEquiv.norm_map]
    have hOp := VisitCoefficientHSContraction.lift_op (d:=d) c
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    nlinarith only [hOp,hRad,sq_nonneg r]
  have mV (i : Fin (M C.p h)) : Measurable (fun q : T=>V q.1 q.2 i) :=
    tested_meas C u mu i
  obtain ⟨hΩ,hAv⟩ := V0808GainDirectAbsorbAbsolute.actual C H step p.start.property p.clock p.row ζ
    Λ ν hKL I ENNReal.ofReal_ne_top E hE D hD₁ hr hr₁ rfl hCtr V mV
    (fun s hs _ _=>hu s hs) hDis
  have hξ : 0<ξ := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  obtain ⟨mk,hk⟩ := V0808CanonicalOldLikelihood.actual C.frame h hξ history step
  have ms' : Measurable s' := (clip_meas _).comp measurable_fst
  have hProf := V0808GainChronologicalDirectProfile.actual C Λ H ζ Prod.fst Prod.snd measurable_fst
    measurable_snd (u ∘ s') (fun i=>(mu i).comp ms') hr hr₁ D E hE hI hX hD hSp hShift τ k mk hk
  let profile (a : T×S₀ C) :=
    W (V (s' a.1) (v' a.1)) (column ζ₀ (s' a.1) (v' a.1)) (k (v' a.1)) (v' a.1) a.2
  have mW : Measurable profile := hProf.1
  have mQ : Measurable Q := hProf.2.1
  have hF : Measurable F := raw_meas C H Λ ζ D E hE hr hr₁ τ V mV
  let ρ := bracketMeasure C.L
  let : SFinite ρ := by unfold ρ bracketMeasure; infer_instance
  let H₀ := fun z : Tape C=>ENNReal.ofReal |F z|
  have hOne (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) :
      (∫⁻ p,ENNReal.ofReal |Q (s,p)| ∂ρ)≤V0808GainRawCosts.average C Λ ζ H₀ s := by
    let O := fun v=>let α := max 10 v
      W (V s α) (column ζ₀ s α) (k α) α
    have mO (v : ℝ) : Measurable (O v) := by
      have mOi := measurable_section profile mW (s,v)
      have hOi : (fun y=>profile ((s,v),y))=O v := by
        funext y
        change W (V (clip (1/16) s) (max 10 v)) (column ζ₀ (clip (1/16) s) (max 10 v))
          (k (max 10 v)) (max 10 v) y=_
        rw [clip_eq hs]
      exact hOi ▸ mOi
    have hQ (v : ℝ) : Q (s,v)=∫y,O v y ∂observed Λ ζ s (max 10 v) H E := by
      change (∫y,W (V (clip (1/16) s) (max 10 v)) (column ζ₀ (clip (1/16) s) (max 10 v))
        (k (max 10 v)) (max 10 v) y ∂observed Λ ζ (clip (1/16) s) (max 10 v) H E)=_
      rw [clip_eq hs]
    simp_rw [hQ]
    exact native_bracket_abs C H Λ ζ D E hE.continuous.measurable hr τ V k hk s hs hF mO
  have hSupp : ∀ᵐs ∂μ,s∈Icc (0:ℝ) (1/16) := by
    rcases hμ with rfl|rfl
    · exact VisitCoefficientNativeOmegaTonelli.survival_support d step
    · exact VisitPathLengthFTC.support d step
  have hPay : (∫⁻s,V0808GainRawCosts.average C Λ ζ H₀ s ∂μ)≤ENNReal.ofReal (P*√C.a*T₀) := by
    have hA : 0≤√C.a*T₀ := by positivity
    rcases hμ with hΩ'|hAv'
    · rw [hΩ']
      exact hΩ.trans (ENNReal.ofReal_le_ofReal (by
        unfold P
        rw [mul_assoc,mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ENNReal.toReal_nonneg) hA))
    · rw [hAv']
      exact hAv.trans (ENNReal.ofReal_le_ofReal (by
        unfold P
        rw [mul_assoc,mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ENNReal.toReal_nonneg) hA))
  have mAbs : Measurable (fun q : T=>ENNReal.ofReal |Q q|) := by
    simpa only [Real.norm_eq_abs] using mQ.norm.ennreal_ofReal
  have hAbs : (∫⁻q,ENNReal.ofReal |Q q| ∂μ.prod ρ)≤ENNReal.ofReal (P*√C.a*T₀) := by
    rw [lintegral_prod _ mAbs.aemeasurable]
    refine (lintegral_mono_ae ?_).trans hPay
    filter_upwards [hSupp] with s hs
    exact hOne s hs
  have iQ : Integrable Q (μ.prod ρ) := ⟨mQ.aestronglyMeasurable,by
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs] using hAbs.trans_lt ENNReal.ofReal_lt_top⟩
  have hn : 0≤P*√C.a*T₀ := by unfold P;positivity
  exact ⟨iQ,(ENNReal.ofReal_le_ofReal_iff hn).mp (by
    rw [ofReal_integral_eq_lintegral_ofReal iQ.abs (ae_of_all _ (fun _=>abs_nonneg _))]
    exact hAbs)⟩

end
end ColdStartV13.V0808GainChronologicalDirectAbsolute
#assert_standard_axioms ColdStartV13.V0808GainChronologicalDirectAbsolute.actual
