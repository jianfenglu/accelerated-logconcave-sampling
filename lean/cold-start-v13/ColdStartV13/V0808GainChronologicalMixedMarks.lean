import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainFixedPhysicalColumns
import ColdStartV13.V0808GainProjectedAffineMark
import ColdStartV13.V0808GainNativeWindowProjection
import ColdStartV13.V0808GainUniformPhysicalTangent

/-! Both original lower mixed marks are honest conditional expectations
on the same retained side. This does not project either derivative or
absolute value: only the actual vector marks are projected. -/
namespace ColdStartV13.V0808GainChronologicalMixedMarks
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total bare)
open ColdStartV13.VisitCoefficientPhysicalPath (retained tangent)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (body)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open ColdStartV13.VisitNativeTraceRead (peek atom Slots pack_fill)
open ColdStartV13.VisitNativeTraceReinsertion (chart)
open ColdStartV13.V0808GainCompactDisintegration (contraction lawSource lawSource_prob)
open ColdStartV13.V0808GainCompactSideMark
  (retainedSwap retainedSwap_prob sideSpareKernel sideSpareKernel_markov)
open ColdStartV13.VisitPhysicalSourceKernels (sourceSpareKernel sourceSpareKernel_markov)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.ComparisonPhysicalDraws (frozenImpulse)
open ColdStartV13.ComparisonMomentStep (beforeNoiseLaw)
open ColdStartV13.ComparisonTableTree (Frame)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ColdStartV13.V0808CanonicalOldLikelihood (canonical)

open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.V0808GainCompactCanonicalMark (filled)
open ColdStartV13.VisitNativeArrayBilinear (G)
open ColdStartV13.VisitActualAngularMixed (Z correction)
open ColdStartV13.VisitNativeArrayAffineScore (offset)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.V0808GainNormalizedAngularMarks (hMatrix wMatrix physical)
open ColdStartV13.V0808GainNativeTangents (db)
open ColdStartV13.VisitGeneralActualEasyRead (ProjectedMark)
open scoped ContDiff ENNReal MeasureTheory ProbabilityTheory
noncomputable section
variable {d n grid h : ℕ}
local notation "X" => Space d
local notation "A" n:max => ArraySpace n d
local notation "S" n:max => State d n
local notation "J" => physicalCount grid h+size grid h
local notation "j" => Fin.last J

def affineOne (E : S n≃S n) (η η' : Fin n→ℝ) (y : S n) : X→L[ℝ]X :=
  (lift η).adjoint.comp (wMatrix E η' y)+(lift η').adjoint.comp (hMatrix E η y)

def offsetOne (P : Measure X) (r : ℝ) (D : A n→L[ℝ]X)
    (E : S n≃S n) (η' : Fin n→ℝ) (y : S n) : X :=
  (lift η').adjoint (offset P r D E y)

def affineTwo (E : S n≃S n) (I : A n→L[ℝ]A n) (η : Fin n→ℝ) (y : S n) : X→L[ℝ]A n :=
  I.comp (hMatrix E η y)

def offsetTwo (P : Measure X) (r : ℝ) (D : A n→L[ℝ]X)
    (E : S n≃S n) (I : A n→L[ℝ]A n) (y : S n) : A n :=
  I (offset P r D E y)

/-- This is the actual column tangent after compact selection, including
the last coordinate and its normalization, not an arbitrary test. -/
def direction (ζ : Reduction grid (h+1)) (u : Fin (Total grid (h+1))→ℝ)
    (s p : ℝ) : Fin (M grid h)→ℝ :=
  db p (tangent (precisionGain p) (retained grid (h+1) ζ s) u)

def hRead (P : Measure X) (r : ℝ) (D : A n→L[ℝ]X) (E : S n≃S n)
    (k : Joint X→ℝ) (b : Fin n→ℝ) (y : S n) : A n :=
  G (fun x=>Real.log (obs E (raw k b) x/ref P r D x)) y-lift b (Z k b E y)

def firstMark (P : Measure X) (r : ℝ) (D : A n→L[ℝ]X) (E : S n≃S n)
    (k : Joint X→ℝ) (b v : Fin n→ℝ) (p : ℝ) (y : S n) : X :=
  precisionGain p • ((lift b).adjoint (correction k b v E y)+(lift v).adjoint (hRead P r D E k b y))

def secondMark (P : Measure X) (r : ℝ) (D : A n→L[ℝ]X) (E : S n≃S n)
    (I : A n→L[ℝ]A n) (k : Joint X→ℝ) (b : Fin n→ℝ) (y : S n) : A n :=
  I (hRead P r D E k b y)

def sidePoint (a : A n) (q : X×X) : S n := (q.1,a)

def fullPoint (i : Fin n) (a : A n) (q : X×X) : S n := filled i ((q.1,a),q.2)

/-- Exact per-side readback for both marks, with all precision variation
in one normalized old momentum mark and none in its affine maps. -/
theorem read (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : A (M grid h)→L[ℝ]X) (I : A (M grid h)→L[ℝ]A (M grid h))
    (E : S (M grid h)≃S (M grid h)) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hX : ∀y,(E y).1=y.1) (hD : ∀u,D (atom j u).2=0)
    (hSp : ∀y,peek j (E y)=peek j y) (hShift : ∀ y u,E (y+atom j u)=E y+atom j u)
    (ζ : Reduction grid (h+1)) (u : Fin (Total grid (h+1))→ℝ) (s : ℝ)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z) {p : ℝ} (hp : 10≤p)
    (a : A (M grid h)) (q : X×X) :
    let η := Fin.snoc (physicalCoeffs ζ s) 0
    let η' := Fin.snoc (fun i : Fin J=>u (body (p:=grid) (h:=h) i)) 0
    let b := column ζ s p
    let v := direction ζ u s p
    let y := fullPoint j a q
    let x := sidePoint a q
    let z := observedMark k p b E y
    firstMark P r D E k b v p y=offsetOne P r D E η' x+affineOne E η η' x z ∧
    secondMark P r D E I k b y=offsetTwo P r D E I x+affineTwo E I η x z := by
  intro η η' b v y x z
  have hpβ : precisionGain p≠0 := (Real.sqrt_pos.mpr
    (div_pos (by linarith : 0<p) (by linarith : 0<1+p))).ne'
  have hB : physical j (precisionGain p) b=η := V0808GainFixedPhysicalColumns.compact ζ s hp
  have hV : physical j (precisionGain p) v=η' :=
    V0808GainFixedPhysicalColumns.actual (retained grid (h+1) ζ s) u hp
  have h := V0808GainNormalizedAngularMarks.actual P hr D I E hE hI hX j hD hSp hShift
    k hk hkP b v p hpβ y
  simp only [hB,hV] at h
  have hHeld := V0808GainNormalizedAngularMarks.held P hr D E hE hI j hD hSp hShift η η' x q.2
  have hy : y=x+atom j q.2 := rfl
  refine ⟨?_,?_⟩
  · unfold firstMark hRead
    rw [h.2.2.1,hy,hHeld.1,hHeld.2.1,hHeld.2.2]
    exact add_comm _ _
  · unfold secondMark hRead
    rw [h.2.2.2,hy,hHeld.1,hHeld.2.2]
    exact add_comm _ _

private theorem of_projection_data (ν : Measure X) (κ : Kernel X X) [IsMarkovKernel κ]
    (a : ℝ) (t : ℝ→ℝ) (F : X×X→X) (hF : StronglyMeasurable F)
    (hL : MemLp F 2 (ν ⊗ₘ κ)) (f : ℝ→X×X→X)
    (hc : ∀p∈Icc a (a+1),∀x : X,Continuous (fun o=>f p (x,o)))
    (he : let μ := ν ⊗ₘ κ.prod (Kernel.const X (stdGaussian X))
      ∀ᵐ p ∂(volume : Measure ℝ).restrict (Icc a (a+1)),
        let Y := fun w : X×(X×X)=>(w.1,OUGradientBudget.observedPair (t p) w.2)
        μ[fun w=>F (w.1,w.2.1) | (inferInstance : MeasurableSpace (X×X)).comap Y] =ᵐ[μ] f p ∘ Y) :
    ProjectedMark ν κ a t F f := by
  refine ⟨hF,hL,?_,he⟩
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with p hp
  exact ae_of_all _ (hc p hp)

/-- The actual normalized pair of marks may use only the sold high L²
moments. Continuity and boundedness are on the fixed side maps, not
hypotheses about the lower signed scalar or about its size. -/
theorem projected (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : A (M grid h)→L[ℝ]X) (I : A (M grid h)→L[ℝ]A (M grid h))
    (E : S (M grid h)≃S (M grid h)) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hX : ∀y,(E y).1=y.1) (hD : ∀u,D (atom j u).2=0)
    (hSp : ∀y,peek j (E y)=peek j y) (hShift : ∀ y u,E (y+atom j u)=E y+atom j u)
    (ζ : Reduction grid (h+1)) (u : Fin (Total grid (h+1))→ℝ) (s : ℝ)
    (k : ℝ→Joint X→ℝ) (hk : ∀p≥10,ContDiff ℝ 2 (k p)) (hkP : ∀p≥10,∀z,0<k p z)
    (a : A (M grid h)) (ν : Measure X) [IsProbabilityMeasure ν]
    (κ : Kernel X X) [IsMarkovKernel κ] (ℓ v : ℝ) (hv : 10≤v) (t : ℝ→ℝ) :
    let η := Fin.snoc (physicalCoeffs ζ s) 0
    let η' := Fin.snoc (fun i : Fin J=>u (body (p:=grid) (h:=h) i)) 0
    let b := column ζ s
    let W := fun q : X×X=>fullPoint j a q
    let A₁ := fun x=>affineOne E η η' (x,a)
    let A₂ := fun x=>affineTwo E I η (x,a)
    let B₁ := fun x=>offsetOne P r D E η' (x,a)
    let B₂ := fun x=>offsetTwo P r D E I (x,a)
    let Z := fun p q=>observedMark (k p) p (b p) E (W q)
    let F := fun p q=>firstMark P r D E (k p) (b p) (direction ζ u s p) p (W q)
    let H := fun p q=>secondMark P r D E I (k p) (b p) (W q)
    ProjectedMark ν κ ℓ t (Z v) (fun p=>Z (max 10 p)) →
    Continuous A₁ → Continuous A₂ → Continuous B₁ → Continuous B₂ →
    (∃ C,∀x,‖A₁ x‖≤C) → (∃ C,∀x,‖A₂ x‖≤C) →
    MemLp (F v) 2 (ν ⊗ₘ κ) → MemLp (H v) 2 (ν ⊗ₘ κ) →
    ProjectedMark ν κ ℓ t (F v) (fun p=>F (max 10 p)) ∧
      ProjectedMark ν κ ℓ t (H v) (fun p=>H (max 10 p)) := by
  intro η η' b W A₁ A₂ B₁ B₂ Z F H hz ha₁ ha₂ hb₁ hb₂ hC₁ hC₂ hF hH
  obtain ⟨C₁,hC₁⟩ := hC₁
  obtain ⟨C₂,hC₂⟩ := hC₂
  have hEq (p : ℝ) (hp : 10≤p) :
      F p=(fun q=>B₁ q.1+A₁ q.1 (Z p q)) ∧ H p=(fun q=>B₂ q.1+A₂ q.1 (Z p q)) := by
    constructor
    · funext q
      exact (read P hr D I E hE hI hX hD hSp hShift ζ u s (k p)
        (hk p hp) (hkP p hp) hp a q).1
    · funext q
      exact (read P hr D I E hE hI hX hD hSp hShift ζ u s (k p)
        (hk p hp) (hkP p hp) hp a q).2
  have eF : (fun p=>F (max 10 p))=(fun p q=>B₁ q.1+A₁ q.1 (Z (max 10 p) q)) :=
    funext (fun p=>(hEq _ (le_max_left _ _)).1)
  have eH : (fun p=>H (max 10 p))=(fun p q=>B₂ q.1+A₂ q.1 (Z (max 10 p) q)) :=
    funext (fun p=>(hEq _ (le_max_left _ _)).2)
  rw [(hEq v hv).1] at hF
  rw [(hEq v hv).2] at hH
  rw [eF,eH,(hEq v hv).1,(hEq v hv).2]
  exact ⟨V0808GainProjectedAffineMark.actual_of_uniform ν κ ℓ t _ _ hz A₁ B₁
    ha₁ hb₁ C₁ hC₁ hF,
    V0808GainProjectedAffineMark.actual_of_uniform ν κ ℓ t _ _ hz A₂ B₂
    ha₂ hb₂ C₂ hC₂ hH⟩

/-- The two original lower marks on exactly the chronological selected
chart. The only costs taken as data are upper L² moments of each fixed
native mark; neither lower conditional equality nor any signed window
bound is a hypothesis. On this law the normalized base projection comes
from the original phase at step+1, including its exact old density. -/
theorem original {rows m : ℕ} {q L : ℝ} (F : Frame rows q L X) (depth : ℕ)
    {ξ : ℝ} (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (step : ℕ)
    (P : Measure X) [IsProbabilityMeasure P] {rad : ℝ} (hRad : 0<rad)
    (r : Slots (M grid h) m) (hr : r.rows.Nodup) (hoff : j∉r.rows)
    (e : ColdStartV13.VisitTriangularTrace.Tape X m≃ColdStartV13.VisitTriangularTrace.Tape X m)
    (he : ContDiff ℝ 3 e) (hei : ContDiff ℝ 3 e.symm)
    (D : A (M grid h)→L[ℝ]X) (I : A (M grid h)→L[ℝ]A (M grid h))
    (hD : ∀u,D (atom j u).2=0)
    (hp : 1≤grid) (ζ : Reduction grid (h+1))
    (u : Fin (Total grid (h+1))→ℝ) {s a v : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (ha : 10≤a) (hav : a+1<v) :
    let E := chart r hr e
    let η := physicalCoeffs ζ s
    let c := ∑i,(η i)^2
    let Λ := phaseLaw F depth ξ history (step+1)
    let ℓ := length (history step).1 (history step).2
    let pre := beforeNoiseLaw (phaseLaw F depth ξ history step) (baseLaw rows (depth+1) d) ℓ
      (frozenImpulse F depth (history step).1 (history step).2)
    let k := canonical pre ℓ ξ
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (step+1)).1
    let R₀ := Λ.map Prod.swap
    letI : IsProbabilityMeasure R₀ :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    let hj := VisitTraceExtension.parallelChart_jets r.pack r.fill (pack_fill r hr) e he hei
    let H := lawSource id η E R₀ (stdGaussian (A (J+1)))
    letI : IsProbabilityMeasure H := lawSource_prob id measurable_id η E hj.1.continuous R₀ _
    let R := retainedSwap H.fst
    letI : IsProbabilityMeasure R := retainedSwap_prob H.fst
    let spareK := sourceSpareKernel H.condKernel (fun _=>c) (contraction η ∘ E.symm) v
    letI : IsMarkovKernel spareK := sourceSpareKernel_markov H.condKernel measurable_const
      ((contraction η).continuous.measurable.comp hj.2.continuous.measurable) v
    letI := sideSpareKernel_markov spareK
    let K := fun b=> (sideSpareKernel spareK).comap (Prod.mk b) measurable_prodMk_left
    letI : ∀b,IsMarkovKernel (K b) := fun _=>inferInstance
    let η₀ := Fin.snoc η 0
    let η' := Fin.snoc (fun i : Fin J=>u (body (p:=grid) (h:=h) i)) 0
    let F₁ := fun b p x=>firstMark P rad D E (k p) (column ζ s p)
      (direction ζ u s p) p (fullPoint j b x)
    let F₂ := fun b p x=>secondMark P rad D E I (k p) (column ζ s p) (fullPoint j b x)
    (∀y,(E y).1=y.1) →
    (∀ᵐ b ∂R.fst,
      Continuous (fun x=>affineOne E η₀ η' (x,b)) ∧
      Continuous (fun x=>affineTwo E I η₀ (x,b)) ∧
      Continuous (fun x=>offsetOne P rad D E η' (x,b)) ∧
      Continuous (fun x=>offsetTwo P rad D E I (x,b)) ∧
      (∃ C,∀x,‖affineOne E η₀ η' (x,b)‖≤C) ∧
      (∃ C,∀x,‖affineTwo E I η₀ (x,b)‖≤C) ∧
      MemLp (F₁ b v) 2 (R.condKernel b ⊗ₘ K b) ∧
      MemLp (F₂ b v) 2 (R.condKernel b ⊗ₘ K b)) →
    ∀ᵐ b ∂R.fst,
      ProjectedMark (R.condKernel b) (K b) a (ouPrecisionClock c v)
        (F₁ b v) (fun p=>F₁ b (max 10 p)) ∧
      ProjectedMark (R.condKernel b) (K b) a (ouPrecisionClock c v)
        (F₂ b v) (fun p=>F₂ b (max 10 p)) := by
  intro E η c Λ ℓ pre k R₀ hE H R spareK K η₀ η' F₁ F₂ hX hUpper
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (step+1)).1
  let : IsProbabilityMeasure R₀ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure H := lawSource_prob id measurable_id η E hE.1.continuous R₀ _
  let : IsProbabilityMeasure R := retainedSwap_prob H.fst
  let : IsMarkovKernel spareK := sourceSpareKernel_markov H.condKernel measurable_const
    ((contraction η).continuous.measurable.comp hE.2.continuous.measurable) v
  let : IsMarkovKernel (sideSpareKernel spareK) := sideSpareKernel_markov spareK
  let : ∀b,IsMarkovKernel (K b) := fun _=>inferInstance
  obtain ⟨hsp,hShift⟩ := V0808GainNativeSpareShift.chart_spare r hr e j hoff
  have hbase := V0808GainNativeWindowProjection.actual F depth hξ history step P hp
    ζ rfl hs r hr hoff e he hei ha hav
  have hk := (V0808CanonicalOldLikelihood.actual F depth hξ history step).2
  have hv : 10≤v := by linarith
  filter_upwards [hUpper,hbase] with b hb hz
  let Z := fun p x=>observedMark (k p) p (column ζ s p) E (fullPoint j b x)
  have hZ : ProjectedMark (R.condKernel b) (K b) a (ouPrecisionClock c v)
      (Z v) (fun p=>Z (max 10 p)) :=
    of_projection_data _ _ _ _ _ hz.1 hz.2.1 _ hz.2.2.2.2.1 hz.2.2.2.2.2
  obtain ⟨ha₁,ha₂,hb₁,hb₂,hA₁,hA₂,hF₁,hF₂⟩ := hb
  exact projected P hRad D I E hE.1 hE.2 hX hD hsp hShift ζ u s k
    (fun p hp=>(hk p hp).1) (fun p hp=>(hk p hp).2.1)
    b _ _ a v hv _ hZ ha₁ ha₂ hb₁ hb₂ hA₁ hA₂ hF₁ hF₂

end
end ColdStartV13.V0808GainChronologicalMixedMarks
#assert_standard_axioms ColdStartV13.V0808GainChronologicalMixedMarks.read
#assert_standard_axioms ColdStartV13.V0808GainChronologicalMixedMarks.projected

#assert_standard_axioms ColdStartV13.V0808GainChronologicalMixedMarks.original
