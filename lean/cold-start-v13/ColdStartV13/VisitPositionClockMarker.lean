import ColdStartV13.VisitPositionBesselMark
import ColdStartV13.VisitPositionAugmentedHessian
import ColdStartV13.VisitRelativeScoreSlots
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The literal retained-position Bochner clock T and its position derivative.
The Bessel mark window measures physical Hilbert–Schmidt costs of that same
T, with the original unnormalized sign-selecting interval. -/
namespace ColdStartV13.VisitPositionClockMarker

open MeasureTheory ProbabilityTheory Filter Set Real Finset InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionBesselMark
open ColdStartV13.VisitRetainedOUProjection ColdStartV13.VisitMomentumClock
open ColdStartV13.OUIntegratedMark ColdStartV13.OUGradientBudget
open ColdStartV13.VisitDerivativeBump ColdStartV13.VisitDerivativeWindowBudget
open ColdStartV13.VisitRetainedDerivativeBudget (readDerivative)
open ColdStartV13.VisitPositionAugmentedHessian
open ColdStartV13.VisitGramGeometry (hsSq)
open scoped RealInnerProductSpace ContDiff Topology ENNReal
noncomputable section

set_option maxSynthPendingDepth 4

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "S" => (V I×V I)
local notation "Op" => (V I →L[ℝ] V I)
local notation "Mark" => I ⊕ (I×I)
local notation "Γ" => (stdGaussian (V I))

def momentumSlot : (S →L[ℝ] V I) →L[ℝ] Op :=
  (ContinuousLinearMap.compL ℝ (V I) S (V I)).flip (ColdStartV13.VisitRelativeScoreSlots.right)

def momentumBlock (w : S → V I) (z : S) : Op := momentumSlot (fderiv ℝ w z)

def lowerMomentum (c v p : ℝ) (o z : V I) : V I :=
  observedPair (ouPrecisionClock c v p) (o,z)

def retainedBlock (w : ℝ → S → V I) (c v : ℝ) (o x : V I) (q : ℝ×V I) : Op :=
  momentumBlock (w q.1) (x,lowerMomentum c v q.1 o q.2)

def selectedBlock (w : ℝ → S → V I) (c a v : ℝ) (χ : ℝ → ℝ)
    (o x : V I) : Op :=
  ∫ q : ℝ×V I, retainedBlock w c v o x q ∂(bumpLaw a χ).prod Γ

def positionEnvelope (ν : Measure (ℝ×V I)) (R : V I → ℝ×V I → Op) (x : V I) : Prop :=
  ∃ s : Set (V I), ∃ b : ℝ×V I → ℝ,
    s∈𝓝 x ∧ (∀ᶠ y in 𝓝 x, AEStronglyMeasurable (R y) ν) ∧ Integrable (R x) ν ∧
    AEStronglyMeasurable (fun q => fderiv ℝ (fun y => R y q) x) ν ∧ Integrable b ν ∧
    ∀ᵐ q ∂ν, ∀ y ∈ s, ‖fderiv ℝ (fun x' => R x' q) y‖≤b q

omit [DecidableEq I] in
theorem retainedBlock_jet (w : ℝ → S → V I) (c v : ℝ) (o x : V I) (q : ℝ×V I)
    (hw : ContDiff ℝ 2 (w q.1)) (u z : V I) :
    fderiv ℝ (fun y => retainedBlock w c v o y q) x u z =
      fderiv ℝ (fderiv ℝ (w q.1)) (x,lowerMomentum c v q.1 o q.2) (u,0) (0,z) := by
  let o' := lowerMomentum c v q.1 o q.2
  let P := (fun y : V I => (y,o'))
  have hP : HasFDerivAt P (ContinuousLinearMap.inl ℝ (V I) (V I)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const o' x)
  have hD := ((hw.fderiv_right (m:=1) (by norm_num)).differentiable_one (x,o')).hasFDerivAt
  have hh := ((momentumSlot (I:=I)).hasFDerivAt.comp x (hD.comp x hP)).fderiv
  change fderiv ℝ (momentumSlot ∘ fderiv ℝ (w q.1) ∘ P) x u z = _
  rw [hh]
  rfl

omit [DecidableEq I] in
theorem retainedBlock_differentiable (w : ℝ → S → V I) (c v : ℝ) (o : V I) (q : ℝ×V I)
    (hw : ContDiff ℝ 2 (w q.1)) :
    Differentiable ℝ (fun x => retainedBlock w c v o x q) := by
  have hP : ContDiff ℝ 1 (fun x : V I => (x,lowerMomentum c v q.1 o q.2)) :=
    contDiff_id.prodMk contDiff_const
  exact ((momentumSlot (I:=I)).contDiff.comp
    ((hw.fderiv_right (m:=1) (by norm_num)).comp hP)).differentiable one_ne_zero

omit [DecidableEq I] in
theorem selectedBlock_hasFDerivAt (w : ℝ → S → V I) (c a v : ℝ) (χ : ℝ → ℝ) (x o : V I)
    (hw : ∀ᵐ p ∂bumpLaw a χ, ContDiff ℝ 2 (w p))
    (he : positionEnvelope ((bumpLaw a χ).prod Γ) (retainedBlock w c v o) x) :
    let μ := (bumpLaw a χ).prod Γ
    let D : ℝ×V I → (V I →L[ℝ] Op) := fun q => fderiv ℝ (fun y => retainedBlock w c v o y q) x
    Integrable (retainedBlock w c v o x) μ ∧ Integrable D μ ∧
      HasFDerivAt (selectedBlock w c a v χ o) (∫ q, D q ∂μ) x := by
  intro μ D
  rcases he with ⟨s,b,hs,hM,hI,hD,hB,hDom⟩
  have hw' : ∀ᵐ q : ℝ×V I ∂μ, ContDiff ℝ 2 (w q.1) :=
    (measurePreserving_fst (μ:=bumpLaw a χ) (ν:=Γ)).quasiMeasurePreserving.ae hw
  have hDer : ∀ᵐ q ∂μ, ∀ x'∈s, HasFDerivAt (fun y => retainedBlock w c v o y q)
      (fderiv ℝ (fun y => retainedBlock w c v o y q) x') x' := by
    filter_upwards [hw'] with q hq
    exact fun x' _ => (retainedBlock_differentiable w c v o q hq x').hasFDerivAt
  have hDI : Integrable D μ := hB.mono' hD (hDom.mono fun q hq => hq x (mem_of_mem_nhds hs))
  exact ⟨hI,hDI,hasFDerivAt_integral_of_dominated_of_fderiv_le hs hM hI hD hDom hB hDer⟩

def entryTest (u z : V I) : Op →L[ℝ] ℝ :=
  (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (V I) z)

def entryJetTest (u z t : V I) : (V I →L[ℝ] Op) →L[ℝ] ℝ :=
  (entryTest u z).comp (ContinuousLinearMap.apply ℝ Op t)

omit [DecidableEq I] in
theorem entryTest_apply (u z : V I) (F : Op) : entryTest u z F = ⟪u,F z⟫_ℝ := rfl
omit [DecidableEq I] in
theorem entryJetTest_apply (u z t : V I) (D : V I →L[ℝ] Op) :
    entryJetTest u z t D = ⟪u,D t z⟫_ℝ := rfl

theorem selected_curvature_mark_eq (M : V I → Op) (w : ℝ → S → V I)
    (c a v : ℝ) (χ : ℝ → ℝ) (hχM : Measurable χ) (hχ : ∀ p,0≤χ p ∧ χ p≤1)
    (x o : V I) (hw : ∀ᵐ p ∂bumpLaw a χ, ContDiff ℝ 2 (w p))
    (hI : Integrable (retainedBlock w c v o x) ((bumpLaw a χ).prod Γ)) (i k : I) :
    (∫ p in Icc a (a+1), χ p*windowDerivative (marks M w) c v p (Sum.inl i,k) (x,o)) =
      ⟪std i, M x (selectedBlock w c a v χ o x (std k))⟫_ℝ := by
  let : IsFiniteMeasure (bumpLaw a χ) := (bumpLaw_subprobability a χ (fun p => (hχ p).2)).1
  let B := retainedBlock w c v o x
  let A := (entryTest (std i) (std k)).comp ((compL ℝ (V I) (V I) (V I)) (M x))
  rw [←bumpLaw_integral a χ _ hχM (fun p => (hχ p).1)]
  calc
    _ = ∫ p, ∫ z, A (B (p,z)) ∂Γ ∂bumpLaw a χ := by
      apply integral_congr_ae
      filter_upwards [hw] with p hp
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        change readDerivative (marks M w p) (Sum.inl i) k
          (retainedRead (ouPrecisionClock c v p) ((x,o),z)) = A (B (p,z))
        rw [mark_derivative_curvature M w p hp]
        rfl
    _ = _ := by
      rw [←integral_prod _ (A.integrable_comp hI),A.integral_comp_comm hI]
      rfl

theorem selected_spatial_mark_eq (M : V I → Op) (w : ℝ → S → V I)
    (c a v : ℝ) (χ : ℝ → ℝ) (hχM : Measurable χ) (hχ : ∀ p,0≤χ p ∧ χ p≤1)
    (x o : V I) (hw : ∀ᵐ p ∂bumpLaw a χ, ContDiff ℝ 2 (w p))
    (he : positionEnvelope ((bumpLaw a χ).prod Γ) (retainedBlock w c v o) x) (j i k : I) :
    (∫ p in Icc a (a+1), χ p*windowDerivative (marks M w) c v p (Sum.inr (j,i),k) (x,o)) =
      ⟪std i, fderiv ℝ (selectedBlock w c a v χ o) x (std j) (std k)⟫_ℝ := by
  let : IsFiniteMeasure (bumpLaw a χ) := (bumpLaw_subprobability a χ (fun p => (hχ p).2)).1
  let D := fun q => fderiv ℝ (fun y => retainedBlock w c v o y q) x
  let A := entryJetTest (std i) (std k) (std j)
  obtain ⟨_,hD,hd⟩ := selectedBlock_hasFDerivAt w c a v χ x o hw he
  rw [hd.fderiv,←bumpLaw_integral a χ _ hχM (fun p => (hχ p).1)]
  calc
    _ = ∫ p, ∫ z, A (D (p,z)) ∂Γ ∂bumpLaw a χ := by
      apply integral_congr_ae
      filter_upwards [hw] with p hp
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        change readDerivative (marks M w p) (Sum.inr (j,i)) k
          (retainedRead (ouPrecisionClock c v p) ((x,o),z)) = A (D (p,z))
        rw [mark_derivative_spatial_commute M w p hp]
        change _ = ⟪std i,fderiv ℝ (fun y => retainedBlock w c v o y (p,z)) x (std j) (std k)⟫_ℝ
        rw [retainedBlock_jet w c v o x (p,z) hp]
        rfl
    _ = _ := by
      rw [←integral_prod _ (A.integrable_comp hD),A.integral_comp_comm hD]
      rfl

def localClockJet (w : ℝ → S → V I) (c a v : ℝ) (χ : ℝ → ℝ) (x o : V I) : ℝ :=
  ∑ j, hsSq (std (I:=I)) (fderiv ℝ (selectedBlock w c a v χ o) x (std j))

theorem selected_mark_clock_exact (M : V I → Op) (w : ℝ → S → V I)
    (c a v : ℝ) (χ : ℝ → ℝ) (hχM : Measurable χ) (hχ : ∀ p,0≤χ p ∧ χ p≤1)
    (x o : V I) (hw : ∀ᵐ p ∂bumpLaw a χ, ContDiff ℝ 2 (w p))
    (he : positionEnvelope ((bumpLaw a χ).prod Γ) (retainedBlock w c v o) x) :
    (∑ k : Mark×I, (∫ p in Icc a (a+1), χ p*windowDerivative (marks M w) c v p k (x,o))^2) =
      hsSq (std (I:=I)) ((M x).comp (selectedBlock w c a v χ o x))+
        localClockJet w c a v χ x o := by
  have hI := (selectedBlock_hasFDerivAt w c a v χ x o hw he).1
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp_rw [selected_curvature_mark_eq M w c a v χ hχM hχ x o hw hI,
    Fintype.sum_prod_type,selected_spatial_mark_eq M w c a v χ hχM hχ x o hw he]
  congr 1
  · rw [sum_comm]
    simp only [(std (I:=I)).sum_sq_inner_right,hsSq,comp_apply]
  · unfold localClockJet
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    simp only [(std (I:=I)).sum_sq_inner_right,hsSq]

/-- The source shifted precision window on the literal operator T
and its actual derivative. All laws and the window weights are unchanged. -/
theorem actual_selected_clock_mark_budget (ν : Measure S) [IsProbabilityMeasure ν]
    {c a v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (χ : ℝ → ℝ) (hχM : Measurable χ) (hχ : ∀ p,0≤χ p ∧ χ p≤1)
    (M : V I → Op) (w : ℝ → S → V I) (hM : Continuous M)
    (hw : ∀ᵐ p ∂bumpLaw a χ, ContDiff ℝ 2 (w p))
    (he : ∀ᵐ y : S ∂ν, positionEnvelope ((bumpLaw a χ).prod Γ) (retainedBlock w c v y.2) y.1)
    (hNorm : ∀ᵐ p ∂bumpLaw a χ, ∀ j, MemLp (marks M w p j) 2
      (retainedLower ν (ouPrecisionClock c v p)))
    (hD : ∀ᵐ p ∂bumpLaw a χ, ∀ j i, Integrable (fun z : S×V I =>
      readDerivative (marks M w p) j i (retainedRead (ouPrecisionClock c v p) z)) (ν.prod Γ))
    (hKernel : ∀ k : Mark×I, MemLp
      (fun q : ℝ×S => windowDerivative (marks M w) c v q.1 k q.2) 2 ((bumpLaw a χ).prod ν))
    (hInt : Integrable (fun p => ∫ o, ‖M o.1 (w p o)‖^2+∑ i, ‖posDeriv (w p) o i‖^2
      ∂retainedLower ν (ouPrecisionClock c v p)) (bumpLaw a χ)) :
    (∫ y : S, hsSq (std (I:=I)) ((M y.1).comp (selectedBlock w c a v χ y.2 y.1))+
      localClockJet w c a v χ y.1 y.2 ∂ν) ≤
      (4*v^2)*(∫ p in Icc a (a+1),
        χ p*(∫ o, ‖M o.1 (w p o)‖^2+∑ i, ‖posDeriv (w p) o i‖^2
          ∂retainedLower ν (ouPrecisionClock c v p))) := by
  let L := fun y : S => ∑ k : Mark×I,
    (∫ p in Icc a (a+1), χ p*windowDerivative (marks M w) c v p k y)^2
  have hEq : (∫ y : S, L y ∂ν) =
      ∫ y : S, hsSq (std (I:=I)) ((M y.1).comp (selectedBlock w c a v χ y.2 y.1))+
        localClockJet w c a v χ y.1 y.2 ∂ν := by
    apply integral_congr_ae
    filter_upwards [he] with y hy
    exact selected_mark_clock_exact M w c a v χ hχM hχ y.1 y.2 hw hy
  rw [←hEq]
  exact source_selected_position_mark_budget ν hc₀ hc₁ ha hv χ hχM hχ M w hM hw hNorm hD hKernel hInt

end
end ColdStartV13.VisitPositionClockMarker
