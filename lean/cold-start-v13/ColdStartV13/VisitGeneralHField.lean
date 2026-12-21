import ColdStartV13.VisitGeneralSelectedScore
import ColdStartV13.VisitGeneralHWindow
namespace ColdStartV13.VisitGeneralHField
open ColdStartV13.VisitGeneralSelectedScore (chosen)
open ColdStartV13.VisitGeneralHWindow (wd selected_marks)
open ColdStartV13.VisitPositionClockMarker (momentumSlot momentumBlock positionEnvelope entryTest entryJetTest)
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


def read (t : ℝ→ℝ) (p : ℝ) (o z : V I) := observedPair (t p) (o,z)
def block (w : ℝ→S→V I) (t : ℝ→ℝ) (o x : V I) (q : ℝ×V I) := momentumBlock (w q.1) (x,read t q.1 o q.2)
omit [DecidableEq I] in
theorem block_jet (w : ℝ → S → V I) (t : ℝ→ℝ) (o x : V I) (q : ℝ×V I)
    (hw : ContDiff ℝ 2 (w q.1)) (u z : V I) :
    fderiv ℝ (fun y => block w t o y q) x u z =
      fderiv ℝ (fderiv ℝ (w q.1)) (x,read t q.1 o q.2) (u,0) (0,z) := by
  let o' := read t q.1 o q.2
  let P := (fun y : V I => (y,o'))
  have hP : HasFDerivAt P (ContinuousLinearMap.inl ℝ (V I) (V I)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const o' x)
  have hD := ((hw.fderiv_right (m:=1) (by norm_num)).differentiable_one (x,o')).hasFDerivAt
  have hh := ((momentumSlot (I:=I)).hasFDerivAt.comp x (hD.comp x hP)).fderiv
  change fderiv ℝ (momentumSlot ∘ fderiv ℝ (w q.1) ∘ P) x u z = _
  rw [hh]
  rfl

omit [DecidableEq I] in
theorem block_differentiable (w : ℝ → S → V I) (t : ℝ→ℝ) (o : V I) (q : ℝ×V I)
    (hw : ContDiff ℝ 2 (w q.1)) :
    Differentiable ℝ (fun x => block w t o x q) := by
  have hP : ContDiff ℝ 1 (fun x : V I => (x,read t q.1 o q.2)) :=
    contDiff_id.prodMk contDiff_const
  exact ((momentumSlot (I:=I)).contDiff.comp
    ((hw.fderiv_right (m:=1) (by norm_num)).comp hP)).differentiable one_ne_zero

omit [DecidableEq I] in
theorem chosen_hasFDerivAt (w : ℝ → S → V I) (t : ℝ→ℝ) (a : ℝ) (χ : ℝ → ℝ) (x o : V I)
    (hw : ∀ᵐ p ∂bumpLaw a χ, ContDiff ℝ 2 (w p))
    (he : positionEnvelope ((bumpLaw a χ).prod Γ) (block w t o) x) :
    let μ := (bumpLaw a χ).prod Γ
    let D : ℝ×V I → (V I →L[ℝ] Op) := fun q => fderiv ℝ (fun y => block w t o y q) x
    Integrable (block w t o x) μ ∧ Integrable D μ ∧
      HasFDerivAt (chosen w t a χ o) (∫ q, D q ∂μ) x := by
  intro μ D
  rcases he with ⟨s,b,hs,hM,hI,hD,hB,hDom⟩
  have hw' : ∀ᵐ q : ℝ×V I ∂μ, ContDiff ℝ 2 (w q.1) :=
    (measurePreserving_fst (μ:=bumpLaw a χ) (ν:=Γ)).quasiMeasurePreserving.ae hw
  have hDer : ∀ᵐ q ∂μ, ∀ x'∈s, HasFDerivAt (fun y => block w t o y q)
      (fderiv ℝ (fun y => block w t o y q) x') x' := by
    filter_upwards [hw'] with q hq
    exact fun x' _ => (block_differentiable w t o q hq x').hasFDerivAt
  have hDI : Integrable D μ := hB.mono' hD (hDom.mono fun q hq => hq x (mem_of_mem_nhds hs))
  exact ⟨hI,hDI,hasFDerivAt_integral_of_dominated_of_fderiv_le hs hM hI hD hDom hB hDer⟩

theorem selected_curvature_mark_eq (M : V I → Op) (w : ℝ → S → V I)
    (t : ℝ→ℝ) (a : ℝ) (χ : ℝ → ℝ) (hχM : Measurable χ) (hχ : ∀ p,0≤χ p ∧ χ p≤1)
    (x o : V I) (hw : ∀ᵐ p ∂bumpLaw a χ, ContDiff ℝ 2 (w p))
    (hI : Integrable (block w t o x) ((bumpLaw a χ).prod Γ)) (i k : I) :
    (∫ p in Icc a (a+1), χ p*wd (marks M w) t p (Sum.inl i,k) (x,o)) =
      ⟪std i, M x (chosen w t a χ o x (std k))⟫_ℝ := by
  let : IsFiniteMeasure (bumpLaw a χ) := (bumpLaw_subprobability a χ (fun p => (hχ p).2)).1
  let B := block w t o x
  let A := (entryTest (std i) (std k)).comp ((compL ℝ (V I) (V I) (V I)) (M x))
  rw [←bumpLaw_integral a χ _ hχM (fun p => (hχ p).1)]
  calc
    _ = ∫ p, ∫ z, A (B (p,z)) ∂Γ ∂bumpLaw a χ := by
      apply integral_congr_ae
      filter_upwards [hw] with p hp
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        change readDerivative (marks M w p) (Sum.inl i) k
          (retainedRead (t p) ((x,o),z)) = A (B (p,z))
        rw [mark_derivative_curvature M w p hp]
        rfl
    _ = _ := by
      rw [←integral_prod _ (A.integrable_comp hI),A.integral_comp_comm hI]
      rfl

theorem selected_spatial_mark_eq (M : V I → Op) (w : ℝ → S → V I)
    (t : ℝ→ℝ) (a : ℝ) (χ : ℝ → ℝ) (hχM : Measurable χ) (hχ : ∀ p,0≤χ p ∧ χ p≤1)
    (x o : V I) (hw : ∀ᵐ p ∂bumpLaw a χ, ContDiff ℝ 2 (w p))
    (he : positionEnvelope ((bumpLaw a χ).prod Γ) (block w t o) x) (j i k : I) :
    (∫ p in Icc a (a+1), χ p*wd (marks M w) t p (Sum.inr (j,i),k) (x,o)) =
      ⟪std i, fderiv ℝ (chosen w t a χ o) x (std j) (std k)⟫_ℝ := by
  let : IsFiniteMeasure (bumpLaw a χ) := (bumpLaw_subprobability a χ (fun p => (hχ p).2)).1
  let D := fun q => fderiv ℝ (fun y => block w t o y q) x
  let A := entryJetTest (std i) (std k) (std j)
  obtain ⟨_,hD,hd⟩ := chosen_hasFDerivAt w t a χ x o hw he
  rw [hd.fderiv,←bumpLaw_integral a χ _ hχM (fun p => (hχ p).1)]
  calc
    _ = ∫ p, ∫ z, A (D (p,z)) ∂Γ ∂bumpLaw a χ := by
      apply integral_congr_ae
      filter_upwards [hw] with p hp
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        change readDerivative (marks M w p) (Sum.inr (j,i)) k
          (retainedRead (t p) ((x,o),z)) = A (D (p,z))
        rw [mark_derivative_spatial_commute M w p hp]
        change _ = ⟪std i,fderiv ℝ (fun y => block w t o y (p,z)) x (std j) (std k)⟫_ℝ
        rw [block_jet w t o x (p,z) hp]
        rfl
    _ = _ := by
      rw [←integral_prod _ (A.integrable_comp hD),A.integral_comp_comm hD]
      rfl

def jet (w : ℝ → S → V I) (t : ℝ→ℝ) (a : ℝ) (χ : ℝ → ℝ) (x o : V I) : ℝ :=
  ∑ j, hsSq (std (I:=I)) (fderiv ℝ (chosen w t a χ o) x (std j))

theorem selected_mark_clock_exact (M : V I → Op) (w : ℝ → S → V I)
    (t : ℝ→ℝ) (a : ℝ) (χ : ℝ → ℝ) (hχM : Measurable χ) (hχ : ∀ p,0≤χ p ∧ χ p≤1)
    (x o : V I) (hw : ∀ᵐ p ∂bumpLaw a χ, ContDiff ℝ 2 (w p))
    (he : positionEnvelope ((bumpLaw a χ).prod Γ) (block w t o) x) :
    (∑ k : Mark×I, (∫ p in Icc a (a+1), χ p*wd (marks M w) t p k (x,o))^2) =
      hsSq (std (I:=I)) ((M x).comp (chosen w t a χ o x))+
        jet w t a χ x o := by
  have hI := (chosen_hasFDerivAt w t a χ x o hw he).1
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp_rw [selected_curvature_mark_eq M w t a χ hχM hχ x o hw hI,
    Fintype.sum_prod_type,selected_spatial_mark_eq M w t a χ hχM hχ x o hw he]
  congr 1
  · rw [sum_comm]
    simp only [(std (I:=I)).sum_sq_inner_right,hsSq,comp_apply]
  · unfold jet
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    simp only [(std (I:=I)).sum_sq_inner_right,hsSq]

/-- The source shifted precision window on the literal operator T
and its actual derivative. All laws and the window weights are unchanged. -/
theorem actual_selected_clock_mark_budget (ν : Measure S) [IsProbabilityMeasure ν]
    (t : ℝ→ℝ) {a Z : ℝ} (hTime : ∀p∈Icc a (a+1), 0<t p ∧ (√(1-exp (-2*t p)))⁻¹^2≤Z)
    (χ : ℝ → ℝ) (hχM : Measurable χ) (hχ : ∀ p,0≤χ p ∧ χ p≤1)
    (M : V I → Op) (w : ℝ → S → V I) (hM : Continuous M)
    (hw : ∀ᵐ p ∂bumpLaw a χ, ContDiff ℝ 2 (w p))
    (he : ∀ᵐ y : S ∂ν, positionEnvelope ((bumpLaw a χ).prod Γ) (block w t y.2) y.1)
    (hNorm : ∀ᵐ p ∂bumpLaw a χ, ∀ j, MemLp (marks M w p j) 2
      (retainedLower ν (t p)))
    (hD : ∀ᵐ p ∂bumpLaw a χ, ∀ j i, Integrable (fun z : S×V I =>
      readDerivative (marks M w p) j i (retainedRead (t p) z)) (ν.prod Γ))
    (hKernel : ∀ k : Mark×I, MemLp
      (fun q : ℝ×S => wd (marks M w) t q.1 k q.2) 2 ((bumpLaw a χ).prod ν))
    (hInt : Integrable (fun p => ∫ o, ‖M o.1 (w p o)‖^2+∑ i, ‖posDeriv (w p) o i‖^2
      ∂retainedLower ν (t p)) (bumpLaw a χ)) :
    (∫ y : S, hsSq (std (I:=I)) ((M y.1).comp (chosen w t a χ y.2 y.1))+
      jet w t a χ y.1 y.2 ∂ν) ≤
      (Z)*(∫ p in Icc a (a+1),
        χ p*(∫ o, ‖M o.1 (w p o)‖^2+∑ i, ‖posDeriv (w p) o i‖^2
          ∂retainedLower ν (t p))) := by
  let L := fun y : S => ∑ k : Mark×I,
    (∫ p in Icc a (a+1), χ p*wd (marks M w) t p k y)^2
  have hEq : (∫ y : S, L y ∂ν) =
      ∫ y : S, hsSq (std (I:=I)) ((M y.1).comp (chosen w t a χ y.2 y.1))+
        jet w t a χ y.1 y.2 ∂ν := by
    apply integral_congr_ae
    filter_upwards [he] with y hy
    exact selected_mark_clock_exact M w t a χ hχM hχ y.1 y.2 hw hy
  rw [←hEq]
  exact selected_marks ν t hTime χ hχM hχ M w hM hw hNorm hD hKernel hInt

end
end ColdStartV13.VisitGeneralHField
#print axioms ColdStartV13.VisitGeneralHField.actual_selected_clock_mark_budget
