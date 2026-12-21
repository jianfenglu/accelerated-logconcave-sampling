import ColdStartV13.V0808MixedT4LowerRowLaw
import ColdStartV13.V0808MixedT4UpperL2
import ColdStartV13.V0808DirectCenteredUpperFourth
import ColdStartV13.VisitActualSpareSpectralTail
import ColdStartV13.VisitPrecisionAverage
import ColdStartV13.VisitJointSpectralScore
import ColdStartV13.VisitSpectralTailDecay

/-! One global centered fourth on the actual tape and one conditional
kernel-operator tail, both on the original retained (x,erased) law.
Only the literal selected-block equality and its Borel realization
are isolated in the analytic inputs of the intermediate receiver. -/
namespace ColdStartV13.V0808MixedT4WeightedQ
open Set Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal MeasureTheory Gradient
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitMatrixEntropyEndpoints (dimension)
open ColdStartV13.VisitMomentumRegression
  (absoluteGain physicalMomentumLaw physical_law_is_absolute_observation)
open ColdStartV13.VisitPhysicalMomentumLower (physicalClockOperator)
open ColdStartV13.VisitJointSpectralScore (joint_weighted_spectral_score)
open ColdStartV13.VisitActualSpareSpectralTail (actual_spare_spectral_fourth)
open ColdStartV13.VisitSpectralTailDecay (threshold spectral_tail_negligible_log)
open ColdStartV13.VisitReducedInitialRow (paddedCoeff paddedCoeff_mass)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced_mass)
open ColdStartV13.VisitTerminalAllLabels (size paths paths_inj)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialHeldSideHaar (face literal_face)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe observe_apply)
open ColdStartV13.V0808DirectCenteredUpperScore (centered)
open ColdStartV13.V0808MixedT4PhysicalLower (K retained)
noncomputable section
section Generic
variable {A O X : Type*} [MeasurableSpace A] [MeasurableSpace O]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

private theorem selected_joint_bill (τ : Measure A) [IsProbabilityMeasure τ]
    (K : Kernel A O) [IsMarkovKernel K] (r : A×O→ℝ) (hr : Measurable r)
    (hr₀ : ∀ z,0≤r z) (U : A×O→X) (hU : Measurable U) (J : A→X)
    (h2 : Integrable (fun z=>‖U z‖^2) (τ ⊗ₘ K))
    (h4 : Integrable (fun z=>‖U z-J z.1‖^4) (τ ⊗ₘ K))
    {b C L : ℝ} (hC : 0≤C) (hL : 0≤L)
    (hM : (∫ z,‖U z-J z.1‖^4 ∂(τ ⊗ₘ K)) ≤ (2:ℝ)^(L*C))
    (hT : ∀ᵐ a ∂τ,(∫⁻ o in {o | b<r (a,o)},ENNReal.ofReal (r (a,o)^4) ∂K a) ≤
      ENNReal.ofReal ((2:ℝ)^(-L*(C+8)))) :
    Integrable (fun z=>r z^2*‖U z‖^2) (τ ⊗ₘ K) ∧
    (∫ z,r z^2*‖U z‖^2 ∂(τ ⊗ₘ K)) ≤
      (b^2+2)*(∫ z,‖U z‖^2 ∂(τ ⊗ₘ K))+8*(2:ℝ)^(-4*L) := by
  let δ := (2:ℝ)^(-L*(C+8))
  let M := (2:ℝ)^(L*C)
  have hd : 0≤δ := by unfold δ; positivity
  have hM₀ : 0<M := by unfold M; positivity
  have hd1 : √δ≤1 := by
    refine (sqrt_le_sqrt ?_).trans_eq sqrt_one
    exact rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL) (by linarith))
  have hSM : √δ*√M=(2:ℝ)^(-4*L) := by
    dsimp [δ,M]
    rw [←sqrt_mul (by positivity : 0≤(2:ℝ)^(-L*(C+8))),←rpow_add (by norm_num : 0<(2:ℝ)),
      sqrt_eq_rpow,←rpow_mul (by norm_num : 0≤(2:ℝ))]
    congr 1
    ring
  obtain ⟨hi,h⟩ := joint_weighted_spectral_score τ K r hr hr₀ U hU J h2 h4 hd hM₀ hM hT
  refine ⟨hi,h.trans (add_le_add ?_ ?_)⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg (fun _=>by positivity))
  · rw [mul_assoc,hSM]

end Generic

variable {d : ℕ}
local notation "X" => Space d
local notation "Op" => X→L[ℝ]X

def canonical (C : Data d) (depth : ℕ) (hist : ℕ→ℝ×ℝ)
    (step time : ℕ) (g₁ g₂ : ℝ) : Inputs d where
  C := C
  depth := depth
  ξ := Precision.ξ C.A C.k C.κ
  hist := hist
  step := step
  H := C.H-1+1
  nw := size C.p (C.H-1)
  time := time
  g₁ := g₁
  g₂ := g₂
  paths := paths C.p (C.H-1)

def reassoc (D : Inputs d) (r : (X×D.Erased)×X) : D.Erased×(X×X) :=
  (r.1.2,(r.1.1,r.2))

theorem reassoc_measurable (D : Inputs d) : Measurable (reassoc D) :=
  measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)

theorem exact_face (D : Inputs d) :
    face D.spare=reassoc D ∘ split D.spare := funext (literal_face D.spare)

theorem precision_log (C : Data d) {a v : ℝ} (ha : 10≤a) (ha' : a≤endPoint C.L)
    (hv : v∈Icc (a+2) (a+3)) : log v≤(C.L:ℝ) := by
  have hL₀ : (256:ℕ)≤C.L := by
    change (256:ℕ)≤C.k^2*C.p
    calc
      256 = 16^2 := by norm_num
      _ ≤ C.k^2 := pow_le_pow_left₀ (by decide) C.k16 _
      _ ≤ C.k^2*C.p := Nat.le_mul_of_pos_right _ (by have := C.p1; omega)
  have hL : (256:ℝ)≤(C.L:ℝ) := by exact_mod_cast hL₀
  have hv' : v≤13+100*(C.L:ℝ) := by unfold endPoint at ha'; linarith [hv.2]
  have hBig : 13+100*(C.L:ℝ)≤1+(C.L:ℝ)+(C.L:ℝ)^2/2 := by
    nlinarith only [hL,mul_nonneg (sub_nonneg.mpr hL) (show (0:ℝ)≤C.L by positivity)]
  have hExp := Real.quadratic_le_exp_of_nonneg (show (0:ℝ)≤C.L by positivity)
  have hPos : 0<v := by linarith [hv.1]
  exact (Real.log_le_iff_le_exp hPos).2 (hv'.trans (hBig.trans hExp))

/-- None of the estimates below is conditional on a per-array fourth.
The unresolved selected-block Borel/equality fields are separated
only for this intermediate same-law packet. -/
theorem from_selected (D : Inputs d) {E : D.Ambient≃D.Ambient} {t a v : ℝ}
    (rv : D.Factor E v) (S : (X×D.Erased)×X→Op) (hS : Measurable (fun q=>‖S q‖))
    (J : X×D.Erased→X) (W : D.Erased×(X×X)→X)
    (hW : ∀ q, W (reassoc D q)=D.highFaceMark t rv.fullDensity (reassoc D q)-J q.1)
    (hUC : Continuous (D.highFaceMark t rv.fullDensity))
    (hU₂ : MemLp (D.highFaceMark t rv.fullDensity) 2 ((D.fullLaw E v).map (face D.spare)))
    (hW₄ : Integrable (fun q=>‖W q‖^4) ((D.fullLaw E v).map (face D.spare)))
    {B : ℝ} (hB : 0≤B)
    (hBd : (∫ q,‖W q‖^4 ∂(D.fullLaw E v).map (face D.spare)) ≤ (2:ℝ)^((D.C.L:ℝ)*B))
    (ha : 10≤a) (hav : a≤endPoint D.C.L) (hv : v∈Icc (a+2) (a+3)) (hd : 0<d)
    (χ : ℝ→ℝ) (hχ : Measurable χ) (hχB : ∀ p,0≤χ p ∧ χ p≤1)
    (hPhysical : ∀ᵐ r ∂retained D E,∀ o,
      S (r,o)=physicalClockOperator ((K D rv) r) χ D.retainedMass a (a+1) v o) :
    let μ := D.fullLaw E v
    let U := D.highFaceMark t rv.fullDensity ∘ face D.spare
    let V := fun y=>‖S (split D.spare y)‖^2*‖U y‖^2
    Integrable V μ ∧
      (∫ y,V y ∂μ) ≤ ((threshold (B+8) D.C.L v)^2+2)*(∫ y,‖U y‖^2 ∂μ) +
        8*(2:ℝ)^(-4*(D.C.L:ℝ)) := by
  intro μ U V
  let τ := retained D E
  let κ := K D rv
  let KV := observe κ (absoluteGain D.retainedMass v)
  let : IsProbabilityMeasure τ := rv.retainedProb
  let : IsMarkovKernel κ := rv.unitSpareMarkov
  let : MeasurableSpace Op := borel Op
  let : BorelSpace Op := ⟨rfl⟩
  let u := D.highFaceMark t rv.fullDensity ∘ reassoc D
  let ν := τ ⊗ₘ KV
  have hΓ : μ.map (split D.spare)=ν := rv.fullSplit
  have mSplit : Measurable (split (d:=d) D.spare) := by
    unfold split V0808InitialHeldSideAE.eraseArray V0808InitialHeldSideAE.spare
    fun_prop
  have hFace : μ.map (face D.spare)=ν.map (reassoc D) := by
    rw [exact_face,←Measure.map_map (reassoc_measurable D) mSplit,hΓ]
  have hu : Measurable u := hUC.measurable.comp (reassoc_measurable D)
  have h₂ : Integrable (fun q=>‖u q‖^2) ν := by
    rw [hFace] at hU₂
    have hD := (memLp_map_measure_iff hUC.aestronglyMeasurable (reassoc_measurable D).aemeasurable).1 hU₂
    exact (memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).1 hD
  let W4 := fun q : D.Erased×(X×X)=>‖W q‖^4
  have hWE : W4 ∘ reassoc D=(fun q=>‖u q-J q.1‖^4) := by
    funext q
    exact congrArg (fun z : X=>‖z‖^4) (hW q)
  have hWExact : Integrable W4 (ν.map (reassoc D)) := hFace ▸ hW₄
  have h₄ : Integrable (fun q=>‖u q-J q.1‖^4) ν :=
    hWE ▸ hWExact.comp_measurable (reassoc_measurable D)
  have hWMap : (∫ q,W4 q ∂ν.map (reassoc D))=∫ q,(W4 ∘ reassoc D) q ∂ν :=
    integral_map (reassoc_measurable D).aemeasurable hWExact.aestronglyMeasurable
  have hM : (∫ q,‖u q-J q.1‖^4 ∂ν)≤(2:ℝ)^((D.C.L:ℝ)*B) := by
    calc
      _ = ∫ q,(W4 ∘ reassoc D) q ∂ν :=
        congrArg (fun f : (X×D.Erased)×X→ℝ=>∫ q,f q ∂ν) hWE.symm
      _ = ∫ q,W4 q ∂ν.map (reassoc D) := hWMap.symm
      _ ≤ _ := hFace ▸ hBd
  let c := D.retainedMass
  have hc : 0≤c := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hc' : c≤1/128 :=
    (reduced_mass _ D.reduction (fun j=>(D.reduction_bounds j).1) (fun j=>(D.reduction_bounds j).2)).trans
      (paddedCoeff_mass D.C.p D.H D.nw D.C.p1 D.g₁ D.g₂)
  have hL : (1:ℝ)≤D.C.L := by exact_mod_cast D.C.pars.2.2
  have hd' : 0<dimension (Fin d) := by simpa [dimension] using (Nat.cast_pos.mpr hd : (0:ℝ)<d)
  have hD : (dimension (Fin d))≤(2:ℝ)^D.C.L := by
    simpa [dimension] using (V0808DirectFourthWidth.actual_inputs D.C).1
  have hdL : log (dimension (Fin d))≤D.C.L := by
    refine (Real.log_le_log hd' hD).trans ?_
    rw [Real.log_pow]
    have hLog : log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
    exact mul_le_of_le_one_right (by positivity) hLog
  have hv₁ : 10≤v := by linarith [hv.1]
  have hT := spectral_tail_negligible_log (show 0≤B+8 by linarith) hL
    hv₁ (precision_log D.C ha hav hv) hd' hdL
  let b := threshold (B+8) D.C.L v
  have hTail : ∀ᵐ r ∂τ,(∫⁻ o in {o|b<‖S (r,o)‖},ENNReal.ofReal (‖S (r,o)‖^4) ∂KV r)
      ≤ ENNReal.ofReal ((2:ℝ)^(-(D.C.L:ℝ)*(B+8))) := by
    filter_upwards [hPhysical] with r hr
    simp_rw [hr]
    rw [show KV r=physicalMomentumLaw (κ r) c v from
      (observe_apply κ _ r).trans (physical_law_is_absolute_observation (κ r) c v).symm]
    exact (actual_spare_spectral_fourth (κ r) hχ hχB hc hc' ha
      (by linarith) (by linarith [hv.1]) (by linarith) hd' hT.1).trans
        (ENNReal.ofReal_le_ofReal hT.2)
  have hQ := selected_joint_bill τ KV (fun q=>‖S q‖) hS (fun _=>norm_nonneg _) u hu J h₂ h₄ hB (by positivity) hM hTail
  have hV : (fun q=>‖S q‖^2*‖u q‖^2) ∘ split D.spare=V := by
    funext y
    simp only [V,U,u,Function.comp_apply,congrFun (exact_face D) y]
  have hUmap : (∫ y,‖U y‖^2 ∂μ)=∫ q,‖u q‖^2 ∂ν := by
    rw [←hΓ,integral_map mSplit.aemeasurable (hΓ.symm ▸ h₂.aestronglyMeasurable)]
    simp only [U,u,Function.comp_apply,congrFun (exact_face D)]
  have hI : Integrable (fun q=>‖S q‖^2*‖u q‖^2) (μ.map (split D.spare)) := hΓ.symm ▸ hQ.1
  refine ⟨hV ▸ hI.comp_measurable mSplit,?_⟩
  let Pay := fun q : (X×D.Erased)×X=>‖S q‖^2*‖u q‖^2
  have hMap : (∫ q,Pay q ∂μ.map (split D.spare)) =
      ∫ y,Pay (split D.spare y) ∂μ :=
    integral_map mSplit.aemeasurable hI.aestronglyMeasurable
  rw [hΓ] at hMap
  rw [hUmap,←hV]
  exact hMap.symm.le.trans hQ.2

/-- The original canonical roster and the strict chosen upper factor
pay the two score moments.  No quantitative moment premise remains.
The selected numerical packet is ready once its two qualitative ports
are proved uniformly on the actual precision window. -/
theorem canonical_bill :
    ∃ B : ℕ, ∀ (C : Data d) (depth : ℕ) (hist : ℕ→ℝ×ℝ)
      (step time : ℕ) (g₁ g₂ : ℝ), let D := canonical C depth hist step time g₁ g₂
      ∀ {t a v : ℝ} (_ht : t∈Icc (0:ℝ) (1/2))
        (_ha : 10≤a) (_hav : a≤endPoint C.L) (_hv : v∈Icc (a+2) (a+3)) (_hd : 0<d)
        (E : D.Ambient≃D.Ambient) (_he : D.Chart t E) (rv : D.Factor E v)
        (χ : ℝ→ℝ) (_hχ : Measurable χ) (_hχB : ∀ p,0≤χ p ∧ χ p≤1)
        (S : (X×D.Erased)×X→Op) (_hS : Measurable (fun q=>‖S q‖)),
        (∀ᵐ r ∂retained D E,∀ o,
          S (r,o)=physicalClockOperator ((K D rv) r) χ D.retainedMass a (a+1) v o) →
        let μ := D.fullLaw E v
        let U := D.highFaceMark t rv.fullDensity ∘ face D.spare
        let V := fun y=>‖S (split D.spare y)‖^2*‖U y‖^2
        Integrable V μ ∧
          (∫ y,V y ∂μ) ≤ ((threshold ((B:ℝ)+8) C.L v)^2+2)*(∫ y,‖U y‖^2 ∂μ) +
            8*(2:ℝ)^(-4*(C.L:ℝ)) := by
  obtain ⟨B,h4⟩ := V0808DirectCenteredUpperFourth.actual (d:=d)
  refine ⟨B,?_⟩
  intro C depth hist step time g₁ g₂ D t a v ht ha hav hv hd E he rv χ hχ hχB S hS hOp
  have hv0 : 10≤v := by linarith [hv.1]
  let : IsProbabilityMeasure D.reference := D.reference_probability
  have hξ : 0<D.ξ := (V0808DirectFourthWidth.actual_inputs C).2.1
  have hPaths : Function.Injective D.paths := paths_inj C.p (C.H-1)
  have hU := V0808MixedT4UpperL2.actual D hξ hPaths ht hv0 E he rv
  have hF := h4 C depth hist step time g₁ g₂ D.reference ht hv0 D.reduction
    (fun j=>(D.reduction_bounds j).1) (fun j=>(D.reduction_bounds j).2) E he rv
  let J := fun r : X×D.Erased=>gradient (D.heatField t r.2) r.1
  let W := centered D.spare rv.fullDensity (D.heatField t)
  have hW : ∀ q,W (reassoc D q)=D.highFaceMark t rv.fullDensity (reassoc D q)-J q.1 :=
    fun _=>rfl
  have hB : (∫ q,‖W q‖^4 ∂(D.fullLaw E v).map (face D.spare))≤(2:ℝ)^((D.C.L:ℝ)*(B:ℝ)) := by
    rw [←Nat.cast_mul,Real.rpow_natCast]
    exact hF.2.2
  exact from_selected D rv S hS J W hW hU.1 hU.2 hF.2.1 (by positivity) hB ha hav hv hd
    χ hχ hχB hOp

end
end ColdStartV13.V0808MixedT4WeightedQ
#assert_standard_axioms ColdStartV13.V0808MixedT4WeightedQ.from_selected
#assert_standard_axioms ColdStartV13.V0808MixedT4WeightedQ.canonical_bill
