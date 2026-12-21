import ColdStartV13.V0808MixedT4SignedGlobalFubini
import ColdStartV13.VisitHardAdjointCommute

/-! On the carried original row, the literal reference divergence is the
averaged coordinate adjoint. No all-position conull assertion is used:
the existing local polynomial envelope is applied at the given x. -/
namespace ColdStartV13.V0808MixedT4SignedReferenceCommute
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace Gradient Topology BigOperators
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitMatrixPositionCutoff (localDiv)
open ColdStartV13.VisitDerivativeBump (bumpLaw)
open ColdStartV13.VisitPositionClockMarker (momentumBlock momentumSlot lowerMomentum retainedBlock selectedBlock)
open ColdStartV13.VisitRectangularPositionAdjoint (sourceR)
open private starL from ColdStartV13.VisitActualGramField
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808MixedT4RawScalarTape (High lowerWindow originalHigh originalTape exact_face reassoc)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialHeldSideHaar (face face_meas)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (carrier)
open ColdStartV13.V0808MixedT4RawDeltaSquare (delta)
open ColdStartV13.V0808MixedT4RawNativeMultiplier (chosen)
open ColdStartV13.V0808MixedT4NativeQ (w retained_mass_bounds)
open ColdStartV13.V0808DirectT4ClockLowerCarrierJets (W exact_same)
open ColdStartV13.V0808MixedT4SignedNativeRows (φ row)
open ColdStartV13.V0808MixedT4SignedActualRead (tapeRead)
open ColdStartV13.V0808MixedT4SignedGlobalFubini (lowerReference)
open ColdStartV13.V0808MixedT4SignedNativeSelectedAdjoint (coordinate_div selectedRow scalar_bump)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "Op" => X→L[ℝ]X
local notation "e" => std (I:=Fin d)

/-- The exact prepared upper reference action, with the same D, t, N,
retained array, position, and spare observation as the upper payoff. -/
def upperReference (D : Inputs d) (E : D.Ambient≃D.Ambient) (t a v : ℝ)
    (ψ : ℝ→ℝ) (z : High D) : ℝ :=
  inner ℝ (delta D E t z.1) (localDiv e (gradient (D.heatField t z.1.2))
    (selectedRow D E t a v ψ z.1.2 z.2) z.1.1)

/-- Recognize the whole low reference signed term as the actual native
coordinate divergence before precision/Gaussian averaging. -/
theorem lower_coord (D : Inputs d) {E : D.Ambient≃D.Ambient} {t p : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E) {b : D.Erased}
    (hw : ContDiff ℝ 2 (w D E t b p)) (x o : X) :
    lowerReference D E t p ((x,b),o)=inner ℝ (delta D E t (x,b))
      (localDiv e (gradient (D.heatField t b))
        (sourceR (fun y=>chosen D E (y,b)) (fun y=>momentumBlock (w D E t b p) (y,o))) x) := by
  let N : X→Op := fun y=>chosen D E (y,b)
  let T : X→Op := fun y=>momentumBlock (w D E t b p) (y,o)
  have hN := (V0808DirectT4ClockRootChosen.fixed_side D ht E he b).1
  have hNT : Differentiable ℝ (sourceR N T) := by
    have hD : ContDiff ℝ 1 T := (momentumSlot (I:=Fin d)).contDiff.comp
      ((hw.fderiv_right (m:=1) (by norm_num)).comp (contDiff_id.prodMk contDiff_const))
    exact (((starL (E:=X) (F:=X)).contDiff.comp (hN.of_le (by norm_num))).clm_comp hD).differentiable_one
  unfold lowerReference φ row
  simp only [←Finset.mul_sum]
  exact coordinate_div (D.heatField t b) (sourceR N T) hNT x (delta D E t (x,b))

private theorem ball_poly (B : ℝ) (hB : 0≤B) (n : ℕ) (x y o : X)
    (hy : y ∈ Metric.ball x 1) :
    B*(1+‖(y,o)‖)^n ≤ (B*(2+‖x‖)^n)*(1+‖o‖)^n := by
  have hy₀ := Metric.mem_ball.mp hy
  rw [dist_eq_norm] at hy₀
  have hyA : ‖y‖ ≤ ‖y-x‖+‖x‖ := by simpa only [sub_add_cancel] using norm_add_le (y-x) x
  have hy₁ : ‖y‖ ≤ 1+‖x‖ := by linarith
  have hyz : ‖(y,o)‖ ≤ (1+‖x‖)+‖o‖ := by
    rw [Prod.norm_def,max_le_iff]
    exact ⟨hy₁.trans (le_add_of_nonneg_right (norm_nonneg _)),le_add_of_nonneg_left (by positivity)⟩
  have hh : 1+‖(y,o)‖ ≤ (2+‖x‖)*(1+‖o‖) := by
    nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg o),norm_nonneg o]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh n) hB
  rw [mul_pow] at h
  exact h.trans_eq (by ring)

/-- Pointwise conditional on the original retained face, commute the
exact native reference adjoint. Borel jets are taken from the retraction
only to prove measurability, and agree identically on this carrier. -/
theorem fixed_retained (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {E : D.Ambient≃D.Ambient} {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) (he : D.Chart t E)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm)
    (ψ : ℝ→ℝ) (hm : Measurable ψ) (hψ : ∀ p,0≤ψ p ∧ ψ p≤1)
    (b : D.Erased) (hb : peek D.spare ((0:X),b)=0) (x o : X) :
    (∫ q : ℝ×X,ψ q.1*lowerReference D E t q.1
        (tapeRead D q.1 v (((x,b),o),q.2)) ∂(lowerWindow a).prod (stdGaussian X))=
      upperReference D E t a v ψ ((x,b),o) := by
  let J := D.heatField t b
  let N : X→Op := fun y=>chosen D E (y,b)
  let g : ℝ→S→X := w D E t b
  let c := D.retainedMass
  let ρ := bumpLaw a ψ
  let γ := stdGaussian X
  let Δ := delta D E t (x,b)
  let A := fun q : ℝ×X=>localDiv e (gradient J)
    (sourceR N (fun y=>retainedBlock g c v o y q)) x
  have hN : Differentiable ℝ N := (V0808DirectT4ClockRootChosen.fixed_side D ht E he b).1.differentiable (by norm_num)
  obtain ⟨hc,hc'⟩ := retained_mass_bounds D
  obtain ⟨B,hB,n,hW⟩ := V0808DirectT4ClockLowerNativeGrowth.fixed_side D hξ hpaths E ht he b hb
  obtain ⟨_,_,hOne,hTwo⟩ := V0808DirectT4ClockLowerCarrierJets.actual D hξ hpaths E ht he hE hEi
  let r : ℝ×S→(ℝ×D.Erased)×S := fun z=>((z.1,b),z.2)
  have hr : Measurable r := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hD1 : Measurable (fun q : ℝ×S=>fderiv ℝ (g q.1) q.2) := by
    convert hOne.comp hr using 1
    funext q
    exact congrArg (fun w₀ : S→X=>fderiv ℝ w₀ q.2) (exact_same D E t q.1 b hb).symm
  have hD2 : Measurable (fun q : ℝ×S=>fderiv ℝ (fderiv ℝ (g q.1)) q.2) := by
    convert hTwo.comp hr using 1
    funext q
    exact congrArg (fun w₀ : S→X=>fderiv ℝ (fderiv ℝ w₀) q.2) (exact_same D E t q.1 b hb).symm
  have hG (y : X) (hy : y∈Metric.ball x 1) (p : ℝ) (_ : p∈Icc a (a+1)) (z : X) :
      ‖fderiv ℝ (g p) (y,z)‖≤(B*(2+‖x‖)^n)*(1+‖z‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (g p)) (y,z)‖≤(B*(2+‖x‖)^n)*(1+‖z‖)^n := by
    have h := ball_poly B hB n x y z hy
    exact ⟨((hW p).2 (y,z)).2.1.trans h,((hW p).2 (y,z)).2.2.trans h⟩
  have hMain := VisitHardAdjointCommute.physical_window_adjoint_eq_average J N hN g hc hc' ha hv ψ
    (fun p=>(hψ p).2) x o (fun p _=>(hW p).1) hD1 hD2
    (Metric.ball_mem_nhds _ zero_lt_one) (by positivity : 0≤B*(2+‖x‖)^n) n hG
  change Integrable A (ρ.prod γ) ∧
    localDiv e (gradient J) (sourceR N (selectedBlock g c a v ψ o)) x=∫ q,A q ∂ρ.prod γ at hMain
  have hNative (q : ℝ×X) : lowerReference D E t q.1 (tapeRead D q.1 v (((x,b),o),q.2)) =
      inner ℝ Δ (A q) := by
    change lowerReference D E t q.1 ((x,b),lowerMomentum c v q.1 o q.2)=_
    exact lower_coord D ht he (hW q.1).1 x (lowerMomentum c v q.1 o q.2)
  calc
    _ = ∫ q : ℝ×X,ψ q.1*inner ℝ Δ (A q) ∂(lowerWindow a).prod γ :=
      integral_congr_ae (ae_of_all _ fun q=>congrArg (fun y : ℝ=>ψ q.1*y) (hNative q))
    _ = ∫ q : ℝ×X,inner ℝ Δ (A q) ∂ρ.prod γ :=
      (scalar_bump a ψ hm (fun p=>(hψ p).1) (fun q=>inner ℝ Δ (A q))).symm
    _ = inner ℝ Δ (∫ q, A q ∂ρ.prod γ) := (innerSL ℝ Δ).integral_comp_comm hMain.1
    _ = _ := by rw [←hMain.2]; rfl

/-- Integrating the native reference divergence changes only the order of
its already integrable original fibres. -/
theorem integral_reference (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {E : D.Ambient≃D.Ambient} {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) (he : D.Chart t E)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm) (rv : D.Factor E v)
    (ψ : ℝ→ℝ) (hm : Measurable ψ) (hψ : ∀ p,0≤ψ p ∧ ψ p≤1)
    (hLo : ∀ᵐ p ∂lowerWindow a,Integrable (lowerReference D E t p)
      ((D.fullLaw E p).map (split D.spare)))
    (hRaw : Integrable (V0808MixedT4SignedGlobalFubini.referenceTape D E t v ψ) (originalTape D a rv)) :
    (∫ p,ψ p*(∫ z,lowerReference D E t p z ∂(D.fullLaw E p).map (split D.spare)) ∂lowerWindow a)=
      ∫ z : High D,upperReference D E t a v ψ z ∂originalHigh D rv := by
  rw [V0808MixedT4SignedGlobalFubini.reference_fubini D hξ hpaths ht ha hv he hE hEi rv ψ hLo hRaw]
  let μ := D.fullLaw E v
  let r : High D→D.Erased := fun z=>z.1.2
  have hr : Measurable r := measurable_fst.snd
  have hSplit : μ.map (split D.spare)=originalHigh D rv := rv.fullSplit
  have hZ : (originalHigh D rv).map r=μ.map (fun y=>(face D.spare y).1) := by
    rw [←hSplit,Measure.map_map hr (V0808MixedT4RawScalarTape.split_meas D)]
    apply congrArg (fun h : D.Ambient→D.Erased=>μ.map h)
    funext y
    change (reassoc D (split D.spare y)).1=(face D.spare y).1
    exact congrArg Prod.fst (congrFun (exact_face D) y).symm
  have hFace : ∀ᵐ b ∂(originalHigh D rv).map r,peek D.spare ((0:X),b)=0 := by
    rw [hZ]
    exact carrier D.spare μ
  have hCarrier : ∀ᵐ z ∂originalHigh D rv,peek D.spare ((0:X),z.1.2)=0 :=
    ae_of_ae_map hr.aemeasurable hFace
  apply integral_congr_ae
  filter_upwards [hCarrier] with z hz
  exact fixed_retained D hξ hpaths ht ha hv he hE hEi ψ hm hψ z.1.2 hz z.1.1 z.2

end
end ColdStartV13.V0808MixedT4SignedReferenceCommute
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedReferenceCommute.lower_coord
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedReferenceCommute.fixed_retained

#assert_standard_axioms ColdStartV13.V0808MixedT4SignedReferenceCommute.integral_reference
