import ColdStartV13.V0808MixedT4SignedNativeRows
import ColdStartV13.V0808MixedT4SignedSideMoment
import ColdStartV13.V0808MixedT4SignedDeltaJet
import ColdStartV13.V0808DirectT4ClockRootChosen
import ColdStartV13.V0808DirectT4ClockUpperRelative
import ColdStartV13.VisitHardPolynomialInputs

/-! The actual lower side has the precise first jets for the signed
integration by parts. All products are on the original normalized side
law, with the original padded multiplier and physical fitted residual. -/
namespace ColdStartV13.V0808MixedT4SignedLocalIntegrable
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped MeasureTheory RealInnerProductSpace Gradient
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.GaussianSobolev (basisDir partialD)
open ColdStartV13.WeightedRowBochner (adjoint)
open ColdStartV13.VisitPositionClockMarker (momentumBlock momentumSlot)
open ColdStartV13.VisitHardPolynomialInputs
  (Poly C1Poly poly_linear poly_bilinear poly_fst c1poly_linear c1poly_fst c1poly_bilinear)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808MixedHeldNormalizedSideLaw (sideLaw)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized)
open ColdStartV13.V0808MixedHeldNormalizedPosteriorScore (U)
open ColdStartV13.V0808MixedT4PhysicalLower (loLog)
open ColdStartV13.V0808MixedT4RawRetainedDelta (coeff)
open ColdStartV13.V0808MixedT4RawNativeMultiplier (chosen)
open ColdStartV13.V0808MixedT4NativeQ (w f)
open ColdStartV13.V0808MixedT4FixedNativeCE (lowerPayoff)
open ColdStartV13.V0808MixedT4SignedNativeIPP (dir slice_fderiv native_score_coord)
open ColdStartV13.V0808MixedT4SignedNativeRows (φ row local_ipp)
open private starL from ColdStartV13.VisitActualGramField
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "Op" => X→L[ℝ]X
local notation "e" => std (I:=Fin d)

private theorem order_zero {A B : Type*} [Norm A] [Norm B] {f : A→B} {K : ℝ}
    (hK : 0≤K) (h : ∀ z,‖f z‖≤K) : Poly f :=
  ⟨K,hK,0,fun z=>by simpa only [pow_zero,mul_one] using h z⟩

private theorem order_one {A B : Type*} [Norm A] [Norm B] {f : A→B} {K : ℝ}
    (hK : 0≤K) (h : ∀ z,‖f z‖≤K*(1+‖z‖)) : Poly f :=
  ⟨K,hK,1,fun z=>by simpa only [pow_one] using h z⟩

private theorem mul_poly {g h : S→ℝ} (hg : Poly g) (hh : Poly h) :
    Poly (fun z=>g z*h z) := poly_bilinear (ContinuousLinearMap.mul ℝ ℝ) hg hh

private theorem neg_poly {g : S→ℝ} (hg : Poly g) : Poly (fun z=>-g z) := by
  obtain ⟨C,hC,n,h⟩ := hg
  exact ⟨C,hC,n,fun z=>by simpa only [norm_neg] using h z⟩

/-- The scalar finite-basis rows of the original Δ and NᵀDₒw have both
first polynomial jets. The coefficient bounding these jets is qualitative. -/
theorem raw_rows (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {E : D.Ambient≃D.Ambient} {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E)
    (a : D.Erased) (ha : peek D.spare ((0:X),a)=0) :
    (∀ j,C1Poly (φ D E t a j)) ∧ (∀ p i j,C1Poly (row D E t p a i j)) := by
  obtain ⟨hΔ,K,hK,hΔK⟩ := V0808MixedT4SignedDeltaJet.actual D ht E he a ha
  have hΔ' : C1Poly (V0808MixedT4SignedDeltaJet.along D E t a) :=
    ⟨hΔ,order_one hK (fun z=>(hΔK z).1),order_zero hK (fun z=>(hΔK z).2)⟩
  obtain ⟨hN,A,hA,hND⟩ := V0808DirectT4ClockRootChosen.fixed_side D ht E he a
  have hNC := (V0808MixedT4RawNativeMultiplier.native_contract D ht E he).2
  have hN' : C1Poly (fun x : X=>chosen D E (x,a)) :=
    ⟨hN.of_le (by norm_num),order_zero zero_le_one (fun x=>hNC (x,a)),order_zero hA hND⟩
  obtain ⟨B,hB,n,hW⟩ := V0808DirectT4ClockLowerNativeGrowth.fixed_side D hξ hpaths E ht he a ha
  refine ⟨fun j=>c1poly_linear (innerSL ℝ (e j)) hΔ',?_⟩
  intro p i j
  obtain ⟨hC,hG⟩ := hW p
  have hQ : C1Poly (momentumBlock (w D E t a p)) :=
    c1poly_linear (momentumSlot (I:=Fin d))
      ⟨hC.fderiv_right (m:=1) (by norm_num),⟨B,hB,n,fun z=>(hG z).2.1⟩,
        ⟨B,hB,n,fun z=>(hG z).2.2⟩⟩
  have hR : C1Poly (fun z : S=>(chosen D E (z.1,a)).adjoint.comp (momentumBlock (w D E t a p) z)) :=
    c1poly_bilinear (compL ℝ X X X)
      (c1poly_linear (starL : Op→L[ℝ]Op) (c1poly_fst hN')) hQ
  exact c1poly_linear ((innerSL ℝ (e j)).comp (ContinuousLinearMap.apply ℝ X (e i))) hR

/-- The position coordinate of the relative log is the literal lower
face mark on its normalized law, not a replacement score. -/
theorem face_coordinate (D : Inputs d) {E : D.Ambient≃D.Ambient} {t p : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (rp : D.Factor E p) (b : D.Erased) (i : Fin d) (z : S) :
    inner ℝ (D.highFaceMark t rp.fullDensity (b,z)) (basisDir i) =
      fderiv ℝ (loLog D t rp.fullDensity b) z (dir i) := by
  have hSlice := slice_fderiv (loLog D t rp.fullDensity b)
    ((V0808MixedT4PhysicalLower.log_smooth D ht rp b).differentiable (by norm_num)) z i
  rw [hSlice]
  change inner ℝ (gradient (fun x=>Real.log (normalized D.spare rp.fullDensity b (x,z.2))+
    D.heatField t b x) z.1) (basisDir i)=_
  rw [inner_gradient_left]
  change _=fderiv ℝ (fun x=>Real.log (normalized D.spare rp.fullDensity b (x,z.2))+
    D.heatField t b x-Real.log (VisitComplementDensity.stdDensity z.2)) z.1 (basisDir i)
  rw [fderiv_sub_const]

/-- Five independent raw moments required by `local_ipp`; these are
proved with actual Gaussian tails, including the lower relative correction
and the native reference drift separately. -/
theorem on_side (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {E : D.Ambient≃D.Ambient} {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E)
    (hp : 10≤p) (rp : D.Factor E p) (hf : rp.fullDensity=f D E p)
    (a : D.Erased) (ha : peek D.spare ((0:X),a)=0) :
    let μ := sideLaw D.spare rp.fullDensity a
    (∫ z,∑ j : Fin d,∑ i : Fin d,fderiv ℝ (φ D E t a j) z (dir i)*row D E t p a i j z ∂μ)=
      (∫ z,∑ j : Fin d,∑ i : Fin d,φ D E t a j z*
        adjoint (D.heatField t a) i (fun y=>row D E t p a i j (y,z.2)) z.1 ∂μ) -
      ∫ z,lowerPayoff D E t p (coeff D E t (chosen D E)) ((z.1,a),z.2) ∂μ := by
  intro μ
  obtain ⟨hφ,hR⟩ := raw_rows D hξ hpaths ht he a ha
  have hμ := V0808MixedT4SignedSideMoment.side_moment D rp a ha
  obtain ⟨hJ,_,H,hH,hJG⟩ := V0808DirectT4ClockHeatReference.fixed_side D ht a
  obtain ⟨K,hK,hLog⟩ := V0808DirectT4ClockUpperRelative.fixed_side D hξ hpaths ht hp E he rp a
    (hJ.differentiable (by norm_num)) hH (fun x=>(hJG x).1)
  let P := normalized D.spare rp.fullDensity a
  let F := loLog D t rp.fullDensity a
  let J := D.heatField t a
  let U₀ := fun (i : Fin d) (z : S)=>inner ℝ (D.highFaceMark t rp.fullDensity (a,z)) (basisDir i)
  let U₁ := fun (i : Fin d) (z : S)=>partialD i J z.1
  let L₀ := fun (i : Fin d) (z : S)=>fderiv ℝ (Real.log ∘ P) z (dir i)
  let q := fun (i : Fin d) (g : S→ℝ) (z : S)=>fderiv ℝ g z (dir i)
  have hF : ContDiff ℝ 2 F := V0808MixedT4PhysicalLower.log_smooth D ht rp a
  have hFC : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  have hJetC (i : Fin d) (g : S→ℝ) (hg : ContDiff ℝ 1 g) : Continuous (q i g) :=
    (ContinuousLinearMap.apply ℝ ℝ (dir i)).continuous.comp (hg.continuous_fderiv one_ne_zero)
  have hJetP (i : Fin d) (g : S→ℝ) (hg : C1Poly g) : Poly (q i g) :=
    poly_linear (ContinuousLinearMap.apply ℝ ℝ (dir i)) hg.2.2
  have hU₀ (i : Fin d) : U₀ i=q i F := funext (face_coordinate D ht rp a i)
  have hU₀C (i : Fin d) : Continuous (U₀ i) := by
    rw [hU₀]; exact (ContinuousLinearMap.apply ℝ ℝ (dir i)).continuous.comp hFC
  have hU₀P (i : Fin d) : Poly (U₀ i) := by
    rw [hU₀]; exact poly_linear (ContinuousLinearMap.apply ℝ ℝ (dir i)) (order_one hK hLog)
  have hU₁C (i : Fin d) : Continuous (U₁ i) :=
    (ContinuousLinearMap.apply ℝ ℝ (basisDir i)).continuous.comp
      ((hJ.continuous_fderiv (by norm_num)).comp continuous_fst)
  have hU₁P (i : Fin d) : Poly (U₁ i) :=
    poly_linear (ContinuousLinearMap.apply ℝ ℝ (basisDir i))
      (poly_fst (order_one hH (fun x=>(hJG x).1)))
  have hLogEq (i : Fin d) : L₀ i=fun z=>U₀ i z-U₁ i z :=
    funext (native_score_coord D ht rp a i)
  have hL₀C (i : Fin d) : Continuous (L₀ i) := by rw [hLogEq]; exact (hU₀C i).sub (hU₁C i)
  have hL₀P (i : Fin d) : Poly (L₀ i) := by
    rw [hLogEq]
    simpa only [sub_eq_add_neg] using VisitHardPolynomialInputs.poly_add (hU₀P i) (neg_poly (hU₁P i))
  have paid (g : S→ℝ) (hg : Continuous g) (hp : Poly g) : Integrable g μ :=
    V0808MixedT4SignedSideMoment.poly_integrable μ hμ g hg.stronglyMeasurable.aestronglyMeasurable hp
  refine local_ipp D ht rp hf a (fun j=>(hφ j).1.differentiable_one)
    (fun i j=>(hR p i j).1.differentiable_one) ?_ ?_ ?_ ?_ ?_
  · intro i j
    exact paid _ ((hL₀C i).mul ((hφ j).1.continuous.mul (hR p i j).1.continuous))
      (mul_poly (hL₀P i) (mul_poly (hφ j).2.1 (hR p i j).2.1))
  · intro i j
    exact paid _ ((hφ j).1.continuous.mul (hR p i j).1.continuous)
      (mul_poly (hφ j).2.1 (hR p i j).2.1)
  · intro i j
    exact paid _ ((hJetC i _ (hφ j).1).mul (hR p i j).1.continuous)
      (mul_poly (hJetP i _ (hφ j)) (hR p i j).2.1)
  · intro i j
    exact paid _ ((hφ j).1.continuous.mul (hJetC i _ (hR p i j).1))
      (mul_poly (hφ j).2.1 (hJetP i _ (hR p i j)))
  · intro i j
    exact paid _ ((hφ j).1.continuous.mul ((hU₀C i).mul (hR p i j).1.continuous))
      (mul_poly (hφ j).2.1 (mul_poly (hU₀P i) (hR p i j).2.1))

end
end ColdStartV13.V0808MixedT4SignedLocalIntegrable
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedLocalIntegrable.raw_rows
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedLocalIntegrable.face_coordinate
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedLocalIntegrable.on_side
