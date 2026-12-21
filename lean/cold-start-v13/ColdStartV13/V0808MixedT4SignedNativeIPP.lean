import ColdStartV13.VisitNativeDensityIBP
import ColdStartV13.WeightedRowBochner
import ColdStartV13.V0808InitialHeldScheduledCETape

/-! Coordinate integration by parts against the literal normalized lower
face density. The reference drift and relative score have separate signs. -/
namespace ColdStartV13.V0808MixedT4SignedNativeIPP
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped MeasureTheory RealInnerProductSpace Gradient
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.GaussianSobolev (basisDir partialD)
open ColdStartV13.WeightedRowBochner (adjoint)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized)
open ColdStartV13.V0808MixedHeldNormalizedSideLaw (sideLaw)
open ColdStartV13.V0808MixedHeldNormalizedPositionRead (normalized_smooth)
open ColdStartV13.V0808MixedHeldNormalizedPosteriorScore (U)
open ColdStartV13.V0808MixedHeldOriginalCondExp (heatRef_smooth)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X

def dir (i : Fin d) : S := (basisDir i,0)

theorem slice_fderiv (f : S→ℝ) (hf : Differentiable ℝ f)
    (q : S) (i : Fin d) :
    fderiv ℝ f q (dir i)=partialD i (fun x=>f (x,q.2)) q.1 := by
  let j : X→S := fun x=>(x,q.2)
  let J : X→L[ℝ]S := (ContinuousLinearMap.id ℝ X).prod (0 : X→L[ℝ]X)
  have hj : HasFDerivAt j J q.1 :=
    (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
  have hD : HasFDerivAt (f ∘ j) ((fderiv ℝ f q).comp J) q.1 :=
    (hf q).hasFDerivAt.comp q.1 hj
  change _=fderiv ℝ (f ∘ j) q.1 (basisDir i)
  exact (congrArg (fun L : X→L[ℝ]ℝ=>L (basisDir i)) hD.fderiv).symm

theorem native_score_coord (D : Inputs d) {E : D.Ambient≃D.Ambient} {p t : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (rp : D.Factor E p) (a : D.Erased) (i : Fin d)
    (q : S) :
    let P := normalized D.spare rp.fullDensity a
    let J := D.heatField t a
    fderiv ℝ (Real.log ∘ P) q (dir i)=
      inner ℝ (D.highFaceMark t rp.fullDensity (a,q)) (basisDir i)-partialD i J q.1 := by
  intro P J
  let : IsProbabilityMeasure D.reference := D.reference_probability
  have hErr : 0<1-t^2 := by
    nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hJ : ContDiff ℝ 1 J := heatRef_smooth D.reference hErr t D.rootMap a
  have hP : ContDiff ℝ 1 P := normalized_smooth D.spare rp.fullDensity
    (rp.fullSmooth.of_le (by norm_num)) a
  have hPos (z : S) : 0<P z := div_pos (rp.fullPos _) (rp.sideMassPos a)
  have hLog : Differentiable ℝ (Real.log ∘ P) := fun z=>
    (hP.differentiable_one z).log (hPos z).ne'
  let g : X→ℝ := fun x=>Real.log (P (x,q.2))
  have hg : Differentiable ℝ g := hLog.comp
    (differentiable_id.prodMk (differentiable_const q.2))
  have hAdd := ((hg q.1).hasFDerivAt.add (hJ.differentiable_one q.1).hasFDerivAt).fderiv
  have hSlice := slice_fderiv (Real.log ∘ P) hLog q i
  change fderiv ℝ (Real.log ∘ P) q (dir i)=
    inner ℝ (gradient (fun x=>g x+J x) q.1) (basisDir i)-fderiv ℝ J q.1 (basisDir i)
  rw [inner_gradient_left]
  change _=fderiv ℝ (g+J) q.1 (basisDir i)-_
  have hAt : fderiv ℝ g q.1 (basisDir i)=fderiv ℝ (Real.log ∘ P) q (dir i) :=
    hSlice.symm
  rw [hAdd,add_apply,hAt]
  ring

/-- This is the actual lower scalar IPP, on the native normalized side
law and held spare. The four L¹ hypotheses are qualitative raw
products to be discharged by the native polynomial envelopes, not
a supplied payoff equality or signed estimate. -/
theorem actual_coordinate (D : Inputs d) {E : D.Ambient≃D.Ambient} {p t : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (rp : D.Factor E p) (a : D.Erased) (i : Fin d)
    (φ R : S→ℝ) (hφ : Differentiable ℝ φ) (hR : Differentiable ℝ R) :
    let P := normalized D.spare rp.fullDensity a
    let J := D.heatField t a
    let μ := sideLaw D.spare rp.fullDensity a
    Integrable (fun z=>fderiv ℝ (Real.log ∘ P) z (dir i)*(φ z*R z)) μ →
    Integrable (fun z=>φ z*R z) μ →
    Integrable (fun z=>fderiv ℝ φ z (dir i)*R z) μ →
    Integrable (fun z=>φ z*fderiv ℝ R z (dir i)) μ →
    (∫ z,fderiv ℝ φ z (dir i)*R z ∂μ)=
      ∫ z,φ z*(adjoint J i (fun x=>R (x,z.2)) z.1 -
        inner ℝ (D.highFaceMark t rp.fullDensity (a,z)) (basisDir i)*R z) ∂μ := by
  intro P J μ hS hPR hDφ hDR
  let m : Measure S := (volume : Measure X).prod (volume : Measure X)
  let : m.IsAddHaarMeasure := by unfold m; infer_instance
  have hP : Differentiable ℝ P := (normalized_smooth D.spare rp.fullDensity
    (rp.fullSmooth.of_le (by norm_num)) a).differentiable_one
  have hPos (z : S) : 0<P z := div_pos (rp.fullPos _) (rp.sideMassPos a)
  have hh := VisitNativeDensityIBP.density_coordinate_ibp m P φ R (dir i)
    hPos hP hφ hR hS hPR hDφ hDR
  calc
    _ = ∫ z,φ z*(-fderiv ℝ (Real.log ∘ P) z (dir i)*R z -
        fderiv ℝ R z (dir i)) ∂μ := hh.symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun z=>by
        have he : fderiv ℝ (Real.log ∘ P) z (dir i)=
          inner ℝ (D.highFaceMark t rp.fullDensity (a,z)) (basisDir i)-partialD i J z.1 :=
            native_score_coord D ht rp a i z
        change φ z*(-fderiv ℝ (Real.log ∘ P) z (dir i)*R z-fderiv ℝ R z (dir i))=
          φ z*((partialD i J z.1*R z-partialD i (fun x=>R (x,z.2)) z.1)-
            inner ℝ (D.highFaceMark t rp.fullDensity (a,z)) (basisDir i)*R z)
        rw [he,slice_fderiv R hR z i]
        ring

end
end ColdStartV13.V0808MixedT4SignedNativeIPP
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedNativeIPP.native_score_coord
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedNativeIPP.actual_coordinate
