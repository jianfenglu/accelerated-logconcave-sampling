import ColdStartV13.V0808MixedT4SignedNativeIPP
import ColdStartV13.V0808MixedT4FixedNativeCE
import ColdStartV13.V0808MixedT4RawRetainedDelta
import ColdStartV13.V0808MixedT4RawNativeMultiplier

/-! Bind actual retained N and Delta, not independent test functions,
to the coordinate integration by parts. This is the local lower identity;
the reference coordinate is then transported by the separate native OU
average. -/
namespace ColdStartV13.V0808MixedT4SignedNativeRows
open Set Filter Finset MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped MeasureTheory RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitActualMatrixAdjoint (std std_eq)
open ColdStartV13.GaussianSobolev (basisDir partialD)
open ColdStartV13.WeightedRowBochner (adjoint)
open ColdStartV13.VisitPositionClockMarker (momentumBlock)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808MixedHeldNormalizedSideLaw (sideLaw)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized)
open ColdStartV13.V0808MixedT4RawDeltaSquare (delta)
open ColdStartV13.V0808MixedT4RawRetainedDelta (coeff)
open ColdStartV13.V0808MixedT4RawNativeMultiplier (chosen)
open ColdStartV13.V0808MixedT4NativeQ (w f)
open ColdStartV13.V0808MixedT4FixedNativeCE (lowerPayoff)
open ColdStartV13.V0808MixedT4FixedNativeLaws (facePerm)
open ColdStartV13.V0808MixedT4SignedNativeIPP (dir actual_coordinate)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "Op" => X→L[ℝ]X
local notation "e" => std (I:=Fin d)

def row (D : Inputs d) (E : D.Ambient≃D.Ambient) (t p : ℝ)
    (a : D.Erased) (i j : Fin d) (z : S) : ℝ :=
  inner ℝ (e j) ((chosen D E (z.1,a)).adjoint (momentumBlock (w D E t a p) z (e i)))

def φ (D : Inputs d) (E : D.Ambient≃D.Ambient) (t : ℝ)
    (a : D.Erased) (j : Fin d) (z : S) : ℝ :=
  inner ℝ (e j) (delta D E t (z.1,a))

theorem score_rows (N Q : Op) (F u : X) :
    (∑ j : Fin d,∑ i : Fin d,inner ℝ (e j) F*
      (inner ℝ u (e i)*inner ℝ (e j) (N.adjoint (Q (e i)))))=
        inner ℝ (N F) (Q u) := by
  have hi (j : Fin d) :
      (∑ i : Fin d,inner ℝ u (e i)*inner ℝ (e j) (N.adjoint (Q (e i))))=
        inner ℝ (e j) (N.adjoint (Q u)) := by
    let L := (innerSL ℝ (e j)).comp (N.adjoint.comp Q)
    have hu := congrArg L ((std (I:=Fin d)).sum_repr' u)
    rw [map_sum] at hu
    simp only [map_smul,smul_eq_mul] at hu
    change (∑ i,inner ℝ (e i) u*inner ℝ (e j) (N.adjoint (Q (e i))))=_ at hu
    calc
      _ = ∑ i : Fin d,inner ℝ (e i) u*inner ℝ (e j) (N.adjoint (Q (e i))) := by
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun c : ℝ=>c*inner ℝ (e j) (N.adjoint (Q (e i))))
          (real_inner_comm _ _)
      _ = _ := hu
  calc
    _ = ∑ j : Fin d,inner ℝ (e j) F*inner ℝ (e j) (N.adjoint (Q u)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [←Finset.mul_sum,hi]
    _ = ∑ j : Fin d,inner ℝ F (e j)*inner ℝ (e j) (N.adjoint (Q u)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun c : ℝ=>c*inner ℝ (e j) (N.adjoint (Q u)))
        (real_inner_comm _ _)
    _ = inner ℝ F (N.adjoint (Q u)) :=
      (std (I:=Fin d)).sum_inner_mul_inner F (N.adjoint (Q u))
    _ = _ := ContinuousLinearMap.adjoint_inner_right N F (Q u)

/-- Exact coordinate sum of the score correction already paid by the
native signed CE. The direction is the original lower positional score. -/
theorem score_match (D : Inputs d) {E : D.Ambient≃D.Ambient} {t p : ℝ}
    (rp : D.Factor E p) (hf : rp.fullDensity=f D E p)
    (a : D.Erased) (z : S) :
    (∑ j : Fin d,∑ i : Fin d,φ D E t a j z *
      (inner ℝ (D.highFaceMark t rp.fullDensity (a,z)) (basisDir i)*row D E t p a i j z))=
      lowerPayoff D E t p (coeff D E t (chosen D E)) ((z.1,a),z.2) := by
  simp only [φ,row,←std_eq]
  rw [score_rows]
  change inner ℝ (chosen D E (z.1,a) (delta D E t (z.1,a)))
    (momentumBlock (w D E t a p) z (D.highFaceMark t rp.fullDensity (a,z)))=_
  exact congrArg (fun g : D.Ambient→ℝ=>
    inner ℝ (chosen D E (z.1,a) (delta D E t (z.1,a)))
      (momentumBlock (w D E t a p) z (D.highFaceMark t g (a,z)))) hf

theorem local_ipp (D : Inputs d) {E : D.Ambient≃D.Ambient} {t p : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (rp : D.Factor E p) (hf : rp.fullDensity=f D E p)
    (a : D.Erased) :
    let P := normalized D.spare rp.fullDensity a
    let J := D.heatField t a
    let μ := sideLaw D.spare rp.fullDensity a
    (∀ j,Differentiable ℝ (φ D E t a j)) →
    (∀ i j,Differentiable ℝ (row D E t p a i j)) →
    (∀ i j,Integrable (fun z=>fderiv ℝ (Real.log ∘ P) z (dir i)*
      (φ D E t a j z*row D E t p a i j z)) μ) →
    (∀ i j,Integrable (fun z=>φ D E t a j z*row D E t p a i j z) μ) →
    (∀ i j,Integrable (fun z=>fderiv ℝ (φ D E t a j) z (dir i)*row D E t p a i j z) μ) →
    (∀ i j,Integrable (fun z=>φ D E t a j z*fderiv ℝ (row D E t p a i j) z (dir i)) μ) →
    (∀ i j,Integrable (fun z=>φ D E t a j z*
      (inner ℝ (D.highFaceMark t rp.fullDensity (a,z)) (basisDir i)*row D E t p a i j z)) μ) →
    (∫ z,∑ j : Fin d,∑ i : Fin d,fderiv ℝ (φ D E t a j) z (dir i)*row D E t p a i j z ∂μ)=
      (∫ z,∑ j : Fin d,∑ i : Fin d,φ D E t a j z*
        adjoint J i (fun y=>row D E t p a i j (y,z.2)) z.1 ∂μ) -
      ∫ z,lowerPayoff D E t p (coeff D E t (chosen D E)) ((z.1,a),z.2) ∂μ := by
  intro P J μ hφ hR hP hφR hDφ hDR hU
  let B := fun i j (z : S)=>fderiv ℝ (φ D E t a j) z (dir i)*row D E t p a i j z
  let V := fun i j (z : S)=>φ D E t a j z*
    adjoint J i (fun y=>row D E t p a i j (y,z.2)) z.1
  let U := fun i j (z : S)=>φ D E t a j z*
    (inner ℝ (D.highFaceMark t rp.fullDensity (a,z)) (basisDir i)*row D E t p a i j z)
  have hDiff i j : Integrable (fun z=>V i j z-U i j z) μ := by
    have hD : Integrable (fun z=>-(fderiv ℝ (Real.log ∘ P) z (dir i)*
        (φ D E t a j z*row D E t p a i j z))-φ D E t a j z*
          fderiv ℝ (row D E t p a i j) z (dir i)) μ :=
      (hP i j).neg.sub (hDR i j)
    refine hD.congr (ae_of_all _ fun z=>?_ )
    have he := V0808MixedT4SignedNativeIPP.native_score_coord D ht rp a i z
    change fderiv ℝ (Real.log ∘ P) z (dir i)=
      inner ℝ (D.highFaceMark t rp.fullDensity (a,z)) (basisDir i)-
        ColdStartV13.GaussianSobolev.partialD i J z.1 at he
    change -(fderiv ℝ (Real.log ∘ P) z (dir i)*
      (φ D E t a j z*row D E t p a i j z))-φ D E t a j z*
        fderiv ℝ (row D E t p a i j) z (dir i)=V i j z-U i j z
    rw [he,V0808MixedT4SignedNativeIPP.slice_fderiv (row D E t p a i j) (hR i j) z i]
    unfold V U WeightedRowBochner.adjoint
    ring
  have hV i j : Integrable (V i j) μ := by
    refine ((hDiff i j).add (hU i j)).congr (ae_of_all _ fun z=>?_ )
    change (V i j z-U i j z)+U i j z=V i j z
    ring
  have hEach i j : (∫ z,B i j z ∂μ)=(∫ z,V i j z ∂μ)-(∫ z,U i j z ∂μ) := by
    have h := actual_coordinate D ht rp a i (φ D E t a j) (row D E t p a i j)
      (hφ j) (hR i j) (hP i j) (hφR i j) (hDφ i j) (hDR i j)
    calc
      _ = ∫ z,V i j z-U i j z ∂μ := by
        simpa only [B,V,U,mul_sub] using h
      _ = _ := integral_sub (hV i j) (hU i j)
  have hsum (F : Fin d→Fin d→S→ℝ) (hF : ∀ i j,Integrable (F i j) μ) :
      (∫ z,∑ j : Fin d,∑ i : Fin d,F i j z ∂μ)=
        ∑ j : Fin d,∑ i : Fin d,∫ z,F i j z ∂μ := by
    rw [integral_finsetSum _ (fun j _=>integrable_finsetSum _ fun i _=>hF i j)]
    apply Finset.sum_congr rfl
    exact fun j _=>integral_finsetSum _ (fun i _=>hF i j)
  have hNative :
      (∫ z,lowerPayoff D E t p (coeff D E t (chosen D E)) ((z.1,a),z.2) ∂μ)=
        ∫ z,∑ j : Fin d,∑ i : Fin d,U i j z ∂μ :=
    integral_congr_ae (ae_of_all _ fun z=>(score_match D rp hf a z).symm)
  change (∫ z,∑ j : Fin d,∑ i : Fin d,B i j z ∂μ)=
    (∫ z,∑ j : Fin d,∑ i : Fin d,V i j z ∂μ) -
      ∫ z,lowerPayoff D E t p (coeff D E t (chosen D E)) ((z.1,a),z.2) ∂μ
  rw [hNative,hsum B hDφ,hsum V hV,hsum U hU]
  simp only [hEach,Finset.sum_sub_distrib]

end
end ColdStartV13.V0808MixedT4SignedNativeRows
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedNativeRows.score_match
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedNativeRows.local_ipp
