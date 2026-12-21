import ColdStartV13.V0808TimeMixedTraceCore
import ColdStartV13.V0808TimeMixedNativeColumn
import ColdStartV13.V0808MixedT4SignedGlobalFubini
import ColdStartV13.V0808MixedT4SignedDeltaJet
import ColdStartV13.VisitHeatJointLogTransport

/-! Identify the two post-adjoint mixed terms with the exact signed tape
payoff, before changing variables or taking any averages. -/
namespace ColdStartV13.V0808TimeMixedNativeTrace
open Set MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap Finset
open scoped Gradient RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeTraceRead (atom peek peek_atom)
open ColdStartV13.VisitActualMatrixAdjoint (std std_eq)
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitInitialPureCancellation (I)
open ColdStartV13.VisitJointPairAdjoint (bil)
open ColdStartV13.VisitSparePrecisionSpeed (spareVariance)
open ColdStartV13.VisitLiteralTimeVelocity (fitted)
open ColdStartV13.FisherHeatPointwise (logDensity logDensity_contDiff)
open ColdStartV13.VisitTranslatedReferenceHessian (center)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialHeldSideHaar (face restore literal_face leftInv rootLift)
open ColdStartV13.V0808MixedT4RawDeltaSquare (delta)
open ColdStartV13.V0808MixedT4RawRetainedDelta (spare_invariant delta_literal)
open ColdStartV13.V0808MixedT4RawNativeMultiplier (injectRoot chosen)
open ColdStartV13.V0808MixedT4SignedNativeRows (φ row)
open ColdStartV13.V0808MixedT4SignedGlobalFubini (lowerDerivative)
open ColdStartV13.V0808MixedT4NativeQ (w)
open ColdStartV13.VisitPositionClockMarker (momentumBlock)
open ColdStartV13.V0808DirectT4ClockHighSpare (field)
open ColdStartV13.V0808DirectT4OuterFaceRead (radius)
open ColdStartV13.V0808TimeMixedNativeColumn (L)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "Op" => X→L[ℝ]X
local notation "e" => std (I:=Fin d)

private theorem delta_diff (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : D.Ambient≃D.Ambient) (hEi : ContDiff ℝ 3 E.symm) :
    Differentiable ℝ (delta D E t) := by
  let R := D.rootMap
  let P : D.Ambient→L[ℝ]S := (fst ℝ X D.Erased).prod (R.adjoint.comp (snd ℝ X D.Erased))
  let T := center (t • R.adjoint)
  let J : S→X := fun z=>fitted D.C.frame D.C.p1 t z.1 z.2
  let G := logDensity D.reference (1-t^2)
  let : IsProbabilityMeasure D.reference := D.reference_probability
  have hρ : 0<1-t^2 := by nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hf : delta D E t=(fun y=> -(J (P (E.symm y)))-gradient G (T y)) := by
    funext y
    exact delta_literal D ht E y
  rw [hf]
  exact (((V0808MixedT4SignedDeltaJet.fitted_C1 D t).differentiable_one.comp
    (P.differentiable.comp (hEi.differentiable (by norm_num)))).neg).sub
    ((VisitHeatJointLogTransport.grad_diff (logDensity_contDiff D.reference hρ 2)).comp T.differentiable)

private theorem face_translate (D : Inputs d) (y : D.Ambient) (u : X) :
    face D.spare (y+atom D.spare u)=
      ((face D.spare y).1,((face D.spare y).2.1,(face D.spare y).2.2+u)) := by
  let j := D.spare
  let R := rootLift (d:=d) j
  have hR : ColdStartV13.ComparisonPhysicalDraws.readBlock j (atom j u).2=u := by
    change peek j (atom j u)=u
    rw [peek_atom,ite_eq_left rfl]
  rw [literal_face,literal_face]
  change (y.2+R u-R (ColdStartV13.ComparisonPhysicalDraws.readBlock j (y.2+(atom j u).2)),
      (y.1+0,ColdStartV13.ComparisonPhysicalDraws.readBlock j (y.2+(atom j u).2)))=_
  rw [map_add,hR,map_add,add_zero]
  have hh : y.2+R u-(R (ColdStartV13.ComparisonPhysicalDraws.readBlock j y.2)+R u)
      = y.2-R (ColdStartV13.ComparisonPhysicalDraws.readBlock j y.2) := by abel
  rw [hh]

private theorem block_read (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    (E : D.Ambient≃D.Ambient) {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm) (hZ : Differentiable ℝ (field D E t p)) (y : D.Ambient) (v : X) :
    let a := face D.spare y
    fderiv ℝ (field D E t p) y (atom D.spare v)=momentumBlock (w D E t a.1 p) a.2 v := by
  intro a
  let T : X→L[ℝ]S := inr ℝ X X
  let Z := field D E t p
  let F := w D E t a.1 p
  have hEq : (fun u : X=>Z (y+atom D.spare u))=(fun u=>F (a.2+T u)) := by
    funext u
    unfold Z field
    rw [face_translate]
    change F (a.2.1,a.2.2+u)=F (a.2.1+0,a.2.2+u)
    rw [add_zero]
  have hT : HasFDerivAt (fun u : X=>a.2+T u) T 0 := T.hasFDerivAt.const_add a.2
  have hS : HasFDerivAt (fun u : X=>y+atom D.spare u) (atom D.spare) 0 :=
    (atom D.spare).hasFDerivAt.const_add y
  have hA := ((hZ (y+atom D.spare 0)).hasFDerivAt.comp 0 hS).fderiv
  have hLog := V0808DirectT4ClockLowerNativeBorel.log_C2 D hξ hpaths E ht he hE hEi (p,a.1)
  have hF : DifferentiableAt ℝ F (a.2+T 0) :=
    (VisitPositionMixedScore.momScore_smooth _ hLog).differentiable_one _
  have hB := (hF.hasFDerivAt.comp (f:=fun u : X=>a.2+T u) 0 hT).fderiv
  change fderiv ℝ (fun u : X=>Z (y+atom D.spare u)) 0 = _ at hA
  change fderiv ℝ (fun u : X=>F (a.2+T u)) 0 = _ at hB
  rw [hEq,hB] at hA
  have hV := congrArg (fun P : Op=>P v) hA.symm
  simp only [map_zero,add_zero,comp_apply] at hV
  change fderiv ℝ Z y (atom D.spare v)=fderiv ℝ F a.2 (T v)
  exact hV

private theorem phi_read (D : Inputs d) (E : D.Ambient≃D.Ambient) {t : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E)
    (hΔ : Differentiable ℝ (delta D E t)) (y : D.Ambient) (i j : Fin d) :
    let a := face D.spare y
    fderiv ℝ (φ D E t a.1 j) a.2 (V0808MixedT4SignedNativeIPP.dir i)=
      inner ℝ (e j) (fderiv ℝ (delta D E t) y (e i,0)) := by
  intro a
  let T : X→L[ℝ]S := inl ℝ X X
  let J : X→L[ℝ]D.Ambient := inl ℝ X D.Erased
  let Δ := delta D E t
  let l := innerSL ℝ (e j)
  let R : S→D.Ambient := fun q=>(q.1,a.1)
  have hRestore : y=R a.2+atom D.spare a.2.2 := by
    have h' : y=restore D.spare a := (leftInv D.spare y).symm
    refine h'.trans ?_
    change (a.2.1,a.1+rootLift D.spare a.2.2)=
      (a.2.1+0,a.1+rootLift D.spare a.2.2)
    rw [add_zero]
  have hEq : (fun u : X=>φ D E t a.1 j (a.2+T u))=(fun u=>l (Δ (y+J u))) := by
    funext u
    change l (Δ ((a.2.1+u),a.1))=l (Δ (y+J u))
    have hPoint : y+J u=(((a.2.1+u),a.1):D.Ambient)+atom D.spare a.2.2 := by
      rw [hRestore]
      change (a.2.1+0+u,a.1+(atom D.spare a.2.2).2+0)=
        (a.2.1+u+0,a.1+(atom D.spare a.2.2).2)
      rw [add_zero,add_zero,add_zero]
    rw [hPoint]
    exact congrArg l (spare_invariant D ht E he ((a.2.1+u),a.1) a.2.2).symm
  have hT : HasFDerivAt (fun u : X=>a.2+T u) T 0 := T.hasFDerivAt.const_add a.2
  have hJ : HasFDerivAt (fun u : X=>y+J u) J 0 := J.hasFDerivAt.const_add y
  have hP : Differentiable ℝ (φ D E t a.1 j) :=
    l.differentiable.comp (hΔ.comp (differentiable_fst.prodMk (differentiable_const _)))
  have hA := ((hP (a.2+T 0)).hasFDerivAt.comp (f:=fun u : X=>a.2+T u) 0 hT).fderiv
  have hInner := ((hΔ (y+J 0)).hasFDerivAt.comp (f:=fun u : X=>y+J u) 0 hJ)
  have hB := (l.hasFDerivAt.comp (f:=fun u : X=>Δ (y+J u)) 0 hInner).fderiv
  change fderiv ℝ (fun u : X=>φ D E t a.1 j (a.2+T u)) 0 = _ at hA
  change fderiv ℝ (fun u : X=>l (Δ (y+J u))) 0 = _ at hB
  rw [hEq,hB] at hA
  have hTi : T (e i)=V0808MixedT4SignedNativeIPP.dir i := by
    change (e i,0)=(basisDir i,0)
    rw [std_eq]
  simpa only [map_zero,add_zero,comp_apply,hTi,J,l,ContinuousLinearMap.inl_apply,innerSL_apply_apply] using
    congrArg (fun P : X→L[ℝ]ℝ=>P (e i)) hA.symm

set_option maxHeartbeats 1200000 in
theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (rp : D.Factor E p) (y : D.Ambient) :
    let r := radius D p
    let L₀ := L D E t p
    let Δ := delta D E t
    let V := fun z=>I D.rootMap (Δ z)
    let U := fun i : Fin d => ((e i,0):D.Ambient)
    let P := fun i : Fin d => r⁻¹ • atom D.spare (e i)
    (∑ i : Fin d,(bil L₀ V (U i) (P i) y+bil L₀ V (P i) (U i) y))=
      lowerDerivative D E t p (split D.spare y)/spareVariance D.retainedMass p := by
  intro r L₀ Δ V U P
  let a := face D.spare y
  let J := chosen D E (a.2.1,a.1)
  let Q := momentumBlock (w D E t a.1 p) a.2
  let F := fun i : Fin d=>fderiv ℝ Δ y (U i)
  obtain ⟨hL,hZ,hScore,hColumn⟩ := V0808TimeMixedNativeColumn.actual D hξ hpaths ht hp E he rp
  obtain ⟨_,_,_,_,_,_,_,_,_,hE,hEi⟩ := V0808InitialPositionSelectedChart.actual D.C ht D.root E he
  have hΔ : Differentiable ℝ Δ := delta_diff D ht E hEi
  obtain ⟨hr,hr₂,_,_⟩ := V0808TimeMixedNativeColumn.scalars D hp
  have hLower : lowerDerivative D E t p (split D.spare y)=
      ∑ i : Fin d,inner ℝ (J (F i)) (Q (e i)) := by
    have ha : a=V0808MixedT4RawScalarTape.reassoc D (split D.spare y) :=
      congrFun (V0808MixedT4RawScalarTape.exact_face D) y
    unfold lowerDerivative
    change (∑ j : Fin d,∑ i : Fin d,
      fderiv ℝ (φ D E t (V0808MixedT4RawScalarTape.reassoc D (split D.spare y)).1 j)
      (V0808MixedT4RawScalarTape.reassoc D (split D.spare y)).2 (V0808MixedT4SignedNativeIPP.dir i) *
      row D E t p (V0808MixedT4RawScalarTape.reassoc D (split D.spare y)).1 i j
        (V0808MixedT4RawScalarTape.reassoc D (split D.spare y)).2)=_
    rw [←ha]
    calc
      _ = ∑ j : Fin d,∑ i : Fin d,inner ℝ (e j) (F i) *
          inner ℝ (e j) (J.adjoint (Q (e i))) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun v : ℝ=>v*row D E t p a.1 i j a.2) (phi_read D E ht he hΔ y i j)
      _ = _ := V0808TimeMixedTraceCore.rows F J Q
  rw [hLower,←hr₂]
  have hEach (i : Fin d) : bil L₀ V (U i) (P i) y+bil L₀ V (P i) (U i) y=
      (r⁻¹*r⁻¹)*inner ℝ (J (F i)) (Q (e i)) := by
    have hMix := VisitInitialMixedCancellation.mixed D.rootMap D.spare L₀ hL Δ hΔ
      (spare_invariant D ht E he) r⁻¹ y (e i)
    refine hMix.trans ((V0808TimeMixedTraceCore.column L₀ hL (field D E t p) (I D.rootMap) (atom D.spare) J
      y (hZ y) hScore r⁻¹ r⁻¹ (hColumn y) (e i) (F i)).trans ?_)
    exact congrArg (fun z : X=>(r⁻¹*r⁻¹)*inner ℝ (J (F i)) z)
      (block_read D hξ hpaths E ht he hE hEi hZ y (e i))
  simp only [hEach,←Finset.mul_sum]
  let B := ∑ i : Fin d,inner ℝ (J (F i)) (Q (e i))
  change (r⁻¹*r⁻¹)*B=B/r^2
  rw [div_eq_mul_inv,←inv_pow,pow_two,mul_comm B]

end
end ColdStartV13.V0808TimeMixedNativeTrace
#assert_standard_axioms ColdStartV13.V0808TimeMixedNativeTrace.actual
