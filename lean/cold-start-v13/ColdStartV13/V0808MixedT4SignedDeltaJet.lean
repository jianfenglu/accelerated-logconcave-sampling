import ColdStartV13.V0808MixedT4RawRetainedDelta
import ColdStartV13.V0808DirectT4ClockHeatReference
import ColdStartV13.V0808DirectT4ClockLowerRead
import ColdStartV13.V0808DirectT4ClockLowerCarrierJets
import ColdStartV13.VisitInitialScheduledForceSmooth

/-! Original retained time mark: one spatial derivative on the same
kept root and on the literal fitted inverse chart. -/
namespace ColdStartV13.V0808MixedT4SignedDeltaJet
open Set MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped BigOperators ContDiff Gradient NNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitGrid (Clock)
open ColdStartV13.ComparisonTableTree (rootMatrix rootRadius rootRight)
open ColdStartV13.ImplicitRowMap (solve_contDiff)
open ColdStartV13.VisitLiteralTimeVelocity (fitted cardPoly)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideHaar (face rootLift)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitRankOneGaussian (remainder)
open ColdStartV13.V0808MixedT4RawDeltaSquare (delta fitRead refRead)
open ColdStartV13.V0808MixedHeldNormalizedPosteriorScore (primal)
open private read_eq from ColdStartV13.V0808DirectT4ClockLowerCarrierJets
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X

theorem fitted_C1 (D : Inputs d) (t : ℝ) :
    ContDiff ℝ 1 (fun z : S=>fitted D.C.frame D.C.p1 t z.1 z.2) := by
  let C := D.C
  let F := C.frame
  have hA : 90≤C.A := by have := C.hA; omega
  have hForce (j : Clock C.p) : ContDiff ℝ 1 (F.force (rootRadius C.p j)) :=
    (VisitInitialScheduledForceSmooth.actual_force_rows hA C.k16 rfl C.cut C.hk
      C.hsc C.hU C.hlip C.x₀ C.hmode j).of_le (by norm_num)
  have hRight : ContDiff ℝ 1 (fun z : S=>rootRight C.p z.1 z.2) := by
    apply contDiff_pi.mpr
    intro j
    exact contDiff_fst.add (contDiff_snd.const_smul _)
  have hRoot : ContDiff ℝ 1 (fun z : S=>F.rootSolve z.1 z.2) :=
    (solve_contDiff (rootMatrix C.p) (fun j=>F.force (rootRadius C.p j))
      F.root_force_lip hForce one_ne_zero F.root_row F.root_contract).comp hRight
  change ContDiff ℝ 1 (fun z : S=>∑ j : Clock C.p,
    (cardPoly C.p C.p1 j).eval (2*t) • F.force (rootRadius C.p j) (F.rootSolve z.1 z.2 j))
  refine ContDiff.sum fun j _=>?_
  exact ((hForce j).comp
    (((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Clock C.p=>X) j).contDiff).comp hRoot)).const_smul _

theorem fixed_carrier_face (D : Inputs d) (a : D.Erased)
    (ha : peek D.spare ((0:X),a)=0) (x : X) :
    face D.spare (x,a)=(a,(x,(0:X))) := by
  have hR : (rootLift D.spare).adjoint a=0 := (read_eq D a).trans ha
  change (a-rootLift D.spare ((rootLift D.spare).adjoint a),
    (x,(rootLift D.spare).adjoint a))=(a,(x,(0:X)))
  rw [hR,map_zero,sub_zero]

def along (D : Inputs d) (E : D.Ambient≃D.Ambient) (t : ℝ)
    (a : D.Erased) (z : S) : X := delta D E t (z.1,a)

theorem actual (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (a : D.Erased)
    (ha : peek D.spare ((0:X),a)=0) :
    ContDiff ℝ 1 (along D E t a) ∧ ∃ K : ℝ,0≤K ∧ ∀ z,
      ‖along D E t a z‖≤K*(1+‖z‖) ∧ ‖fderiv ℝ (along D E t a) z‖≤K := by
  let C := D.C
  let A : S→D.Ambient := fun z=>(z.1,a)
  let P : D.Ambient→L[ℝ]S :=
    (fst ℝ X D.Erased).prod (D.rootMap.adjoint.comp (snd ℝ X D.Erased))
  let F : S→X := fun z=>fitted C.frame C.p1 t z.1 z.2
  let copy : S→X := F ∘ P ∘ E.symm ∘ A
  let J := D.heatField t a
  let L : (X→L[ℝ]ℝ)→L[ℝ]X := primal
  let ref : S→X := fun z=>L (fderiv ℝ J z.1)
  have hA : ContDiff ℝ 1 A := contDiff_fst.prodMk contDiff_const
  have hALip : LipschitzWith 1 A := by
    simpa only [max_self] using
      (LipschitzWith.prod_fst (α:=X) (β:=X)).prodMk (LipschitzWith.const' (K:=1) a)
  obtain ⟨_,hEi,K₁,_,hEP⟩ := V0808DirectT4ClockLowerRead.chart C ht D.root E he
  obtain ⟨K₀,hF⟩ := V0808MixedT4RawFittedLipschitz.actual C.frame C.p1 t
  let M : NNReal := K₀*(‖P‖₊*(K₁*1))
  have hCopyLip : LipschitzWith M copy :=
    hF.comp (P.lipschitzWith.comp (hEP.lip.comp hALip))
  have hCopy : ContDiff ℝ 1 copy :=
    (fitted_C1 D t).comp (P.contDiff.comp ((hEi.of_le (by norm_num)).comp hA))
  obtain ⟨hJ,_,H,hH,hB⟩ := V0808DirectT4ClockHeatReference.fixed_side D ht a
  have hGrad : ContDiff ℝ 1 (fderiv ℝ J) := hJ.fderiv_right (m:=1) (by norm_num)
  let Q : S→L[ℝ]X := fst ℝ X X
  have hRef : ContDiff ℝ 1 ref := L.contDiff.comp (hGrad.comp Q.contDiff)
  have hL₀ : 0≤‖L‖ := norm_nonneg L
  have hQ₀ : 0≤‖Q‖ := norm_nonneg Q
  have hRefD (z : S) : ‖fderiv ℝ ref z‖≤‖L‖*H*‖Q‖ := by
    have h := (L.hasFDerivAt.comp z
      (((hGrad.differentiable_one (Q z)).hasFDerivAt).comp z Q.hasFDerivAt)).fderiv
    change fderiv ℝ ref z=L.comp ((fderiv ℝ (fderiv ℝ J) (Q z)).comp Q) at h
    rw [h]
    calc
      _ ≤ ‖L‖ * (‖fderiv ℝ (fderiv ℝ J) (Q z)‖*‖Q‖) :=
        (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) hL₀)
      _ ≤ ‖L‖*H*‖Q‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hB (Q z)).2 hQ₀) hL₀
  have hRefV (z : S) : ‖ref z‖≤(‖L‖*H)*(1+‖z‖) := by
    calc
      _ ≤ ‖L‖*‖fderiv ℝ J z.1‖ := L.le_opNorm _
      _ ≤ ‖L‖*(H*(1+‖z.1‖)) := mul_le_mul_of_nonneg_left (hB z.1).1 hL₀
      _ ≤ (‖L‖*H)*(1+‖z‖) := by
        rw [←mul_assoc]
        have hPosNorm : 1+‖z.1‖≤1+‖z‖ := by
          linarith only [norm_fst_le z]
        exact mul_le_mul_of_nonneg_left hPosNorm (mul_nonneg hL₀ hH)
  have hCopyV (z : S) : ‖copy z‖≤((M:ℝ)+‖copy 0‖)*(1+‖z‖) :=
    VisitActualArrayEnvelope.uniform_linear_growth_of_lipschitz (T:=Unit) (fun _=>copy)
      (norm_nonneg _) (fun _=>hCopyLip) (fun _=>le_rfl) () z
  have hEq : along D E t a=ref-copy := by
    funext z
    change -(fitRead D E t (z.1,a))+refRead D t (z.1,a)=ref z-copy z
    have hAt : refRead D t (z.1,a)=ref z := by
      unfold refRead
      rw [fixed_carrier_face D a ha z.1]
      rfl
    rw [hAt,show fitRead D E t (z.1,a)=copy z from rfl]
    abel
  let B : ℝ := (M:ℝ)+‖copy 0‖+‖L‖*H+‖L‖*H*‖Q‖
  have hB₀ : 0≤B := by dsimp only [B]; positivity
  have hSmooth : ContDiff ℝ 1 (along D E t a) := by
    rw [hEq]
    exact hRef.sub hCopy
  refine ⟨hSmooth,B,hB₀,fun z=>?_⟩
  have hEqD := ((hRef.differentiable_one z).hasFDerivAt.sub
      (hCopy.differentiable_one z).hasFDerivAt).fderiv
  have hCopyD := (hCopy.differentiable_one z).hasFDerivAt.le_of_lipschitz hCopyLip
  constructor
  · rw [hEq]
    change ‖ref z-copy z‖≤_
    refine (norm_sub_le _ _).trans ((add_le_add (hRefV z) (hCopyV z)).trans ?_)
    rw [←add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp only [B]
    linarith only [show 0≤‖L‖*H*‖Q‖ by positivity]
  · rw [hEq,hEqD]
    refine (norm_sub_le _ _).trans ((add_le_add (hRefD z) hCopyD).trans ?_)
    dsimp only [B]
    linarith only [norm_nonneg (copy 0),show 0≤‖L‖*H by positivity]

end
end ColdStartV13.V0808MixedT4SignedDeltaJet
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedDeltaJet.fitted_C1
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedDeltaJet.actual
