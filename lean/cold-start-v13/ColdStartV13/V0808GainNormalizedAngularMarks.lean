import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitNativeRetainedAffine
import ColdStartV13.VisitActualNativeMomentumEnergy
import ColdStartV13.VisitGainColumnPhysicalSplit

/-! The actual compact angular marks are affine in the *normalized*
old score. The physical columns and both operators forget the spare
without changing either the actual observed law or the native chart. -/
namespace ColdStartV13.V0808GainNormalizedAngularMarks
open MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitNativeTraceRead (peek atom)
open ColdStartV13.VisitSparePhysical (basis precisionGain)
open ColdStartV13.VisitNativeArrayAffineScore (pull offset residual)
open ColdStartV13.VisitNativeRetainedAffine (adjoint_pull_spare pull_invariant offset_invariant)
open ColdStartV13.VisitActualAngularMixed (Z correction correction_literal arrayJac)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark rawRead)
open ColdStartV13.VisitNativeArrayBilinear (G)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAngularZeroSpare (score_spare correction_spare adjoint_spare_drop)
open ColdStartV13.VisitSpareTranslation (directional_atom inverse_atom derivative_invariant)
open scoped ContDiff RealInnerProductSpace
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n

def physical (j : Fin n) (a : ℝ) (c : Fin n→ℝ) : Fin n→ℝ :=
  fun i=>if i=j then 0 else a*c i

def hMatrix (E : S≃S) (η : Fin n→ℝ) (y : S) : X→L[ℝ]A :=
  (((pull E y).adjoint-ContinuousLinearMap.id ℝ A) : A→L[ℝ]A).comp (lift η)

def wMatrix (E : S≃S) (v : Fin n→ℝ) (y : S) : X→L[ℝ]A :=
  ((arrayJac E (E.symm y)-ContinuousLinearMap.id ℝ A) : A→L[ℝ]A).comp (lift v)

private theorem lift_drop (j : Fin n) (a : ℝ) (c : Fin n→ℝ) (z : X) :
    lift c (a • z)=lift (physical j a c) z+(atom j ((a*c j) • z)).2 := by
  ext ij
  obtain ⟨i,l⟩ := ij
  change c i*(a*z l)=physical j a c i*z l+basis j i*((a*c j)*z l)
  by_cases he : i=j
  · subst i
    simp [physical,basis]
    ring
  · simp only [physical,basis,ite_eq_right he,zero_mul,add_zero]
    ring

private theorem read_drop (j : Fin n) (a : ℝ) (b : Fin n→ℝ)
    (y : A) (hy : ComparisonPhysicalDraws.readBlock j y=0) :
    a • ((lift b).adjoint y)=(lift (physical j a b)).adjoint y := by
  rw [adjoint_spare_drop j b y hy]
  ext k
  change a*((lift (fun i=>if i=j then 0 else b i)).adjoint y k)=_
  rw [adjoint_apply_coord,adjoint_apply_coord,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : i=j
  · simp only [physical,ite_eq_left he,zero_mul,mul_zero]
  · simp only [physical,ite_eq_right he,mul_assoc]

private theorem raw_normalized (k : Joint X→ℝ) (b : Fin n→ℝ) (E : S≃S) (y : S)
    (p : ℝ) (hp : precisionGain p≠0) :
    Z k b E y=(precisionGain p) • observedMark k p b E y := by
  simp only [Z,Function.comp_apply,observedMark,VisitActualPhaseMomentumL2.score,rawRead,
    VisitGainNativeSpare.momentum,gradient,map_smul,smul_smul,mul_inv_cancel₀ hp,one_smul]

/-- Literal h and W, plus both projected terms. The output remains the
original actual mark on the input chart, rather than reselecting a low
fibre where an analogous formula holds. -/
theorem actual (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : A→L[ℝ]X) (Linv : A→L[ℝ]A) (E : S≃S)
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hX : ∀x,(E x).1=x.1) (j : Fin n)
    (hD : ∀u,D (atom j u).2=0) (hS : ∀x,peek j (E x)=peek j x)
    (hShift : ∀x u,E (x+atom j u)=E x+atom j u)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hpos : ∀x,0<k x)
    (b v : Fin n→ℝ) (p : ℝ) (hp : precisionGain p≠0) (y : S) :
    let β := precisionGain p
    let z := observedMark k p b E y
    let η := physical j β b
    let η' := physical j β v
    let H := hMatrix E η y
    let W := wMatrix E η' y
    let B := offset P r D E y
    let h := G (fun x=>Real.log (obs E (raw k b) x/ref P r D x)) y-lift b (Z k b E y)
    let w := correction k b v E y
    h=H z+B ∧ w=W z ∧
      β • ((lift b).adjoint w+(lift v).adjoint h)=
        ((lift η).adjoint.comp W+(lift η').adjoint.comp H) z+(lift η').adjoint B ∧
      Linv h=(Linv.comp H) z+Linv B := by
  intro β z η η' H W B h w
  have hEd := hE.differentiable (by norm_num)
  have hId := hI.differentiable (by norm_num)
  have hz : Z k b E y=β • z := raw_normalized k b E y p hp
  have hH : h=H z+B := by
    have he := residual P hr D k hk hpos b E hE hI hX y
    change h=_ at he
    rw [he,show H=hMatrix E η y from rfl]
    simp only [hMatrix,sub_apply,comp_apply,id_apply,hz]
    rw [lift_drop j β b z,map_add,adjoint_pull_spare E hId j hS]
    change (pull E y).adjoint (lift η z)+(atom j ((β*b j) • z)).2-
      (lift η z+(atom j ((β*b j) • z)).2)+B=_
    abel
  have hW : w=W z := by
    have he := correction_literal k b v E y
    change w=_ at he
    rw [he,show W=wMatrix E η' y from rfl]
    simp only [wMatrix,sub_apply,comp_apply,id_apply,hz]
    have ha : arrayJac E (E.symm y) (atom j ((β*v j) • z)).2=
        (atom j ((β*v j) • z)).2 :=
      congrArg Prod.snd (directional_atom E hEd j hShift (E.symm y) ((β*v j) • z))
    rw [lift_drop j β v z,map_add,ha]
    change arrayJac E (E.symm y) (lift η' z)+(atom j ((β*v j) • z)).2-
      (lift η' z+(atom j ((β*v j) • z)).2)=_
    abel
  have hsH : ComparisonPhysicalDraws.readBlock j h=0 :=
    score_spare P hr D k hk hpos b E hE hI j hD hS hShift y
  have hsW : ComparisonPhysicalDraws.readBlock j w=0 := correction_spare E hEd j hS k b v y
  refine ⟨hH,hW,?_ ,?_⟩
  · rw [smul_add,read_drop j β b w hsW,read_drop j β v h hsH,hW,hH,map_add]
    simp only [add_apply,comp_apply,add_assoc,η,η']
  · simp only [hH,map_add,comp_apply]

/-- The coefficient fields are fixed when the original last spare is
moved. Thus the same field, evaluated before or after its true OU
degradation, can be taken outside the physical conditional expectation. -/
theorem held (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : A→L[ℝ]X) (E : S≃S) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (j : Fin n) (hD : ∀u,D (atom j u).2=0) (hS : ∀x,peek j (E x)=peek j x)
    (hShift : ∀x u,E (x+atom j u)=E x+atom j u)
    (η v : Fin n→ℝ) (y : S) (u : X) :
    hMatrix E η (y+atom j u)=hMatrix E η y ∧
    wMatrix E v (y+atom j u)=wMatrix E v y ∧
    offset P r D E (y+atom j u)=offset P r D E y := by
  have hEd := hE.differentiable (by norm_num)
  have hId := hI.differentiable (by norm_num)
  refine ⟨?_,?_,offset_invariant P hr D E hEd (hI.of_le (by norm_num)) j hD hS hShift y u⟩
  · unfold hMatrix
    rw [pull_invariant E hId j hShift]
  · unfold wMatrix arrayJac
    rw [inverse_atom E _ (fun x=>hShift x u),
      derivative_invariant E hEd _ (fun x=>hShift x u)]

end
end ColdStartV13.V0808GainNormalizedAngularMarks

#assert_standard_axioms ColdStartV13.V0808GainNormalizedAngularMarks.actual
#assert_standard_axioms ColdStartV13.V0808GainNormalizedAngularMarks.held
#print axioms ColdStartV13.V0808GainNormalizedAngularMarks.actual
#print axioms ColdStartV13.V0808GainNormalizedAngularMarks.held
