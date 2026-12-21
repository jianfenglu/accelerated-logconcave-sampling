import ColdStartV13.V0808DirectT4ClockHighSpare
import ColdStartV13.V0808InitialHeldWeightedBridge
import ColdStartV13.V0808DirectT4ClockFaceBills
import ColdStartV13.V0808GainUpperNativeMark
import ColdStartV13.V0808ZeroClockMomentum
import ColdStartV13.VisitGainNativeSpare

/-! The two native high moment tests are the very original held position
score and the transported old normalized spare score. No change to Γ,
the fitted chart, the multiplier, or the full density is permitted. -/
namespace ColdStartV13.V0808DirectT4OuterFaceRead
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open scoped ENNReal ContDiff Gradient RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space lift lift_apply)
open ColdStartV13.VisitSparePhysical (basis basis_adjoint precisionGain)
open ColdStartV13.ComparisonPhysicalDraws (readBlock readBlock_apply)
open ColdStartV13.VisitReducedInitialRow (paddedRows)
open ColdStartV13.VisitNativeTraceRead (atom peek)
open ColdStartV13.VisitPositionHessianRoot
open ColdStartV13.VisitNativePairAdjoints (dir)
open ColdStartV13.VisitNativeTranslatedReference (ref reference_density)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos)
open ColdStartV13.HeatEquation (density gaussian_density_contDiff_pos)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideHaar (face literal_face restore leftInv rootLift)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized sideMass)
open ColdStartV13.V0808MixedHeldNormalizedPosteriorScore (U)
open ColdStartV13.V0808InitialFixedArrayPosition (held)
open ColdStartV13.V0808MixedT4NativeQ (f column original_f)
open ColdStartV13.V0808DirectT4ClockHighSpare (field)
open ColdStartV13.V0808DirectT4ClockFaceBills (Ew M N)
open ColdStartV13.V0808InitialRawPhase (rawRead)
open ColdStartV13.V0808ZeroClockProduct (momentum)
open ColdStartV13.V0808OldBracketL1 (likelihood)
open ColdStartV13.V0808InitialNativeMultiplier (multiplier)
open ColdStartV13.V0808InitialNativeSideHeat (potential)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section

variable {d : ℕ}
local notation "X" => Space d
local notation "Op" => X→L[ℝ]X

def radius (D : Inputs d) (p : ℝ) : ℝ := Real.sqrt ((precisionGain p)^2-D.retainedMass)

def zOld (D : Inputs d) (E : D.Ambient≃D.Ambient) (p : ℝ) (y : D.Ambient) : X :=
  momentum (likelihood D.C D.depth D.ξ D.hist D.step p) (precisionGain p)
    (rawRead (column D p) (E.symm y))

private theorem root_ne_spare (D : Inputs d) : D.root≠D.spare := by
  have h : 0<D.count := by simp [Inputs.count,paddedRows]
  exact fun hEq=>Nat.ne_of_lt h (congrArg Fin.val hEq)

private theorem read_root (D : Inputs d) : D.rootMap.adjoint=readBlock D.root := by
  ext y i
  exact (basis_adjoint D.root y i).trans (readBlock_apply D.root y i).symm

private theorem erase_root (D : Inputs d) (u : X) : D.rootMap.adjoint (rootLift D.spare u)=0 := by
  ext i
  change (lift (basis D.root)).adjoint (lift (basis D.spare) u) i=0
  rw [basis_adjoint,lift_apply]
  simp [basis,root_ne_spare D]

private theorem retained_root (D : Inputs d) (y : D.Ambient) :
    D.rootMap.adjoint (face D.spare y).1=D.rootMap.adjoint y.2 := by
  rw [show (face D.spare y).1=y.2-rootLift D.spare (readBlock D.spare y.2) from
    congrArg Prod.fst (literal_face D.spare y),map_sub,erase_root D,sub_zero]

theorem radius_mem (D : Inputs d) {p : ℝ} (hp : 10≤p) : radius D p∈Icc (0:ℝ) 1 := by
  have hc := (V0808MixedT4NativeQ.retained_mass_bounds D).1
  exact ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr
    ((sub_le_self _ hc).trans (precisionGain_bounds hp).2.2)⟩

private theorem radius_pos (D : Inputs d) {p : ℝ} (hp : 10≤p) : 0<radius D p := by
  obtain ⟨_,hLo,_⟩ := precisionGain_bounds hp
  have hC := (V0808MixedT4NativeQ.retained_mass_bounds D).2
  exact Real.sqrt_pos.mpr (by linarith only [hLo,hC])

set_option maxHeartbeats 800000 in
/-- The original positive normalized held density has the same position
gradient; the normalizer and its spare Gaussian factor are x-constant. -/
theorem position (D : Inputs d) {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : D.Ambient≃D.Ambient) (rp : D.Factor E p) (y : D.Ambient) :
    D.highFaceMark t rp.fullDensity (face D.spare y) =
      gradient (held D.reference (1-t^2) (t • D.rootMap.adjoint) rp.fullDensity y.2
        (readBlock D.spare y.2) (sideMass D.spare rp.fullDensity (face D.spare y).1)) y.1 := by
  let j := D.spare
  let a := (face j y).1
  let o := readBlock j y.2
  let m := sideMass j rp.fullDensity a
  let : IsProbabilityMeasure D.reference := D.reference_probability
  have hr : 0<1-t^2 := by nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hPos := (gaussian_density_contDiff_pos D.reference hr).2
  have hA : a=y.2-rootLift j o := congrArg Prod.fst (literal_face j y)
  have hFace : face j y=(a,(y.1,o)) := (literal_face j y).trans
    (congrArg (fun e₀ : D.Erased=>(e₀,(y.1,o))) hA.symm)
  have hRest (x : X) : restore j (a,(x,o))=(x,y.2) := by
    have hFy : face j (x,y.2)=(a,(x,o)) := (literal_face j (x,y.2)).trans
      (congrArg (fun e₀ : D.Erased=>(e₀,(x,o))) hA.symm)
    rw [←hFy]
    exact leftInv j (x,y.2)
  let u := fun x : X=> Real.log (normalized j rp.fullDensity a (x,o))+D.heatField t a x
  have he : held D.reference (1-t^2) (t • D.rootMap.adjoint) rp.fullDensity y.2 o m =
      fun x=>u x-Real.log (stdDensity o) := by
    funext x
    have hF : 0<rp.fullDensity (x,y.2)/m := div_pos (rp.fullPos (x,y.2)) (rp.sideMassPos a)
    let b := density D.reference (1-t^2) (x+t • D.rootMap.adjoint y.2)
    have hP : 0<b := hPos _
    change Real.log ((rp.fullDensity (x,y.2)/m)/(b*stdDensity o))=_
    refine (Real.log_div hF.ne' (mul_pos hP (stdDensity_pos o)).ne').trans ?_
    rw [Real.log_mul hP.ne' (stdDensity_pos o).ne']
    change _=Real.log (rp.fullDensity (restore j (a,(x,o)))/m)+
      (-Real.log (density D.reference (1-t^2) (x+t • D.rootMap.adjoint a)))-Real.log (stdDensity o)
    rw [hRest,retained_root D y]
    unfold b
    ring
  rw [he]
  change D.highFaceMark t rp.fullDensity (face j y)=_
  rw [hFace]
  change gradient u y.1=gradient (fun x=>u x-Real.log (stdDensity o)) y.1
  unfold gradient
  rw [fderiv_sub_const]

set_option maxHeartbeats 1600000 in
/-- The high face spare score is r times the *same* normalized old mark
on the native chart, with the exact completed column radius. -/
theorem spare (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (rp : D.Factor E p) (y : D.Ambient) :
    field D E t p y=radius D p • zOld D E p y := by
  let j := D.spare
  let R := D.rootMap
  let T : D.Erased→L[ℝ]X := t • R.adjoint
  let k := likelihood D.C D.depth D.ξ D.hist D.step p
  let b := column D p
  let β := precisionGain p
  let r := radius D p
  let : IsProbabilityMeasure D.reference := D.reference_probability
  obtain ⟨_,_,_,_,_,_,_,_,_,hE,hEi⟩ :=
    V0808InitialPositionSelectedChart.actual D.C ht D.root E he
  obtain ⟨hk,hkP,_⟩ := (V0808CanonicalOldLikelihood.actual D.C.frame D.depth hξ D.hist D.step).2 p hp
  have hF : rp.fullDensity=obs E (raw k b) := by
    rw [original_f D hξ hpaths hp E hE hEi rp]
    unfold f
    rw [max_eq_right hp]
  obtain ⟨hS,hShift⟩ := V0808InitialPhysicalSpareFixed.actual D.root j (root_ne_spare D)
    (fun x z=>VisitRootMomentumInverse.initialMomentumAt D.C.frame D.C.p1 ((2*t,x),z)) E he
  have hr : 0<1-t^2 := by nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hT (u : X) : T (atom j u).2=0 := by
    change t • R.adjoint (rootLift j u)=0
    rw [erase_root D u,smul_zero]
  let L := fun z=>Real.log (obs E (raw k b) z/ref D.reference (1-t^2) T z)
  have hLg : L=(Real.log ∘ rp.fullDensity)-(Real.log ∘ ref D.reference (1-t^2) T) := by
    funext z
    change Real.log (obs E (raw k b) z/ref D.reference (1-t^2) T z)=
      Real.log (rp.fullDensity z)-Real.log (ref D.reference (1-t^2) T z)
    rw [show obs E (raw k b) z=rp.fullDensity z from (congrFun hF z).symm]
    exact Real.log_div (rp.fullPos z).ne' ((reference_density D.reference hr T).2.2 z).ne'
  have hβ : β≠0 := (precisionGain_bounds hp).1.ne'
  have hr₀ : r≠0 := (radius_pos D hp).ne'
  have hCb : β*b j=r := by
    have h := V0808ZeroClockMomentum.factor D.retainedColumn
      (V0808MixedT4NativeQ.retained_mass_bounds D).2 hp
    change r⁻¹*b j=β⁻¹ at h
    field_simp [hr₀,hβ] at h
    linarith only [h]
  apply (toDual ℝ X).injective
  ext u
  rw [V0808DirectT4ClockHighSpare.read D hξ hpaths ht hp E he hE hEi rp y,
    (toDual ℝ X).apply_symm_apply]
  have hRead : (face D.spare y).2.2=readBlock j y.2 :=
    congrArg (fun q : D.Erased×(X×X)=>q.2.2) (literal_face D.spare y)
  simp only [add_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,
    toDual_apply_apply,hRead]
  change (fderiv ℝ (Real.log ∘ rp.fullDensity) y) (atom j u)+
      inner ℝ (readBlock j y.2) u = inner ℝ (r • zOld D E p y) u
  have hDw : DifferentiableAt ℝ (Real.log ∘ rp.fullDensity) y :=
    (rp.fullSmooth.differentiable (by norm_num) y).log (rp.fullPos y).ne'
  have hDr : DifferentiableAt ℝ (Real.log ∘ ref D.reference (1-t^2) T) y :=
    ((reference_density D.reference hr T).2.1.differentiable (by norm_num) y).log
      ((reference_density D.reference hr T).2.2 y).ne'
  have hL : dir L (atom j u) y=(fderiv ℝ (Real.log ∘ rp.fullDensity) y) (atom j u)+
      inner ℝ (readBlock j y.2) u := by
    rw [dir,hLg,fderiv_sub hDw hDr,sub_apply,VisitGainNativeSpare.ref_spare D.reference hr T j hT,sub_neg_eq_add]
    rfl
  have hw := VisitGainNativeSpare.score D.reference hr T k hk hkP b E hE hEi j hT hS hShift (E.symm y) u
  change dir L (atom j u) (E (E.symm y))=b j*inner ℝ (VisitGainNativeSpare.momentum k b (E.symm y)) u at hw
  rw [Equiv.apply_symm_apply] at hw
  have hz : VisitGainNativeSpare.momentum k b (E.symm y)=β • zOld D E p y :=
    V0808GainUpperNativeMark.normalized k b E p hβ y
  rw [←hL,hw,hz]
  calc
    _ = (β*b j)*inner ℝ (zOld D E p y) u := by rw [real_inner_smul_left]; ring
    _ = _ := by rw [hCb,real_inner_smul_left]

end
end ColdStartV13.V0808DirectT4OuterFaceRead

#assert_standard_axioms ColdStartV13.V0808DirectT4OuterFaceRead.position
#assert_standard_axioms ColdStartV13.V0808DirectT4OuterFaceRead.spare
