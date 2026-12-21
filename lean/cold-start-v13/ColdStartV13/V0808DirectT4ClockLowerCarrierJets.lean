import ColdStartV13.V0808DirectT4ClockLowerNativeGrowth

/-! The original erased carrier admits a literal linear retraction.
This produces measurable jets without assuming smoothness in precision
or changing a function on the original Haar law. -/
namespace ColdStartV13.V0808DirectT4ClockLowerCarrierJets
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff
open ColdStartV13.VisitArrayConditioning (Space lift lift_isometry)
open ColdStartV13.VisitSparePhysical (basis basis_unit basis_adjoint)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.ComparisonPhysicalDraws (readBlock_apply)
open ColdStartV13.VisitRankOneGaussian (remainder read_remainder_zero)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideHaar (face rootLift)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (carrier)
open ColdStartV13.V0808MixedT4NativeQ (w)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Z" => X×X

def clean (D : Inputs d) : D.Erased→L[ℝ]D.Erased := remainder (rootLift D.spare)

private theorem read_eq (D : Inputs d) (b : D.Erased) :
    (rootLift D.spare).adjoint b=peek D.spare ((0:X),b) := by
  ext i
  change (lift (basis D.spare)).adjoint b i=(ComparisonPhysicalDraws.readBlock D.spare b) i
  rw [basis_adjoint,readBlock_apply]

theorem clean_carrier (D : Inputs d) (b : D.Erased) :
    peek D.spare ((0:X),clean D b)=0 := by
  rw [←read_eq D (clean D b)]
  exact read_remainder_zero (rootLift D.spare) (lift_isometry _ (basis_unit D.spare)) b

theorem clean_eq (D : Inputs d) (b : D.Erased) (h : peek D.spare ((0:X),b)=0) :
    clean D b=b := by
  unfold clean remainder
  rw [sub_apply,id_apply,comp_apply,read_eq D b,h,map_zero,sub_zero]

def W (D : Inputs d) (E : D.Ambient≃D.Ambient) (t : ℝ) (q : ℝ×D.Erased) : Z→X :=
  w D E t (clean D q.2) q.1

theorem exact_same (D : Inputs d) (E : D.Ambient≃D.Ambient) (t p : ℝ) (b : D.Erased)
    (h : peek D.spare ((0:X),b)=0) : W D E t (p,b)=w D E t b p := by
  unfold W
  rw [clean_eq D b h]

theorem same_face (D : Inputs d) (E : D.Ambient≃D.Ambient) (t v : ℝ) :
    ∀ᵐ b ∂(D.fullLaw E v).map (fun y=>(face D.spare y).1),∀ p,W D E t (p,b)=w D E t b p :=
  (carrier D.spare (D.fullLaw E v)).mono (fun b h p=>exact_same D E t p b h)

private theorem map_param_borel {P S F : Type*}
    [MeasurableSpace P] [MeasurableSpace S] [MeasurableSpace F]
    (f : P→S→F) (hf : Measurable (Function.uncurry f)) (g : P→P) (hg : Measurable g) :
    Measurable (Function.uncurry (fun p=>f (g p))) := by
  let read : P×S→P×S := fun q=>(g q.1,q.2)
  have hm : Measurable read := (hg.comp measurable_fst).prodMk measurable_snd
  exact hf.comp hm

set_option maxHeartbeats 1250000 in
theorem projected_borel (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    (E : D.Ambient≃D.Ambient) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm) :
    Measurable (Function.uncurry (W D E t)) := by
  let A := ℝ×D.Erased
  let P : A→A := fun q=>(q.1,clean D q.2)
  let W₀ : A→Z→X := fun q=>w D E t q.2 q.1
  have hP : Measurable P := measurable_fst.prodMk ((clean D).continuous.measurable.comp measurable_snd)
  have hWB : Measurable (Function.uncurry W₀) :=
    (V0808DirectT4ClockLowerNativeBorel.first_jets_borel D hξ hpaths E (t:=t) ht he hE hEi).1
  exact map_param_borel (P:=A) (S:=Z) (F:=X) W₀ hWB P hP

set_option maxHeartbeats 1200000 in
theorem growth (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    (E : D.Ambient≃D.Ambient) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E)
    (b : D.Erased) : ∃ B : ℝ,0≤B ∧ ∃ n : ℕ,∀ p : ℝ,
      ContDiff ℝ 2 (W D E t (p,b)) ∧ ∀ z : Z,
      ‖W D E t (p,b) z‖≤B*(1+‖z‖)^n ∧
      ‖fderiv ℝ (W D E t (p,b)) z‖≤B*(1+‖z‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (W D E t (p,b))) z‖≤B*(1+‖z‖)^n :=
  V0808DirectT4ClockLowerNativeGrowth.fixed_side D hξ hpaths E ht he (clean D b) (clean_carrier D b)

set_option maxHeartbeats 1400000 in
theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    (E : D.Ambient≃D.Ambient) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm) :
    (∀ b : D.Erased,∃ B : ℝ,0≤B ∧ ∃ n : ℕ,∀ p : ℝ,
      ContDiff ℝ 2 (W D E t (p,b)) ∧ ∀ z : Z,
      ‖W D E t (p,b) z‖≤B*(1+‖z‖)^n ∧
      ‖fderiv ℝ (W D E t (p,b)) z‖≤B*(1+‖z‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (W D E t (p,b))) z‖≤B*(1+‖z‖)^n) ∧
    Measurable (Function.uncurry (W D E t)) ∧
    Measurable (fun y : (ℝ×D.Erased)×Z=>fderiv ℝ (W D E t y.1) y.2) ∧
    Measurable (fun y : (ℝ×D.Erased)×Z=>fderiv ℝ (fderiv ℝ (W D E t y.1)) y.2) := by
  let A := ℝ×D.Erased
  let P : A→Z→X := W D E t
  have hW : Measurable (Function.uncurry P) := projected_borel D hξ hpaths E ht he hE hEi
  have hC (q : A) : ContDiff ℝ 2 (P q) := by
    obtain ⟨_,_,_,h⟩ := growth D hξ hpaths E ht he q.2
    exact (h q.1).1
  have hJ := V0808DirectT4ClockLowerScoreCore.borel_jets (A:=A) (I:=Fin d) P hW hC
  exact ⟨growth D hξ hpaths E ht he,hW,hJ.1,hJ.2⟩

end
end ColdStartV13.V0808DirectT4ClockLowerCarrierJets

#assert_standard_axioms ColdStartV13.V0808DirectT4ClockLowerCarrierJets.clean_carrier
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockLowerCarrierJets.clean_eq
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockLowerCarrierJets.same_face
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockLowerCarrierJets.projected_borel
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockLowerCarrierJets.growth
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockLowerCarrierJets.actual
