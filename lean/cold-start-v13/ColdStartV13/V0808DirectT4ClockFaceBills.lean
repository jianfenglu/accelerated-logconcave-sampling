import ColdStartV13.V0808DirectT4ClockHeatReference
import ColdStartV13.V0808DirectT4ClockRootChosen
import ColdStartV13.V0808DirectT4ClockRootFormBills
import ColdStartV13.V0808DirectT4ClockSelectedBorel
import ColdStartV13.V0808DirectT4ClockHighSpare

/-! Measurable original H and high Ew bills. We use exact polar square forms
instead of treating the parameter-dependent matrix square root as Borel. -/
namespace ColdStartV13.V0808DirectT4ClockFaceBills
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitGramGeometry (hsSq hs_nonneg)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionClockMarker (selectedBlock localClockJet)
open ColdStartV13.VisitPositionAugmentedHessian (hNRoot)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideHaar (face face_meas)
open ColdStartV13.V0808MixedT4RawNativeMultiplier (chosen)
open ColdStartV13.V0808MixedT4NativeQ (w)
open ColdStartV13.V0808DirectT4ClockSelectedBorel (T)
open ColdStartV13.V0808DirectT4ClockRootFormBills (square_form)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Z" => X×X
local notation "Op" => X→L[ℝ]X

def N (D : Inputs d) (E : D.Ambient≃D.Ambient) (b : D.Erased) (x : X) : Op :=
  chosen D E (x,b)

theorem heat_C2 (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (b : D.Erased) :
    ContDiff ℝ 2 (D.heatField t b) := (V0808DirectT4ClockHeatReference.fixed_side D ht b).1

def M (D : Inputs d) (E : D.Ambient≃D.Ambient) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (b : D.Erased) : X→Op :=
  hNRoot (D.heatField t b) (heat_C2 D ht b) (N D E b)

def H (D : Inputs d) (E : D.Ambient≃D.Ambient) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (a v : ℝ) (χ : ℝ→ℝ) (q : D.Erased×Z) : ℝ :=
  hsSq (std (I:=Fin d)) ((M D E ht q.1 q.2.1).comp (T D E t a v χ (q.1,q.2.2) q.2.1))+
    ∑ j : Fin d,hsSq (std (I:=Fin d))
      (fderiv ℝ (T D E t a v χ (q.1,q.2.2)) q.2.1 (std j))

def Ew (D : Inputs d) (E : D.Ambient≃D.Ambient) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (v : ℝ) (q : D.Erased×Z) : ℝ :=
  ‖M D E ht q.1 q.2.1 (w D E t q.1 v q.2)‖^2

theorem at_carrier (D : Inputs d) (E : D.Ambient≃D.Ambient) {t : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (a v : ℝ) (χ : ℝ→ℝ) (b : D.Erased)
    (hb : peek D.spare ((0:X),b)=0) (z : Z) :
    H D E ht a v χ (b,z) =
      hsSq (std (I:=Fin d)) ((M D E ht b z.1).comp
        (selectedBlock (w D E t b) D.retainedMass a v χ z.2 z.1))+
        localClockJet (w D E t b) D.retainedMass a v χ z.1 z.2 := by
  unfold H localClockJet
  rw [V0808DirectT4ClockSelectedBorel.at_carrier D E t a v χ b hb z.2]

theorem H_nonneg (D : Inputs d) (E : D.Ambient≃D.Ambient) {t : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (a v : ℝ) (χ : ℝ→ℝ) (q : D.Erased×Z) :
    0≤H D E ht a v χ q :=
  add_nonneg (hs_nonneg _ _) (Finset.sum_nonneg (fun _ _=>hs_nonneg _ _))

theorem Ew_nonneg (D : Inputs d) (E : D.Ambient≃D.Ambient) {t : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (v : ℝ) (q : D.Erased×Z) : 0≤Ew D E ht v q :=
  sq_nonneg _

private theorem app {A E F : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace (E→L[ℝ]F)] [BorelSpace (E→L[ℝ]F)]
    [SecondCountableTopology (E→L[ℝ]F)] [SecondCountableTopology E]
    {L : A→E→L[ℝ]F} {v : A→E} (hL : Measurable L) (hv : Measurable v) :
    Measurable (fun a=>L a (v a)) :=
  ((continuous_fst.clm_apply continuous_snd :
    Continuous (fun z : (E→L[ℝ]F)×E=>z.1 z.2)).measurable).comp (hL.prodMk hv)

set_option maxHeartbeats 2000000 in
theorem root_joint (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) :
    Continuous (fun q : D.Erased×X=>fderiv ℝ (N D E q.1) q.2) ∧
    ∃ K : ℝ,0≤K ∧ ∀ b x,‖fderiv ℝ (N D E b) x‖≤K := by
  let L : X→L[ℝ]D.Ambient := inl ℝ X D.Erased
  obtain ⟨hN,K,hK,hND⟩ := V0808DirectT4ClockRootChosen.actual D ht E he
  have hL (q : D.Erased×X) : HasFDerivAt (fun x : X=>(x,q.1)) L q.2 :=
    (hasFDerivAt_id q.2).prodMk (hasFDerivAt_const q.1 q.2)
  have hD (q : D.Erased×X) : fderiv ℝ (N D E q.1) q.2=
      (fderiv ℝ (chosen D E) (q.2,q.1)).comp L :=
    ((hN.differentiable (by norm_num) (q.2,q.1)).hasFDerivAt.comp q.2 (hL q)).fderiv
  refine ⟨?_,K*‖L‖,mul_nonneg hK (norm_nonneg L),fun b x=>?_⟩
  · rw [funext hD]
    exact (((hN.continuous_fderiv (by norm_num)).comp continuous_swap).clm_comp continuous_const)
  rw [hD (b,x)]
  exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hND (x,b)) (norm_nonneg L))

private theorem adjoint_norm_borel {P : Type*} [MeasurableSpace P]
    (N₁ : P→X→L[ℝ]Op) (u : P→X) (hN₁ : Measurable N₁) (hu : Measurable u) (i : Fin d) :
    Measurable (fun q=>‖(N₁ q (std i)).adjoint (u q)‖^2) := by
  have hO : Measurable (fun q=>N₁ q (std i)) := app hN₁ measurable_const
  have hA : Measurable (fun q=>(N₁ q (std i)).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.measurable.comp hO
  exact (app hA hu).norm.pow_const 2

private theorem scalar_form_borel {P : Type*} [MeasurableSpace P]
    (J₂ : P→X→L[ℝ](X→L[ℝ]ℝ)) (N₁ : P→X→L[ℝ]Op) (u : P→X)
    (hJ₂ : Measurable J₂) (hN₁ : Measurable N₁) (hu : Measurable u) :
    Measurable (fun q=>J₂ q (u q) (u q)+∑ i : Fin d,‖(N₁ q (std i)).adjoint (u q)‖^2) := by
  have hJ₁ : Measurable (fun a=>J₂ a (u a)) := app hJ₂ hu
  have hJ₀ : Measurable (fun a=>J₂ a (u a) (u a)) := app hJ₁ hu
  exact hJ₀.add (Finset.measurable_sum _ (fun i _=>adjoint_norm_borel N₁ u hN₁ hu i))

set_option maxHeartbeats 1050000 in
private theorem root_scalar_borel (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E)
    {u : D.Erased×Z→X} (hu : Measurable u) :
    Measurable (fun q : D.Erased×Z=>‖M D E ht q.1 q.2.1 (u q)‖^2) := by
  let P := D.Erased×Z
  let R := D.Erased×X
  let r : P→R := fun q=>(q.1,q.2.1)
  let J₂ : R→X→L[ℝ](X→L[ℝ]ℝ) := fun q=>fderiv ℝ (fderiv ℝ (D.heatField t q.1)) q.2
  let N₁ : R→X→L[ℝ]Op := fun q=>fderiv ℝ (N D E q.1) q.2
  have hr : Measurable r := measurable_fst.prodMk measurable_snd.fst
  have hJ₂ : Measurable J₂ := (V0808DirectT4ClockHeatReference.joint_measurable D (t:=t) ht).2.2
  have hN₁ : Measurable N₁ := (root_joint D (t:=t) ht E he).1.measurable
  have hPaid := scalar_form_borel (J₂ ∘ r) (N₁ ∘ r) u (hJ₂.comp hr) (hN₁.comp hr) hu
  have hEq (q : P) : ‖M D E ht q.1 q.2.1 (u q)‖^2=
      (J₂ ∘ r) q (u q) (u q)+∑ i : Fin d,‖((N₁ ∘ r) q (std i)).adjoint (u q)‖^2 := by
    have hJ := V0808DirectT4ClockHeatReference.fixed_side D ht q.1
    exact square_form (D.heatField t q.1) (heat_C2 D ht q.1) hJ.2.1 (N D E q.1) q.2.1 (u q)
  rw [funext hEq]
  exact hPaid

private theorem jet_squares_borel {P : Type*} [MeasurableSpace P]
    (S₁ : P→X→L[ℝ]Op) (hS₁ : Measurable S₁) :
    Measurable (fun q=>∑ j : Fin d,∑ i : Fin d,‖S₁ q (std j) (std i)‖^2) := by
  refine Finset.measurable_sum _ (fun j _=>Finset.measurable_sum _ (fun i _=>?_))
  have hL : Measurable (fun q=>S₁ q (std j)) := app hS₁ measurable_const
  have hX : Measurable (fun q=>S₁ q (std j) (std i)) := app hL measurable_const
  exact hX.norm.pow_const 2

private theorem H_sum_borel {P : Type*} [MeasurableSpace P]
    (M₀ S : P→Op) (S₁ : P→X→L[ℝ]Op) (hS : Measurable S) (hS₁ : Measurable S₁)
    (hM : ∀ u : P→X,Measurable u→Measurable (fun q=>‖M₀ q (u q)‖^2)) :
    Measurable (fun q=>(∑ j : Fin d,‖M₀ q (S q (std j))‖^2)+
      ∑ j : Fin d,∑ i : Fin d,‖S₁ q (std j) (std i)‖^2) :=
  (Finset.measurable_sum _ (fun j _=>hM (fun q=>S q (std j)) (app hS measurable_const))).add
    (jet_squares_borel S₁ hS₁)

private theorem face_field_pullback {P S R : Type*} [MeasurableSpace P]
    [MeasurableSpace S] [MeasurableSpace R] (f : (P×S)×S→R) (hf : Measurable f) :
    Measurable (fun q : P×(S×S)=>f ((q.1,q.2.2),q.2.1)) := by
  let read : P×(S×S)→(P×S)×S := fun q=>((q.1,q.2.2),q.2.1)
  have hr : Measurable read := (measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst
  exact hf.comp hr

set_option maxHeartbeats 1000000 in
private theorem face_selected_fields (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    (E : D.Ambient≃D.Ambient) {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) (he : D.Chart t E)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm) (χ : ℝ→ℝ) (hχ : ∀ p,χ p≤1) :
    Measurable (fun q : D.Erased×Z=>T D E t a v χ (q.1,q.2.2) q.2.1) ∧
      Measurable (fun q : D.Erased×Z=>fderiv ℝ (T D E t a v χ (q.1,q.2.2)) q.2.1) := by
  let P := D.Erased
  let Q := (P×X)×X
  let S₀ : Q→Op := Function.uncurry (T D E t a v χ)
  let S₁ : Q→X→L[ℝ]Op := fun r=>fderiv ℝ (T D E t a v χ r.1) r.2
  have hFields : Measurable S₀ ∧ Measurable S₁ :=
    V0808DirectT4ClockSelectedBorel.actual D hξ hpaths E (t:=t) (a:=a) (v:=v) ht ha hv he hE hEi χ hχ
  have hS₀ : Measurable (fun q : P×Z=>S₀ ((q.1,q.2.2),q.2.1)) :=
    face_field_pullback (P:=P) (S:=X) (R:=Op) S₀ hFields.1
  have hS₁ : Measurable (fun q : P×Z=>S₁ ((q.1,q.2.2),q.2.1)) :=
    face_field_pullback (P:=P) (S:=X) (R:=X→L[ℝ]Op) S₁ hFields.2
  exact ⟨hS₀,hS₁⟩

set_option maxHeartbeats 1250000 in
theorem H_measurable (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    (E : D.Ambient≃D.Ambient) {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) (he : D.Chart t E)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm) (χ : ℝ→ℝ) (hχ : ∀ p,χ p≤1) :
    Measurable (H D E ht a v χ) := by
  let P := D.Erased×Z
  let S : P→Op := fun q=>T D E t a v χ (q.1,q.2.2) q.2.1
  let S₁ : P→X→L[ℝ]Op := fun q=>fderiv ℝ (T D E t a v χ (q.1,q.2.2)) q.2.1
  let M₀ : P→Op := fun q=>M D E ht q.1 q.2.1
  have hFields : Measurable S ∧ Measurable S₁ :=
    face_selected_fields D hξ hpaths E ht ha hv he hE hEi χ hχ
  have hQuad (u : P→X) (hu : Measurable u) : Measurable (fun q=>‖M₀ q (u q)‖^2) :=
    root_scalar_borel D ht E he hu
  exact H_sum_borel M₀ S S₁ hFields.1 hFields.2 hQuad

private theorem root_form_cap (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) :
    ∃ K : ℝ,0≤K ∧ ∀ (b : D.Erased) (x u : X), ‖M D E ht b x u‖^2≤K*‖u‖^2 := by
  obtain ⟨B,hB,hJ⟩ := V0808DirectT4ClockHeatReference.actual D ht
  obtain ⟨K,hK,hN⟩ := (root_joint D ht E he).2
  refine ⟨B+(d:ℝ)*K^2,by positivity,fun b x u=>?_⟩
  let J₂ := fderiv ℝ (fderiv ℝ (D.heatField t b)) x
  let N₁ := fderiv ℝ (N D E b) x
  have hTerm : J₂ u u≤B*‖u‖^2 := by
    have h₁ : ‖J₂ u‖≤B*‖u‖ := (J₂.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right ((hJ b).2.2 x).2 (norm_nonneg u))
    calc
      J₂ u u ≤ ‖J₂ u u‖ := by simpa only [Real.norm_eq_abs] using le_abs_self (J₂ u u)
      _ ≤ ‖J₂ u‖*‖u‖ := (J₂ u).le_opNorm u
      _ ≤ B*‖u‖*‖u‖ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg u)
      _ = _ := by ring
  have hInd (i : Fin d) : ‖(N₁ (std i)).adjoint u‖^2≤K^2*‖u‖^2 := by
    have h₁ : ‖(N₁ (std i)).adjoint‖≤K := by
      rw [adjoint.norm_map]
      exact ((N₁.le_opNorm (std i)).trans (mul_le_mul_of_nonneg_right (hN b x) (norm_nonneg _))).trans_eq
        (by rw [(std (I:=Fin d)).norm_eq_one,mul_one])
    exact (pow_le_pow_left₀ (norm_nonneg _) (((N₁ (std i)).adjoint.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right h₁ (norm_nonneg u))) 2).trans_eq (by ring)
  have hEq : ‖M D E ht b x u‖^2=J₂ u u+∑ i : Fin d,‖(N₁ (std i)).adjoint u‖^2 :=
    square_form (D.heatField t b) (heat_C2 D ht b) (hJ b).2.1 (N D E b) x u
  rw [hEq]
  calc
    _ ≤ B*‖u‖^2+∑ _ : Fin d,K^2*‖u‖^2 := add_le_add hTerm (Finset.sum_le_sum (fun i _=>hInd i))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

private theorem restrict_precision_borel {A S F : Type*} [MeasurableSpace A]
    [MeasurableSpace S] [MeasurableSpace F]
    (f : (ℝ×A)→S→F) (hf : Measurable (Function.uncurry f)) (v : ℝ) :
    Measurable (fun q : A×S=>f (v,q.1) q.2) := by
  let read : A×S→(ℝ×A)×S := fun q=>((v,q.1),q.2)
  have hr : Measurable read := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  exact hf.comp hr

set_option maxHeartbeats 1000000 in
private theorem high_face_square (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hv : 10≤v)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm) (rv : D.Factor E v) :
    let u := fun q : D.Erased×Z=>w D E t q.1 v q.2
    let μ := (D.fullLaw E v).map (face D.spare)
    Measurable u ∧ Integrable (fun q=>‖u q‖^2) μ := by
  intro u μ
  let f : (ℝ×D.Erased)→Z→X := fun q=>w D E t q.2 q.1
  have hf : Measurable (Function.uncurry f) :=
    (V0808DirectT4ClockLowerNativeBorel.first_jets_borel D hξ hpaths E (t:=t) ht he hE hEi).1
  have hu : Measurable u := restrict_precision_borel f hf v
  have hμ : Integrable (fun y=>‖V0808DirectT4ClockHighSpare.field D E t v y‖^2) (D.fullLaw E v) :=
    (V0808DirectT4ClockHighSpare.actual D hξ hpaths ht hv E he hE hEi rv).2
  have hw : Integrable (fun q=>‖u q‖^2) μ :=
    (integrable_map_measure (hu.norm.pow_const 2).aestronglyMeasurable (face_meas D.spare).aemeasurable).2 hμ
  exact ⟨hu,hw⟩

private theorem integrable_of_sq_cap {P : Type*} [MeasurableSpace P]
    {μ : Measure P} (u : P→X) (s : P→ℝ) (hs : Measurable s) (h₀ : ∀ q,0≤s q)
    (hu : Integrable (fun q=>‖u q‖^2) μ) (K : ℝ) (hK : ∀ q,s q≤K*‖u q‖^2) :
    Integrable s μ := by
  refine (hu.const_mul K).mono' hs.aestronglyMeasurable (ae_of_all _ (fun q=>?_))
  rw [Real.norm_of_nonneg (h₀ q)]
  exact hK q

set_option maxHeartbeats 1300000 in
theorem Ew_integrable (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hv : 10≤v)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm) (rv : D.Factor E v) :
    let μ := (D.fullLaw E v).map (face D.spare)
    Measurable (Ew D E ht v) ∧ Integrable (Ew D E ht v) μ := by
  intro μ
  let u := fun q : D.Erased×Z=>w D E t q.1 v q.2
  have hS : Measurable u ∧ Integrable (fun q=>‖u q‖^2) μ :=
    high_face_square D hξ hpaths ht hv E he hE hEi rv
  have hm : Measurable (Ew D E ht v) := root_scalar_borel D ht E he hS.1
  obtain ⟨K,_,hK⟩ := root_form_cap D ht E he
  have hCap (q : D.Erased×Z) : Ew D E ht v q≤K*‖u q‖^2 := hK q.1 q.2.1 (u q)
  exact ⟨hm,integrable_of_sq_cap u (Ew D E ht v) hm (Ew_nonneg D E ht v) hS.2 K hCap⟩

end
end ColdStartV13.V0808DirectT4ClockFaceBills

#assert_standard_axioms ColdStartV13.V0808DirectT4ClockFaceBills.at_carrier
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockFaceBills.H_nonneg
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockFaceBills.Ew_nonneg
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockFaceBills.root_joint
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockFaceBills.H_measurable
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockFaceBills.Ew_integrable
