import ColdStartV13.V0808MixedT4SignedTapeBorel
import ColdStartV13.V0808MixedT4SignedJointGrowth

/-! Absolute qualitative polynomial envelopes for the two Borel raw
payoffs in both the erased and retained variables. These estimates are
used only for Fubini; the signed numerical price is separate. -/
namespace ColdStartV13.V0808MixedT4SignedTapeBounds
open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace BigOperators ContDiff
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.GaussianSobolev (partialD basisDir)
open ColdStartV13.VisitPositionClockMarker (momentumBlock momentumSlot)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808MixedT4SignedNativeIPP (dir)
open ColdStartV13.V0808DirectT4ClockLowerCarrierJets (clean clean_eq clean_carrier)
open private starL from ColdStartV13.VisitActualGramField
open ColdStartV13.V0808MixedT4SignedJointDelta (Dclean)
open ColdStartV13.V0808MixedT4SignedTapeBorel (TapeArg scalarDelta scalarRow diffCore refCore)
open ColdStartV13.V0808MixedT4RawNativeMultiplier (chosen native_contract)
open ColdStartV13.V0808MixedT4NativeQ (w)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "Op" => X→L[ℝ]X
local notation "e" => std (I:=Fin d)

abbrev radius (D : Inputs d) (q : TapeArg D) : ℝ := (1+‖q.1.2‖)*(1+‖q.2‖)

private theorem radius_one (D : Inputs d) (q : TapeArg D) : 1≤radius D q := by
  unfold radius
  nlinarith only [norm_nonneg q.1.2,norm_nonneg q.2,mul_nonneg (norm_nonneg q.1.2) (norm_nonneg q.2)]

def Bound (D : Inputs d) {F : Type*} [Norm F] (g : TapeArg D→F) : Prop :=
  ∃ A : ℝ,0≤A ∧ ∃ n : ℕ,∀ q,10≤q.1.1 → peek D.spare ((0:X),q.1.2)=0 →
    ‖g q‖≤A*(radius D q)^n

theorem const (D : Inputs d) {F : Type*} [SeminormedAddCommGroup F] (y : F) : Bound D (fun _=>y) :=
  ⟨‖y‖,norm_nonneg _,0,fun _ _ _=>by simp⟩

private theorem linear (D : Inputs d) {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E→L[ℝ]F) {g : TapeArg D→E} (hg : Bound D g) : Bound D (fun q=>L (g q)) := by
  obtain ⟨B,hB,n,h⟩ := hg
  refine ⟨‖L‖*B,mul_nonneg (norm_nonneg _) hB,n,fun q hp hb=>?_⟩
  exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (h q hp hb) (norm_nonneg _)).trans_eq (by ring))

private theorem bilinear (D : Inputs d) {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E→L[ℝ]F→L[ℝ]G) {f : TapeArg D→E} {g : TapeArg D→F}
    (hf : Bound D f) (hg : Bound D g) : Bound D (fun q=>L (f q) (g q)) := by
  obtain ⟨A,hA,n,h⟩ := hf
  obtain ⟨B,hB,m,k⟩ := hg
  refine ⟨‖L‖*A*B,by positivity,n+m,fun q hp hb=>?_⟩
  have hR := radius_one D q
  have h₁ := ((L (f q)).le_opNorm (g q)).trans
    (mul_le_mul_of_nonneg_right (L.le_opNorm (f q)) (norm_nonneg _))
  exact (h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left (h q hp hb) (norm_nonneg _))
    (k q hp hb) (norm_nonneg _) (by positivity))).trans_eq (by rw [pow_add]; ring)

private theorem add (D : Inputs d) {E : Type*} [NormedAddCommGroup E] {f g : TapeArg D→E}
    (hf : Bound D f) (hg : Bound D g) : Bound D (fun q=>f q+g q) := by
  obtain ⟨A,hA,n,h⟩ := hf
  obtain ⟨B,hB,m,k⟩ := hg
  refine ⟨A+B,by positivity,n+m,fun q hp hb=>?_⟩
  have h₁ := pow_le_pow_right₀ (radius_one D q) (Nat.le_add_right n m)
  have h₂ := pow_le_pow_right₀ (radius_one D q) (Nat.le_add_left m n)
  exact ((norm_add_le _ _).trans (add_le_add ((h q hp hb).trans
    (mul_le_mul_of_nonneg_left h₁ hA)) ((k q hp hb).trans
    (mul_le_mul_of_nonneg_left h₂ hB)))).trans_eq (by ring)

private theorem neg (D : Inputs d) {E : Type*} [NormedAddCommGroup E] {f : TapeArg D→E}
    (hf : Bound D f) : Bound D (fun q=>-f q) := by
  obtain ⟨B,hB,n,h⟩ := hf
  exact ⟨B,hB,n,fun q hp hb=>by simpa only [norm_neg] using h q hp hb⟩

private theorem sum {I : Type*} (D : Inputs d) {E : Type*} [NormedAddCommGroup E]
    (s : Finset I) (g : I→TapeArg D→E) (hg : ∀ i∈s, Bound D (g i)) :
    Bound D (fun q=>∑ i∈s,g i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const D (0:E)
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact add D (hg i (Finset.mem_insert_self i s))
        (ih (fun j hj=>hg j (Finset.mem_insert_of_mem hj)))

private theorem harmless (D : Inputs d) (q : TapeArg D) : 1+‖q.1.2‖+‖q.2‖ ≤ radius D q := by
  unfold radius
  nlinarith only [mul_nonneg (norm_nonneg q.1.2) (norm_nonneg q.2)]

private theorem N_bounds (D : Inputs d) {E : D.Ambient≃D.Ambient} {t : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E) (i : Fin d) :
    Bound D (fun q=>chosen D E (q.2.1,clean D q.1.2)) ∧
    Bound D (fun q=>fderiv ℝ (fun z : S=>chosen D E (z.1,clean D q.1.2)) q.2 (dir i)) := by
  obtain ⟨hNc,K,hK,hN⟩ := V0808DirectT4ClockRootChosen.actual D ht E he
  have hCap := (native_contract D ht E he).2
  refine ⟨⟨1,zero_le_one,0,fun q _ _=>by simpa only [pow_zero,mul_one] using hCap (q.2.1,clean D q.1.2)⟩,
    ⟨K*‖dir i‖,mul_nonneg hK (norm_nonneg _),0,?_⟩⟩
  intro q _ _
  let F : S→D.Ambient := fun z=>(z.1,clean D q.1.2)
  let L := (fst ℝ X X).prod (0 : S→L[ℝ]D.Erased)
  have hF : HasFDerivAt F L q.2 := (fst ℝ X X).hasFDerivAt.prodMk (hasFDerivAt_const (clean D q.1.2) q.2)
  have h := ((hNc.differentiable (by norm_num) (F q.2)).hasFDerivAt.comp q.2 hF).fderiv
  change ‖fderiv ℝ (chosen D E ∘ F) q.2 (dir i)‖≤_
  rw [h,comp_apply,pow_zero,mul_one]
  have hL : ‖L (dir i)‖≤‖dir i‖ := by
    change ‖((dir i).1,(0:D.Erased))‖≤‖dir i‖
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact _root_.norm_fst_le (dir i)
  exact ((fderiv ℝ (chosen D E) (F q.2)).le_opNorm _).trans
    (mul_le_mul (hN (F q.2)) hL (norm_nonneg _) hK)

private theorem eval_bound (D : Inputs d) {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (y : Y) {g : TapeArg D→(Y→L[ℝ]Z)} (hg : Bound D g) :
    Bound D (fun q=>g q y) := by
  obtain ⟨B,hB,n,h⟩ := hg
  refine ⟨B*‖y‖,mul_nonneg hB (norm_nonneg y),n,fun q hp hb=>?_⟩
  calc
    ‖g q y‖ ≤ ‖g q‖*‖y‖ := (g q).le_opNorm y
    _ ≤ (B*(radius D q)^n)*‖y‖ :=
      mul_le_mul_of_nonneg_right (h q hp hb) (norm_nonneg y)
    _ = (B*‖y‖)*(radius D q)^n := by ring

private theorem Q_bounds (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {E : D.Ambient≃D.Ambient} {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E) (i : Fin d) :
    Bound D (fun q=>momentumBlock (w D E t (clean D q.1.2) q.1.1) q.2) ∧
    Bound D (fun q=>momentumSlot (I:=Fin d)
      (fderiv ℝ (fderiv ℝ (w D E t (clean D q.1.2) q.1.1)) q.2 (dir i))) := by
  obtain ⟨B,hB,n,h⟩ := V0808MixedT4SignedJointGrowth.actual D hξ hpaths ht he
  constructor
  · exact linear D (momentumSlot (I:=Fin d))
      ⟨B,hB,n,fun q hp hb=>by simpa only [clean_eq D q.1.2 hb] using (h q.1.2 hb q.1.1 hp q.2).2.1⟩
  · let g : TapeArg D→(S→L[ℝ](S→L[ℝ]X)) := fun q=>
      fderiv ℝ (fderiv ℝ (w D E t (clean D q.1.2) q.1.1)) q.2
    have hg : Bound D g := by
      refine ⟨B,hB,n,fun q hp hb=>?_⟩
      change ‖fderiv ℝ (fderiv ℝ (w D E t (clean D q.1.2) q.1.1)) q.2‖≤B*(radius D q)^n
      rw [clean_eq D q.1.2 hb]
      exact (h q.1.2 hb q.1.1 hp q.2).2.2
    let gEval : TapeArg D→(S→L[ℝ]X) := fun q=>g q (dir i)
    have hA : Bound D gEval := eval_bound D (Y:=S) (Z:=S→L[ℝ]X) (dir i) (g:=g) hg
    let T : (S→L[ℝ]X)→L[ℝ]Op := momentumSlot (I:=Fin d)
    have hT : Bound D (fun q=>T (gEval q)) :=
      linear D (E:=S→L[ℝ]X) (F:=Op) T (g:=gEval) hA
    exact hT

private theorem adjoint_bound (D : Inputs d) {f : TapeArg D→Op} (hf : Bound D f) :
    Bound D (fun q=>(f q).adjoint) :=
  linear D (starL (E:=X) (F:=X)) hf

private theorem comp_bound (D : Inputs d) {f g : TapeArg D→Op}
    (hf : Bound D f) (hg : Bound D g) : Bound D (fun q=>(f q).comp (g q)) :=
  bilinear D (compL ℝ X X X) hf hg

private theorem row_derivative (L : Op→L[ℝ]ℝ) (M : S→Op) (U : S→X)
    (hM : ContDiff ℝ 1 M) (hU : ContDiff ℝ 2 U) (x u : S) :
    fderiv ℝ (fun z=>L ((M z).adjoint.comp (momentumBlock U z))) x u=
      L (((fderiv ℝ M x u).adjoint).comp (momentumBlock U x)+(M x).adjoint.comp
        (momentumSlot (I:=Fin d) (fderiv ℝ (fderiv ℝ U) x u))) := by
  let adj : Op→L[ℝ]Op := starL (E:=X) (F:=X)
  have hMd := adj.hasFDerivAt.comp x (hM.differentiable_one x).hasFDerivAt
  have hUd := (momentumSlot (I:=Fin d)).hasFDerivAt.comp x
    ((hU.fderiv_right (m:=1) (by norm_num)).differentiable_one x).hasFDerivAt
  have h := (L.hasFDerivAt.comp x (hMd.clm_comp hUd)).fderiv
  change fderiv ℝ (fun z=>L ((M z).adjoint.comp (momentumBlock U z))) x=_ at h
  rw [h]
  let P := ((fderiv ℝ M x u).adjoint).comp (momentumBlock U x)
  let Q := (M x).adjoint.comp (momentumSlot (I:=Fin d) (fderiv ℝ (fderiv ℝ U) x u))
  change L (Q+P)=L (P+Q)
  exact congrArg (fun B : Op=>L B) (add_comm Q P)

/-- The actual scalar row and its differentiated position row grow
uniformly with both the erased array and the low observation. -/
theorem row_bounds (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {E : D.Ambient≃D.Ambient} {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E) (i j : Fin d) :
    Bound D (Function.uncurry (scalarRow D E t i j)) ∧
    Bound D (fun q=>fderiv ℝ (scalarRow D E t i j q.1) q.2 (dir i)) := by
  let L : Op→L[ℝ]ℝ := (innerSL ℝ (e j)).comp (ContinuousLinearMap.apply ℝ X (e i))
  let N := fun q : TapeArg D=>chosen D E (q.2.1,clean D q.1.2)
  let Nd := fun q : TapeArg D=>fderiv ℝ (fun z : S=>chosen D E (z.1,clean D q.1.2)) q.2 (dir i)
  let Q := fun q : TapeArg D=>momentumBlock (w D E t (clean D q.1.2) q.1.1) q.2
  let Qd := fun q : TapeArg D=>momentumSlot (I:=Fin d)
    (fderiv ℝ (fderiv ℝ (w D E t (clean D q.1.2) q.1.1)) q.2 (dir i))
  have hNPair : Bound D N ∧ Bound D Nd := N_bounds D (E:=E) (t:=t) ht he i
  have hQPair : Bound D Q ∧ Bound D Qd := Q_bounds D hξ hpaths (E:=E) (t:=t) ht he i
  have hN : Bound D (fun q=>(N q).adjoint) := adjoint_bound D hNPair.1
  have hNd : Bound D (fun q=>(Nd q).adjoint) := adjoint_bound D hNPair.2
  have hNQ : Bound D (fun q=>(N q).adjoint.comp (Q q)) := comp_bound D hN hQPair.1
  have hNdQ : Bound D (fun q=>(Nd q).adjoint.comp (Q q)) := comp_bound D hNd hQPair.1
  have hNQd : Bound D (fun q=>(N q).adjoint.comp (Qd q)) := comp_bound D hN hQPair.2
  have hValue : Bound D (fun q=>L ((N q).adjoint.comp (Q q))) := linear D L hNQ
  have hValEq : Function.uncurry (scalarRow D E t i j) =
      (fun q=>L ((N q).adjoint.comp (Q q))) := rfl
  refine ⟨hValEq.symm ▸ hValue,?_⟩
  have hDer (q : TapeArg D) : fderiv ℝ (scalarRow D E t i j q.1) q.2 (dir i)=
      L ((Nd q).adjoint.comp (Q q)+(N q).adjoint.comp (Qd q)) := by
    let b := clean D q.1.2
    let M : S→Op := fun z=>chosen D E (z.1,b)
    let U : S→X := w D E t b q.1.1
    have hSide : ContDiff ℝ 2 (fun x : X=>chosen D E (x,b)) :=
      (V0808DirectT4ClockRootChosen.fixed_side D ht E he b).1
    have hM : ContDiff ℝ 1 M := (hSide.of_le (by norm_num)).comp contDiff_fst
    obtain ⟨_,_,_,hs⟩ := V0808DirectT4ClockLowerNativeGrowth.fixed_side D hξ hpaths E ht he
      b (clean_carrier D q.1.2)
    have hU : ContDiff ℝ 2 U := (hs q.1.1).1
    exact row_derivative L M U hM hU q.2 (dir i)
  have hBd : Bound D (fun q=>L ((Nd q).adjoint.comp (Q q)+(N q).adjoint.comp (Qd q))) :=
    linear D L (add D hNdQ hNQd)
  exact (funext hDer).symm ▸ hBd

private theorem delta_bounds (D : Inputs d) {E : D.Ambient≃D.Ambient} {t : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E) (i j : Fin d) :
    Bound D (fun q=>scalarDelta D E t j q.1.2 q.2) ∧
    Bound D (fun q=>fderiv ℝ (scalarDelta D E t j q.1.2) q.2 (dir i)) := by
  obtain ⟨B,hB,h⟩ := V0808MixedT4SignedJointDelta.growth D ht he
  let L : X→L[ℝ]ℝ := innerSL ℝ (e j)
  let g : TapeArg D→X := fun q=>Dclean D E t q.1.2 q.2
  let gD : TapeArg D→(S→L[ℝ]X) := fun q=>fderiv ℝ (Dclean D E t q.1.2) q.2
  have hSame (b : D.Erased) (hb : peek D.spare ((0:X),b)=0) :
      Dclean D E t b=V0808MixedT4SignedDeltaJet.along D E t b := by
    change V0808MixedT4SignedDeltaJet.along D E t (clean D b)=_
    rw [clean_eq D b hb]
  have hg : Bound D g := by
    refine ⟨B,hB,1,fun q _ hb=>?_⟩
    change ‖Dclean D E t q.1.2 q.2‖≤B*(radius D q)^1
    rw [hSame q.1.2 hb,pow_one]
    exact (h q.1.2 hb q.2).1.trans (mul_le_mul_of_nonneg_left (harmless D q) hB)
  have hgD : Bound D gD := by
    refine ⟨B,hB,0,fun q _ hb=>?_⟩
    change ‖fderiv ℝ (Dclean D E t q.1.2) q.2‖≤B*(radius D q)^0
    rw [hSame q.1.2 hb,pow_zero,mul_one]
    exact (h q.1.2 hb q.2).2
  refine ⟨linear D L hg,?_⟩
  have hd (q : TapeArg D) : fderiv ℝ (scalarDelta D E t j q.1.2) q.2 (dir i)=
      L (gD q (dir i)) := by
    have hS : ContDiff ℝ 1 (Dclean D E t q.1.2) :=
      (V0808MixedT4SignedDeltaJet.actual D ht E he (clean D q.1.2) (clean_carrier D q.1.2)).1
    have heq := (L.hasFDerivAt.comp q.2 (hS.differentiable_one q.2).hasFDerivAt).fderiv
    change fderiv ℝ (scalarDelta D E t j q.1.2) q.2=_ at heq
    rw [heq]
    rfl
  let A : (S→L[ℝ]X)→L[ℝ]ℝ := L.comp (ContinuousLinearMap.apply ℝ X (dir i))
  rw [funext hd]
  exact linear D A hgD

private theorem heat_bound (D : Inputs d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (i : Fin d) :
    Bound D (fun q=>partialD i (D.heatField t (clean D q.1.2)) q.2.1) := by
  obtain ⟨B,hB,hJ⟩ := V0808DirectT4ClockHeatReference.actual D ht
  let g : TapeArg D→(X→L[ℝ]ℝ) := fun q=>fderiv ℝ (D.heatField t (clean D q.1.2)) q.2.1
  have hg : Bound D g := by
    refine ⟨B,hB,1,fun q _ hb=>?_⟩
    change ‖fderiv ℝ (D.heatField t (clean D q.1.2)) q.2.1‖≤B*(radius D q)^1
    rw [pow_one,clean_eq D q.1.2 hb]
    have hPos : 1+‖q.1.2‖+‖q.2.1‖≤1+‖q.1.2‖+‖q.2‖ :=
      add_le_add le_rfl (_root_.norm_fst_le q.2)
    have hRad : 1+‖q.1.2‖+‖q.2.1‖≤radius D q := hPos.trans (harmless D q)
    exact ((hJ q.1.2).2.2 q.2.1).1.trans (mul_le_mul_of_nonneg_left hRad hB)
  exact linear D (ContinuousLinearMap.apply ℝ ℝ (basisDir i)) hg

/-- One fixed polynomial envelope applies on the whole actual time tape
and will be integrated against the native Gaussian moment. -/
theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {E : D.Ambient≃D.Ambient} {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (he : D.Chart t E) :
    Bound D (diffCore D E t) ∧ Bound D (refCore D E t) := by
  constructor
  · apply sum D _ _ (fun j _=>sum D _ _ (fun i _=>?_))
    exact bilinear D (ContinuousLinearMap.mul ℝ ℝ) (delta_bounds D ht he i j).2
      (row_bounds D hξ hpaths ht he i j).1
  · apply sum D _ _ (fun j _=>sum D _ _ (fun i _=>?_))
    have hR := row_bounds D hξ hpaths ht he i j
    exact bilinear D (ContinuousLinearMap.mul ℝ ℝ) (delta_bounds D ht he i j).1
      (add D (bilinear D (ContinuousLinearMap.mul ℝ ℝ) (heat_bound D ht i) hR.1) (neg D hR.2))

end
end ColdStartV13.V0808MixedT4SignedTapeBounds
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedTapeBounds.row_bounds
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedTapeBounds.actual
