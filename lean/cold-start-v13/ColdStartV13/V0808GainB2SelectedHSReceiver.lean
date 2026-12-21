import ColdStartV13.V0808GainB2SelectedScheduledRead
import ColdStartV13.VisitGramGeometry

/-! Exact radius-paid ambient Frobenius transport of the selected native
test. Reinsertion is isometric for the squared Euclidean Frobenius
energy. The untouched output rows are zero, not bounded by a global
operator norm times their count. -/
namespace ColdStartV13.V0808GainB2SelectedHSReceiver
open ContinuousLinearMap InnerProductSpace MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeChronologicalBridge
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackArrayRows ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.VisitStackPhysicalJetField ColdStartV13.VisitStackRawObservedEquation
open ColdStartV13.VisitStackProgramRegularity (observedArray)
open ColdStartV13.VisitPhysicalDiagonalMark ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitTraceExtension ColdStartV13.VisitActualTraceSlots
open ColdStartV13.VisitStackScalarColumn (colArray)
open ColdStartV13.VisitStackFlatRows (flatten)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.V0808GainB2SelectedScheduledRead (native chart_eq_full native_readout frozen_schedule)
open scoped ContDiff BigOperators
noncomputable section
set_option maxHeartbeats 900000
variable {d m n : ℕ}
local notation "X" => Space d
local notation "A" => Array X n
local notation "S" => State d m
local notation "Y" => ArraySpace m d
local notation "T" => Tape X n

/-- Feed the exact scheduled-read derivative bound to the native
fixed-array curve, with no ambient inverse Lipschitz hypothesis. -/
theorem frozen_slope (R : Radii n) (P : Program X n)
    (r : Slots m n) (hr : r.rows.Nodup) (e : T≃T)
    (he : ∀v,e v=VisitStackScaledPath.chart P v)
    (Eₚ : X×A≃X×A)
    (hScaled : ∀z,(Eₚ z).1=z.1 ∧ (Eₚ z).2=observedArray (scaled R P) z)
    (hInv : Differentiable ℝ Eₚ.symm) (a' : Y) (x : X)
    (hD : ‖fderiv ℝ (fun z : X×A=>readInputs (scaled R P) z.1 (Eₚ.symm z).2 z.2)
        (x,forward R (selectArray r a'))‖≤4*(2+2*(n:ℝ))) :
    let C := VisitNativeTraceReinsertion.chart r hr e
    let α := fun x : X=>selectArray r (C.symm (x,a')).2
    ‖fderiv ℝ (fun x : X=>nativeRead R P (x,α x)) x‖≤4*(2+2*(n:ℝ)) := by
  intro C α
  let G := fun z : X×A=>readInputs (scaled R P) z.1 (Eₚ.symm z).2 z.2
  let b' := forward R (selectArray r a')
  let F := fun x : X=>(x,b')
  have hG : Differentiable ℝ G := by
    let K := scaled R P
    have heq : G=(fun z : X×A=>Lx K z.1+La K (Eₚ.symm z).2+Lb K z.2) :=
      funext (fun z=>routed_exact K z.1 (Eₚ.symm z).2 z.2)
    rw [heq]
    exact (((Lx K).differentiable.comp differentiable_fst).add
      ((La K).differentiable.comp (differentiable_snd.comp hInv))).add
      ((Lb K).differentiable.comp differentiable_snd)
  have hF : HasFDerivAt F (ContinuousLinearMap.inl ℝ X A) x :=
    hasFDerivAt_prodMk_left x b'
  have hN := frozen_schedule R P r hr e he Eₚ hScaled a'
  change (fun x : X=>nativeRead R P (x,α x))=G ∘ F at hN
  rw [hN,((hG (F x)).hasFDerivAt.comp x hF).fderiv]
  have hp : ‖ContinuousLinearMap.inl ℝ X A‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    change ‖(y,(0:A))‖≤1*‖y‖
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),one_mul]
  calc
    _ ≤ ‖fderiv ℝ G (F x)‖*‖ContinuousLinearMap.inl ℝ X A‖ := opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ G (F x)‖ := mul_le_of_le_one_right (norm_nonneg _) hp
    _ ≤ _ := hD

/-- Radius on each active output slot is the actual chronological
radius; no conditions are needed off this support except invertibility
to state the ambient scale. -/
theorem scale_fill (r : Slots m n) (hr : r.rows.Nodup) (R : Radii n)
    (rad : Fin m→ℝ) (hRad : ∀j,rad j≠0)
    (hMatch : ∀i,rad (label r i)=relativeRadius R i) (u : A) :
    scale rad hRad (fillArray r u)=fillArray r (forward R u) := by
  apply PiLp.ext
  rintro ⟨j,k⟩
  change readBlock j (scale rad hRad (fillArray r u)) k=readBlock j (fillArray r (forward R u)) k
  rw [scaled_read]
  by_cases hj : j∈r.rows
  · obtain ⟨i,rfl⟩ := rows_label r j hj
    rw [fill_capture r hr,fill_capture r hr,hMatch,read_forward]
  · rw [fill_off r _ j hj,fill_off r _ j hj,smul_zero]

/-- Scalar column restriction has no dimension-factor loss. -/
theorem column_square (r : Slots m n) (b : Fin m→ℝ) :
    ‖fromRows (fun i=>b (label r i))‖^2≤∑k,(b k)^2 := by
  have h₀ : 0≤∑ k,(b k)^2 := Finset.sum_nonneg (fun k _=>sq_nonneg (b k))
  have hM : ‖fromRows (fun i=>b (label r i))‖≤Real.sqrt (∑ k,(b k)^2) := by
    apply max_le_all_rows
    intro i
    rw [read_fromRows,Real.norm_eq_abs]
    apply (Real.le_sqrt (abs_nonneg _) h₀).2
    rw [sq_abs]
    exact Finset.single_le_sum (fun k _=>sq_nonneg (b k)) (Finset.mem_univ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hM 2).trans_eq (Real.sq_sqrt h₀)

private theorem freeze_in (r : Slots m n) (hr : r.rows.Nodup) (e : T≃T)
    (P : Program X n) (he : ∀y,e y=VisitStackScaledPath.chart P y) (u : X) (a' : Y) :
    ((VisitNativeTraceReinsertion.chart r hr e).symm (u,a')).1=u := by
  let c := native e
  let y := (VisitNativeTraceReinsertion.chart r hr e).symm (u,a')
  have h := select_full_inverse r hr c (u,a')
  rw [←chart_eq_full r hr e] at h
  change selectPair r y=c.symm (selectPair r (u,a')) at h
  rw [select_pair r u a'] at h
  have hL : selectPair r y=(y.1,selectArray r y.2) := select_pair r y.1 y.2
  have hp := congrArg Prod.fst (hL.symm.trans h)
  change y.1=(c.symm (u,selectArray r a')).1 at hp
  have hc (v : X×A) : (c v).1=v.1 := by
    have heq : c v=(v.1,observedArray P v) := native_readout P e he v.1 v.2
    rw [heq]
  have h' := hc (c.symm (u,selectArray r a'))
  rw [Equiv.apply_symm_apply] at h'
  exact hp.trans h'.symm

/-- Exact equality, not merely a row upper bound, between the
full physical scaled HS and its embedded chronological basis sum. -/
theorem native_HS {I : Type*} [Fintype I] (ε : OrthonormalBasis I ℝ X)
    (R : Radii n) (P : Program X n) (hP : VisitStackProgramRegularity.smooth 2 P)
    (r : Slots m n) (hr : r.rows.Nodup) (e : T≃T)
    (he : ∀v,e v=VisitStackScaledPath.chart P v) (hE : ContDiff ℝ 3 e) (hI : ContDiff ℝ 3 e.symm)
    (rad : Fin m→ℝ) (hRad : ∀j,rad j≠0) (hMatch : ∀i,rad (label r i)=relativeRadius R i)
    (a' : Y) (b : Fin m→ℝ) (x z : X) :
    let C := VisitNativeTraceReinsertion.chart r hr e
    let α := fun u : X=>selectArray r (C.symm (u,a')).2
    let v := fromRows (fun i=>b (label r i))
    let G := fun u : X=>liftField P (colArray v z) (u,α u)
    let W := fun u : X=>dArray C (C.symm (u,a')) (lift b z)-lift b z
    hsSq ε (fderiv ℝ (fun u=>scale rad hRad (W u)) x)=
      hsSq ε ((flatten (d:=d)).comp ((forward R).comp (fderiv ℝ G x))) := by
  intro C α v G W
  let c := native e
  have hcEq (y : X×A) : c y=(y.1,observedArray P y) := native_readout P e he y.1 y.2
  have hc (y : X×A) : (c y).1=y.1 := by rw [hcEq y]
  have hcd : Differentiable ℝ c := by
    let t := tapeIso (E:=X) n
    change Differentiable ℝ (⇑t.symm ∘ (⇑e ∘ ⇑t))
    exact t.symm.differentiable.comp ((hE.differentiable (by norm_num)).comp t.differentiable)
  have hJ := parallelChart_jets r.pack r.fill (pack_fill r hr) e hE hI
  have hC : ContDiff ℝ 3 C := hJ.1
  have hCi : ContDiff ℝ 3 C.symm := hJ.2
  have hCF : C=fullFor r hr c := chart_eq_full r hr e
  have hAC : Differentiable ℝ (fullFor r hr c) := hCF ▸ hC.differentiable (by norm_num)
  have hA : Differentiable ℝ α :=
    (selectArray r).differentiable.comp (differentiable_snd.comp
      ((hCi.differentiable (by norm_num)).comp (differentiable_id.prodMk (differentiable_const a'))))
  have hG : DifferentiableAt ℝ G x := by
    let input : X→X×A := fun u=>(u,α u)
    have hArg : DifferentiableAt ℝ input x := differentiableAt_id.prodMk (hA x)
    change DifferentiableAt ℝ (liftField P (colArray v z) ∘ input) x
    exact ((liftField_reg P hP (colArray v z)).differentiable one_ne_zero (input x)).comp x hArg
  let O : A→L[ℝ]Y := (fillArray (d:=d) r).comp (forward R)
  have hv (u : X) : W u=fillArray r (G u) := by
    let y := C.symm (u,a')
    have hy : y.1=u := freeze_in r hr e P he u a'
    have h := full_array_displacement r hr c hc hcd hAC u y.2 z b
    have hF : (fun t=>(c (u,t)).2)=fun t=>observedArray P (u,t) := by
      funext t
      rw [hcEq (u,t)]
    rw [hF] at h
    change dArray C y (lift b z)-lift b z=fillArray r (G u)
    rw [hCF,show y=(u,y.2) from Prod.ext hy rfl]
    exact h
  have hw : (fun u=>scale rad hRad (W u))=O ∘ G := by
    funext u
    change scale rad hRad (W u)=fillArray r (forward R (G u))
    rw [hv,scale_fill r hr R rad hRad hMatch]
  rw [hw,(O.hasFDerivAt.comp x hG.hasFDerivAt).fderiv]
  unfold hsSq
  apply Finset.sum_congr rfl
  intro i _
  exact fill_energy r hr (forward R (fderiv ℝ G x (ε i)))

/-- Plug the historical native tested-HS theorem at the true frozen
query. This result is expressed on the literal ambient selected
chart and uses the exact bound from scheduled_read. -/
theorem receive {I : Type*} [Fintype I] (ε : OrthonormalBasis I ℝ X)
    (R : Radii n) (P : Program X n) (hP : VisitStackProgramRegularity.smooth 2 P)
    (r : Slots m n) (hr : r.rows.Nodup) (e : T≃T)
    (he : ∀v,e v=VisitStackScaledPath.chart P v) (hE : ContDiff ℝ 3 e) (hI : ContDiff ℝ 3 e.symm)
    (rad : Fin m→ℝ) (hRad : ∀j,rad j≠0) (hMatch : ∀i,rad (label r i)=relativeRadius R i)
    (Eₚ : X×A≃X×A)
    (hScaled : ∀y,(Eₚ y).1=y.1 ∧ (Eₚ y).2=observedArray (scaled R P) y)
    (hInv : Differentiable ℝ Eₚ.symm) (a' : Y) (b : Fin m→ℝ) (x z : X)
    (hD : ‖fderiv ℝ (fun y : X×A=>readInputs (scaled R P) y.1 (Eₚ.symm y).2 y.2)
        (x,forward R (selectArray r a'))‖≤4*(2+2*(n:ℝ)))
    {B : ℝ} (hB : 0≤B) (H : Reads X n→X→ℝ) :
    let C := VisitNativeTraceReinsertion.chart r hr e
    let α := fun u : X=>selectArray r (C.symm (u,a')).2
    let v := fromRows (fun i=>b (label r i))
    let ρ := fun u : X=>nativeRead R P (u,α u)
    let G := fun u : X=>liftField P (colArray v z) (u,α u)
    let W := fun u : X=>dArray C (C.symm (u,a')) (lift b z)-lift b z
    0≤H (ρ x) z →
    hsSq ε ((flatten (d:=d)).comp ((forward R).comp (fderiv ℝ G x)))≤
      B*‖fderiv ℝ ρ x‖^2*‖v‖^2*H (ρ x) z →
    hsSq ε (fderiv ℝ (fun u=>scale rad hRad (W u)) x)≤
      B*(4*(2+2*(n:ℝ)))^2*(∑i,(b i)^2)*H (ρ x) z := by
  intro C α v ρ G W hH hNative
  have h := native_HS ε R P hP r hr e he hE hI rad hRad hMatch a' b x z
  have hρ := frozen_slope R P r hr e he Eₚ hScaled hInv a' x hD
  change ‖fderiv ℝ ρ x‖≤4*(2+2*(n:ℝ)) at hρ
  have hv : ‖v‖^2≤∑ i,(b i)^2 := column_square r b
  rw [h]
  apply hNative.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hρ 2) hB) hv
      (sq_nonneg _) (by positivity)) hH

#print axioms frozen_slope
#assert_standard_axioms ColdStartV13.V0808GainB2SelectedHSReceiver.frozen_slope
#print axioms native_HS
#print axioms receive
#assert_standard_axioms ColdStartV13.V0808GainB2SelectedHSReceiver.native_HS
#assert_standard_axioms ColdStartV13.V0808GainB2SelectedHSReceiver.receive
end
end ColdStartV13.V0808GainB2SelectedHSReceiver
