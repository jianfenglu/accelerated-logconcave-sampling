import ColdStartV13.V0808DirectT4ClockLowerRead
import ColdStartV13.VisitActualBlockThirdPrice

/-! Third derivative price of the same fitted chart, not a different
inverse. Differentiate E∘E⁻¹=id three times and apply its true inverse
first derivative, using the existing forward cubic cap. -/
namespace ColdStartV13.V0808DirectT4ClockInverseThird
open Set ContinuousLinearMap
open scoped NNReal ContDiff
open ColdStartV13.VisitFreshRootHigher (Price)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.VisitStackThirdCalculus (PricedThird)
open ColdStartV13.VisitFreshThirdCalculus (second_norm third_norm third_linear_zero third_chain)
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitSparePhysical (basis)
open ColdStartV13.VisitFullArrayChart (replaceRow)
open ColdStartV13.VisitRootMomentumInverse (actual_initial_momentum_diffeomorphism_three_third_price initialMomentumAt)
open ColdStartV13.ClockScheduledHstarPrice (Data)
noncomputable section

private theorem double_opNorm {Y U V : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : Y→L[ℝ]U→L[ℝ]V) (x : Y) (y : U) :
    ‖L x y‖≤‖L‖*‖x‖*‖y‖ :=
  ((L x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (L.le_opNorm x) (norm_nonneg y))

private theorem inverse_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Y≃Y) (hf : PricedThird f) (hg : ContDiff ℝ 3 f.symm)
    (hPrice : Priced f.symm) : PricedThird f.symm := by
  obtain ⟨D,M,hF⟩ := hf.price
  obtain ⟨P,Q,hG⟩ := hPrice
  obtain ⟨N,hN⟩ := hf.bound
  let C : NNReal := P * (N*P^3+3*M*P*Q)
  refine ⟨hg,⟨P,Q,hG⟩,C,fun y=>?_⟩
  rw [←third_norm]
  let g : Y→Y := f.symm
  let A := fderiv ℝ f (g y)
  let B := fderiv ℝ (fderiv ℝ f) (g y)
  let F := fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (g y)
  let X := fderiv ℝ g y
  let V := fderiv ℝ (fderiv ℝ g) y
  let Z := fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y
  have hX : ‖X‖≤(P:ℝ) := (hG.diff y).hasFDerivAt.le_of_lipschitz hG.lip
  have hV : ‖V‖≤(Q:ℝ) :=
    (((hg.fderiv_right (m:=1) (by norm_num)).differentiable_one y).hasFDerivAt.le_of_lipschitz hG.dlip)
  have hB : ‖B‖≤(M:ℝ) :=
    (((hf.smooth.fderiv_right (m:=1) (by norm_num)).differentiable_one (g y)).hasFDerivAt.le_of_lipschitz hF.dlip)
  have hF₃ : ‖F‖≤(N:ℝ) := by dsimp [F]; rw [third_norm]; exact hN _
  have hI : X.comp A=ContinuousLinearMap.id ℝ Y := by
    have hD := ((hG.diff (f (g y))).hasFDerivAt.comp (g y) (hF.diff (g y)).hasFDerivAt).fderiv
    have hId : (⇑f.symm ∘ ⇑f) = (ContinuousLinearMap.id ℝ Y : Y→L[ℝ]Y) :=
      funext (fun u=>f.symm_apply_apply u)
    simpa only [hId,ContinuousLinearMap.fderiv,Function.comp_apply,g,f.apply_symm_apply,A,X] using hD.symm
  have hC₀ : 0≤(C:ℝ) := C.coe_nonneg
  apply Z.opNorm_le_bound hC₀
  intro u
  apply (Z u).opNorm_le_bound (by positivity)
  intro w
  apply (Z u w).opNorm_le_bound (by positivity)
  intro z
  let T₁ := F (X u) (X w) (X z)
  let T₂ := B (V u w) (X z)
  let T₃ := B (X w) (V u z)
  let T₄ := B (X u) (V w z)
  have hId : (⇑f ∘ g) = (ContinuousLinearMap.id ℝ Y : Y→L[ℝ]Y) :=
    funext (fun u=>f.apply_symm_apply u)
  have hChain : fderiv ℝ (fderiv ℝ (fderiv ℝ (⇑f ∘ g))) y u w z=
      T₁+T₂+T₃+T₄+A (Z u w z) := third_chain hf.smooth hg y u w z
  have hZero : fderiv ℝ (fderiv ℝ (fderiv ℝ (⇑f ∘ g))) y=0 := by
    have hFirst : fderiv ℝ (⇑(ContinuousLinearMap.id ℝ Y))=
        fun _ : Y=>ContinuousLinearMap.id ℝ Y :=
      funext (fun _=>(ContinuousLinearMap.id ℝ Y).hasFDerivAt.fderiv)
    have hSecond : fderiv ℝ (fun _ : Y=>ContinuousLinearMap.id ℝ Y)=
        fun _ : Y=>(0 : Y→L[ℝ](Y→L[ℝ]Y)) :=
      funext (fun _=>fderiv_const_apply _)
    rw [hId,hFirst,hSecond,fderiv_const_apply]
  rw [hZero] at hChain
  have hSolve : Z u w z=-(X (T₁+T₂+T₃+T₄)) := by
    have he : A (Z u w z)=-(T₁+T₂+T₃+T₄) := by
      change (0:Y)=T₁+T₂+T₃+T₄+A (Z u w z) at hChain
      calc
        _ = (T₁+T₂+T₃+T₄+A (Z u w z))-(T₁+T₂+T₃+T₄) := by abel
        _ = _ := by rw [←hChain,zero_sub]
    have hh := congrArg (fun v=>X v) he
    rwa [map_neg,←ContinuousLinearMap.comp_apply,hI,ContinuousLinearMap.id_apply] at hh
  rw [hSolve,norm_neg]
  have hx (v : Y) : ‖X v‖≤(P:ℝ)*‖v‖ :=
    (X.le_opNorm v).trans (mul_le_mul_of_nonneg_right hX (norm_nonneg v))
  have hv (a b : Y) : ‖V a b‖≤(Q:ℝ)*‖a‖*‖b‖ :=
    (double_opNorm V a b).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV (norm_nonneg a)) (norm_nonneg b))
  have h₁ : ‖T₁‖≤(N:ℝ)*((P:ℝ)*‖u‖)*((P:ℝ)*‖w‖)*((P:ℝ)*‖z‖) := by
    refine ((F (X u) (X w)).le_opNorm (X z)).trans ?_
    have hb₀ : ‖F (X u) (X w)‖≤(N:ℝ)*((P:ℝ)*‖u‖)*((P:ℝ)*‖w‖) :=
      (double_opNorm F (X u) (X w)).trans
        (mul_le_mul (mul_le_mul hF₃ (hx u) (norm_nonneg (X u)) N.coe_nonneg)
          (hx w) (norm_nonneg (X w)) (by positivity))
    exact mul_le_mul hb₀ (hx z) (norm_nonneg (X z)) (by positivity)
  have hBop (a b : Y) {C₁ C₂ : ℝ} (ha : ‖a‖≤C₁) (hb : ‖b‖≤C₂) :
      ‖B a b‖≤(M:ℝ)*C₁*C₂ :=
    (double_opNorm B a b).trans
      (mul_le_mul (mul_le_mul hB ha (norm_nonneg a) M.coe_nonneg) hb (norm_nonneg b)
        (mul_nonneg M.coe_nonneg ((norm_nonneg a).trans ha)))
  have h₂ : ‖T₂‖≤(M:ℝ)*((Q:ℝ)*‖u‖*‖w‖)*((P:ℝ)*‖z‖) :=
    hBop (V u w) (X z) (hv u w) (hx z)
  have h₃ : ‖T₃‖≤(M:ℝ)*((P:ℝ)*‖w‖)*((Q:ℝ)*‖u‖*‖z‖) :=
    hBop (X w) (V u z) (hx w) (hv u z)
  have h₄ : ‖T₄‖≤(M:ℝ)*((P:ℝ)*‖u‖)*((Q:ℝ)*‖w‖*‖z‖) :=
    hBop (X u) (V w z) (hx u) (hv w z)
  have hT : ‖T₁+T₂+T₃+T₄‖≤‖T₁‖+‖T₂‖+‖T₃‖+‖T₄‖ := calc
    _ ≤ ‖T₁+T₂+T₃‖+‖T₄‖ := norm_add_le _ _
    _ ≤ (‖T₁+T₂‖+‖T₃‖)+‖T₄‖ :=
      add_le_add (norm_add_le (T₁+T₂) T₃) le_rfl
    _ ≤ _ := add_le_add (add_le_add (norm_add_le T₁ T₂) le_rfl) le_rfl
  refine (hx _).trans ((mul_le_mul_of_nonneg_left (hT.trans
    (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄)) P.coe_nonneg).trans_eq ?_)
  dsimp [C]
  ring

variable {d m : ℕ}
local notation "X" => Space d
local notation "Y" => State d m

/-- Both jets belong to the literal scheduled root replacement. -/
theorem chart (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (i : Fin m) (E : Y≃Y)
    (he : ∀y,E y=replaceRow (lift (basis i))
      (fun x z=>initialMomentumAt C.frame C.p1 ((2*t,x),z)) y) :
    PricedThird E.symm := by
  let R := lift (d:=d) (basis i)
  obtain ⟨hE,hEi,hPI⟩ := V0808DirectT4ClockLowerRead.chart C ht i E he
  have hA : 90≤C.A := by have := C.hA; omega
  have hv : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  obtain ⟨e,he₀,_,_,_,heP,_⟩ :=
    actual_initial_momentum_diffeomorphism_three_third_price (depth:=0)
      hA C.k16 (show C.k=2^C.s from rfl) C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hv
  let B := (fst ℝ X (ArraySpace m d)).prod (R.adjoint.comp (snd ℝ X (ArraySpace m d)))
  let I := (inr ℝ X (ArraySpace m d)).comp R
  let t₀ := fun z : X×X=>e z.1 z.2
  let T : Y→Y := fun y=>y+I (t₀ (B y)-R.adjoint y.2)
  have hEq : (⇑E:Y→Y)=T := by
    funext y
    rw [he]
    change (y.1,y.2+R (initialMomentumAt C.frame C.p1 ((2*t,y.1),R.adjoint y.2)-R.adjoint y.2))=_
    rw [show initialMomentumAt C.frame C.p1 ((2*t,y.1),R.adjoint y.2)=t₀ (B y)
      from (he₀ y.1 (R.adjoint y.2)).symm]
    apply Prod.ext
    · exact (add_zero y.1).symm
    · rfl
  have hT : PricedThird T := by
    let K : Y→L[ℝ]X := R.adjoint.comp (snd ℝ X (ArraySpace m d))
    have ht₁ := (heP.comp (PricedThird.linear B)).add (PricedThird.linear (-K))
    have h := (PricedThird.linear (ContinuousLinearMap.id ℝ Y)).add ((PricedThird.linear I).comp ht₁)
    have hTF : T=(⇑(ContinuousLinearMap.id ℝ Y))+(⇑I ∘ (t₀ ∘ ⇑B+⇑(-K))) := by
      funext y
      change y+I (t₀ (B y)-R.adjoint y.2)=y+I (t₀ (B y)+(-R.adjoint y.2))
      rw [sub_eq_add_neg]
    rw [hTF]
    exact h
  exact inverse_bound E (hEq.symm ▸ hT) hEi hPI

end
end ColdStartV13.V0808DirectT4ClockInverseThird
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockInverseThird.chart
