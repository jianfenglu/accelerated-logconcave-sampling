import ColdStartV13.PhysicalHorizontalInverse
import ColdStartV13.GainAxisFirstVariation
import ColdStartV13.HorizontalGainSymbols

/-! The pure horizontal (zero-angle) chart: the true normalized
center inverse column and its variation use the same posterior Hessian
as the Gaussian inverse column. This is the exact scalar specialization
needed before repeated pure-v differentiation. -/
namespace ColdStartV13.PhysicalHorizontalCenter
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GainSkewScalar ColdStartV13.GainSkewRegularity
open ColdStartV13.GainForwardClock ColdStartV13.GainActualForwardClock
open ColdStartV13.GainAxisFirstVariation ColdStartV13.PhysicalHorizontalInverse
open ColdStartV13.GainClockInverseVariation ColdStartV13.HorizontalGainSymbols
open scoped NNReal

noncomputable section
variable {ι : Type*} [Fintype ι]
local notation "W" => V ι
local notation "X" => W×W

set_option maxHeartbeats 1500000 in
theorem actual_axis_full_inverse_columns {U : W→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (A : X→ℝ→W)
    (hA : ∀ p,A p 0=p.2 ∧ ∀ t∈Icc 0 s,HasDerivWithinAt (A p)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r p.1 t (A p t))
      (Icc 0 s) t)
    (x w : W) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let H := fun t => fderiv ℝ (f (r*Real.sqrt (1-t^2))) (x+(r*t) • A (x,w) t)
    let J := fun t => (fderiv ℝ (fun q => A (x,q) t) w).inverse
    let S := fun t => fderiv ℝ (fun q => A (q,w) t) x
    let M := fun t => (-r) • ((J t).comp (S t))
    let q := (r⁻¹ • x,w)
    let Y := fun t (p : X) => (p.1,A (r • p.1,p.2) t)
    let Q := fun t (p : X) => f (r*Real.sqrt (1-t^2)) ((r • (Y t p).1)+(r*t) • (Y t p).2)
    M 0=0 ∧
    ∀ t∈Icc 0 s,
      (fderiv ℝ (Y t) q).IsInvertible ∧
      (∀ p : X, (fderiv ℝ (Y t) q).inverse p=(p.1,M t p.1+J t p.2)) ∧
      ((fderiv ℝ (Q t) q).comp ((fderiv ℝ (Y t) q).inverse.comp (inl ℝ W W)))=r • H t ∧
      HasDerivWithinAt M (r^2 • ((J t).comp (H t))) (Icc 0 s) t ∧
      ‖r^2 • ((J t).comp (H t))‖≤a*r^2*Real.exp (a*r^2*s) := by
  intro F f H J S M q Y Q
  let aN : ℝ≥0 := ⟨a,ha.le⟩
  have hK (u : ℝ) (hu : 0<u) (hur : u≤r) : LipschitzWith aN (f u) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode u hu (hur.trans hr1)
  have hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ)×ˢ(Set.univ:Set W)) :=
    actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1
  have hp (t : ℝ) (ht : t∈Icc 0 s) : 0<r*Real.sqrt (1-t^2) ∧ r*Real.sqrt (1-t^2)≤r := by
    have h : 0<1-t^2 := by
      nlinarith [mul_pos (sub_pos.mpr (ht.2.trans_lt hs1)) (show 0<1+t by linarith [ht.1])]
    exact ⟨mul_pos hr (Real.sqrt_pos.mpr h),
      mul_le_of_le_one_right hr.le (Real.sqrt_le_one.mpr (by nlinarith))⟩
  have hM₀ : M 0=0 := by
    have hS₀ : S 0=0 := by
      change fderiv ℝ (fun u=>A (u,w) 0) x=0
      rw [show (fun u=>A (u,w) 0)=(fun _ : W=>w) from funext (fun u=>(hA (u,w)).1)]
      simp
    change (-r) • ((J 0).comp (S 0))=0
    rw [hS₀,comp_zero]
    apply ContinuousLinearMap.ext
    intro u
    change (-r) • (0:W)=0
    exact smul_zero _
  obtain ⟨B,hB,hBC,_,hBφ⟩ := v13_scalar_skew_is_c1 hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
  have hAB (t : ℝ) (ht : t∈Icc 0 s) (p : X) : A p t=B p t :=
    axis_paths_agree A B f hr hs hs1 aN hK hA hB p t ht
  obtain ⟨_,hJ⟩ := actual_axis_inverse_gain_jet hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 A hA x w
  have hqx : r • q.1=x := by
    change r • (r⁻¹ • x)=x
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  refine ⟨hM₀,fun t ht=>?_⟩
  let h := r*Real.sqrt (1-t^2)
  obtain ⟨φ,hφB,hφC,hφI,_⟩ := hBφ t ht x
  have hφ (u : W) : φ u=A (x,u) t := (hφB u).trans (hAB t ht (x,u)).symm
  obtain ⟨hJφ,hJN,hJd,_⟩ := hJ t ht
  have hJφ' : J t=fderiv ℝ φ.symm (φ w) := hJφ φ hφ
  let T := fderiv ℝ (fun u=>A (x,u) t) w
  have hTφ : fderiv ℝ φ w=T := by rw [show (⇑φ : W→W)=(fun u=>A (x,u) t) from funext hφ]
  obtain ⟨hJT,hTJ⟩ := equiv_fderiv_inverse_pair φ w
    (hφC.differentiable (by norm_num) w) (hφI.differentiable (by norm_num) (φ w))
  rw [hTφ,← hJφ'] at hJT hTJ
  have hJT' (u : W) : J t (T u)=u := congrArg (fun M : W→L[ℝ]W=>M u) hJT
  have hTJ' (u : W) : T (J t u)=u := congrArg (fun M : W→L[ℝ]W=>M u) hTJ
  have hAact : ContDiff ℝ 2 (fun p : X=>A p t) := by
    rw [funext (hAB t ht)]
    exact hBC t ht
  let D₀ := fderiv ℝ (fun p : X=>A p t) (x,w)
  have hBase : HasFDerivAt (fun p : X=>A p t) D₀ (x,w) :=
    (hAact.differentiable (by norm_num) _).hasFDerivAt
  have hS₀ : S t=D₀.comp (inl ℝ W W) := by
    have hh := hBase.comp x (hasFDerivAt_prodMk_left (𝕜:=ℝ) x w)
    exact hh.fderiv
  have hT₀ : T=D₀.comp (inr ℝ W W) :=
    (hBase.comp w (hasFDerivAt_prodMk_right (𝕜:=ℝ) x w)).fderiv
  have hD₀ (u v : W) : D₀ (u,v)=S t u+T v := by
    rw [hS₀,hT₀]
    simpa only [Prod.mk_add_mk,add_zero,zero_add,comp_apply,inl_apply,inr_apply] using
      D₀.map_add (u,0) (0,v)
  let P := fst ℝ W W
  let W₁ := snd ℝ W W
  let D := P.prod (((r • S t).comp P)+T.comp W₁)
  let I := P.prod (((M t).comp P)+(J t).comp W₁)
  have hD (u v : W) : D (u,v)=(u,r • S t u+T v) := rfl
  have hI (u v : W) : I (u,v)=(u,M t u+J t v) := rfl
  have hD' : HasFDerivAt (Y t) D q := by
    let P₁ := (r • P).prod W₁
    have hq : P₁ q=(x,w) := Prod.ext hqx rfl
    have hBase' : HasFDerivAt (fun p : X=>A p t) D₀ (P₁ q) := hq ▸ hBase
    have hd := P.hasFDerivAt.prodMk (hBase'.comp q P₁.hasFDerivAt)
    refine hd.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro u
    rcases u with ⟨u,v⟩
    change (u,D₀ (r • u,v))=D (u,v)
    rw [hD₀,hD,map_smul]
  have hDI : D.comp I=ContinuousLinearMap.id ℝ X := by
    apply ContinuousLinearMap.ext
    rintro ⟨u,v⟩
    change D (I (u,v))=(u,v)
    rw [hI,hD]
    congr 1
    change r • S t u+T ((-r) • J t (S t u)+J t v)=v
    simp only [map_add,map_smul,hTJ']
    module
  have hID : I.comp D=ContinuousLinearMap.id ℝ X := by
    apply ContinuousLinearMap.ext
    rintro ⟨u,v⟩
    change I (D (u,v))=(u,v)
    rw [hD,hI]
    congr 1
    change (-r) • J t (S t u)+J t (r • S t u+T v)=v
    simp only [map_add,map_smul,hJT']
    module
  let unit : (X→L[ℝ]X)ˣ := ⟨D,I,hDI,hID⟩
  have hInv : (fderiv ℝ (Y t) q).IsInvertible := by
    rw [hD'.fderiv]
    exact ⟨(ContinuousLinearEquiv.unitsEquiv ℝ X) unit,rfl⟩
  have hInvI : (fderiv ℝ (Y t) q).inverse=I := by
    rw [hD'.fderiv,← ringInverse_eq_inverse]
    exact Ring.inverse_unit unit
  have hPos := (hp t ht).1
  have hSmooth : DifferentiableAt ℝ (f h) ((r • (Y t q).1)+(r*t) • (Y t q).2) := by
    let y := (r • (Y t q).1)+(r*t) • (Y t q).2
    have hy : (h,y)∈Ioi (0:ℝ)×ˢ(Set.univ:Set W) := ⟨hPos,mem_univ _⟩
    have hc := ((hf (h,y) hy).contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hy)).differentiableAt one_ne_zero
    exact hc.comp y (hasFDerivAt_prodMk_right (𝕜:=ℝ) h y).differentiableAt
  have hHQ : ((fderiv ℝ (Q t) q).comp ((fderiv ℝ (Y t) q).inverse.comp (inl ℝ W W)))=r • H t := by
    have h' := force_center_block (Y t) (f h) r t q hD'.differentiableAt hInv hSmooth
    have hy : (r • (Y t q).1)+(r*t) • (Y t q).2=x+(r*t) • A (x,w) t := by
      change r • q.1+(r*t) • A (r • q.1,w) t=_
      rw [hqx]
    simpa only [hy] using h'
  have hAd (u : ℝ) (hu : u∈Icc 0 s) (x w : W) :
      HasDerivWithinAt (fun q=>A (x,w) q)
        (-r • f (r*Real.sqrt (1-u^2)) (x+(r*u) • A (x,w) u)) (Icc 0 s) u :=
    (hA (x,w)).2 u hu
  have hSd : HasDerivWithinAt S
      (-r • (H t).comp (ContinuousLinearMap.id ℝ W+(r*t) • S t)) (Icc 0 s) t :=
    axis_center_derivative_hasDerivWithinAt hr hs hs1 f hf aN
      (fun u hu=>hK _ (hp u hu).1 (hp u hu).2) (fun u x w=>A (x,w) u)
      (fun x w=>(hA (x,w)).1) hAd x w t ht
  have hMd : HasDerivWithinAt M (r^2 • ((J t).comp (H t))) (Icc 0 s) t := by
    have hd := ((hJd.clm_comp hSd).const_smul (-r))
    change HasDerivWithinAt M _ (Icc 0 s) t at hd
    refine hd.congr_deriv ?_
    apply ContinuousLinearMap.ext
    intro u
    change (-r) • ((r^2*t) • (J t) (H t (S t u)) +
      (J t) ((-r) • ((H t) (u+(r*t) • S t u)))) = r^2 • ((J t) (H t u))
    simp only [map_smul,map_add]
    module
  have hHN : ‖H t‖≤a := norm_fderiv_le_of_lipschitz ℝ (hK _ (hp t ht).1 (hp t ht).2)
  refine ⟨hInv,fun p=>?_,hHQ,hMd,?_⟩
  · rw [hInvI]
    exact hI p.1 p.2
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ r^2*(‖J t‖*‖H t‖) := mul_le_mul_of_nonneg_left ((J t).opNorm_comp_le _) (sq_nonneg _)
    _ ≤ r^2*(Real.exp (a*r^2*s)*a) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hJN hHN (norm_nonneg _) (by positivity)) (sq_nonneg _)
    _ = a*r^2*Real.exp (a*r^2*s) := by ring

end
end ColdStartV13.PhysicalHorizontalCenter

#print axioms ColdStartV13.PhysicalHorizontalCenter.actual_axis_full_inverse_columns
