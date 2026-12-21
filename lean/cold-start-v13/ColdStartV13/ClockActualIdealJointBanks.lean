import ColdStartV13.ClockActualJointSkew
import ColdStartV13.ClockActualAxisReadout
import ColdStartV13.SmoothGibbsCurvature

namespace ColdStartV13.ClockActualIdealJointBanks

open Set MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.V13PosteriorForce ColdStartV13.GainAxisSharpGeometry
open ColdStartV13.ClockActualAxisWeightedEndpoints (units)
open ColdStartV13.ClockActualAxisWeightedWitness ColdStartV13.ClockActualAxisReadout
open ColdStartV13.ClockFittedAllSlots ColdStartV13.ClockAllSlotMatrixProduct ColdStartV13.GainAxisNativeJacobian
open ColdStartV13.ClockActualJointSkew ColdStartV13.GainActualForwardClock
open scoped ContDiff
open private ColdStartV13.ClockFittedAllSlots.flow_inverse_witness
  ColdStartV13.ClockFittedAllSlots.raw0Equiv ColdStartV13.ClockFittedAllSlots.raw1Equiv
  ColdStartV13.ClockFittedAllSlots.raw2Equiv from ColdStartV13.ClockFittedAllSlots

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι
local notation "J" => V (Option Bool×ι)
local notation "Op" => W→L[ℝ]W

private theorem Bound.unrelabel {I D E : Type} [Fintype I] [Fintype D] [Fintype E]
    (e : D≃E) {M : (D→I)→I→I→ℝ} {H : (I→ℝ)→ℝ} {p t : ℝ}
    (h : Bound (reindex e M) H p t) : Bound M H p t := by
  have hh := ClockAllSlotMatrixProduct.Bound.relabel e.symm h
  have he : reindex e.symm (reindex e M)=M := by
    funext w i j
    simp [reindex,Function.comp_def]
  rwa [he] at hh

omit [DecidableEq ι] in
theorem actualAxisQuadratic_nonneg {U : W→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (S : (W×W)→ℝ→W) (x w : W) (v : ι→ℝ) :
    0≤actualAxisQuadratic (U:=U) a r s S x w v := by
  unfold actualAxisQuadratic
  apply integral_nonneg
  intro t
  dsimp only
  let u := projIcc (0:ℝ) 1 zero_le_one t
  have hR := radius_bounds hr hr1 hs hs1 u
  let y := x+(r*s*(u:ℝ)) • S (x,w) (s*(u:ℝ))
  let V := (WithLp.toLp 2 v : W)
  have hC := ((v13_normalized_posterior_curvature hk ha (hR.1.trans_le hR.2.1) hR.2.2 hsc
    (hU.differentiable one_ne_zero) hLip x₀ hmode).2.1 y V).1
  exact div_nonneg ((by positivity : 0≤a/(κ+a)*‖V‖^2).trans hC) ha.le

def axisPrice (a r s : ℝ) (q : Option Unit) (n : ℕ) : Price :=
  let ρ := Real.sqrt (1-s^2)/2
  let P := (ρ^n)⁻¹*(units q r*(16*a*r^2*s)*((n+1).factorial:ℝ)*8^n)
  (P,P)

private theorem axisPrice_nonneg {a r s : ℝ} (ha : 0≤a) (hr : 0<r) (hs : 0≤s)
    (q : Option Unit) (n : ℕ) : 0≤(axisPrice a r s q n).1 := by
  cases q <;> simp [axisPrice,units] <;> positivity

private def Good (p : Price) : Prop := 0≤p.1 ∧ 0≤p.2

private theorem good_pa {p q : Price} (hp : Good p) (hq : Good q) : Good (pa p q) :=
  ⟨add_nonneg hp.1 hq.1,add_nonneg hp.2 hq.2⟩

private theorem good_pc {p q : Price} (hp : Good p) (hq : Good q) : Good (pc p q) :=
  ⟨mul_nonneg hp.1 hq.1,(mul_nonneg hp.2 hq.1).trans (le_max_left _ _)⟩

private theorem good_jl {e p : Price} (he : Good e) (hp : Good p) : Good (jl e p) :=
  good_pa hp (good_pc he hp)

private theorem good_jr {e p : Price} (he : Good e) (hp : Good p) : Good (jr e p) :=
  good_pa hp (good_pc hp he)

private theorem good_js {e p : Price} (he : Good e) (hp : Good p) : Good (js e p) :=
  good_jr he (good_jl he hp)

private theorem good_j2 {e a1 a2 : Price} (he : Good e) (h1 : Good a1) (h2 : Good a2) : Good (j2 e a1 a2) :=
  good_pa (good_pa (good_pc (good_js he h1) (good_jr he h1))
    (good_pc (good_js he h1) (good_jr he h1))) (good_js he h2)

set_option maxHeartbeats 1000000 in
/-- True ideal signed skew on the same joint ambient as the actual
fitted correction. The exact scalar endpoint map is the one carried
by the actual compact invariant trajectory witness. -/
theorem actual_ideal_joint_banks {U : W→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (hSmall : a*(r*s)^2≤1/8) (S : (W×W)→ℝ→W)
    (hS : ∀ p, S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t)
    (x : W) (z : J) (φ : W≃W) (hφ : ∀ w,φ w=S (x,w) s) (hψ : ContDiff ℝ 3 φ.symm)
    {j : ℝ} (hJop : ‖fderiv ℝ φ.symm (φ (projectBlock (some false) z))‖≤j) :
    let w := projectBlock (some false) z
    let HH := actualAxisQuadratic (U:=U) a r s S x w
    let HJ := fun v : Option Bool×ι→ℝ=> HH (fun k=>v (some false,k)) + HH (fun k=>v (some true,k))
    let A₀ : W×W→W := fun p=>S p s
    let M : W→Op := fun y=>-((fderiv ℝ φ.symm (φ y)).comp (centerJac A₀ x y))
    let K := jointSkew M
    let aP := axisPrice a r s (some ())
    let cP := axisPrice a r s none
    let e : Price := (j+1,j*(aP 0).2)
    let p0 := sv0 e (cP 0)
    let p1 := sv1 e (aP 1) (cP 0) (cP 1)
    let p2 := sv2 e (aP 1) (aP 2) (cP 0) (cP 1) (cP 2)
    (∀ v,0≤HJ v) ∧ ContDiff ℝ 2 K ∧
    Bound (rawBank K z 0) (fun v=>Real.sqrt (HJ v)) (p0.1+p0.1) (p0.2+p0.2) ∧
    Bound (rawBank K z 1) (fun v=>Real.sqrt (HJ v)) (p1.1+p1.1) (p1.2+p1.2) ∧
    Bound (rawBank K z 2) (fun v=>Real.sqrt (HJ v)) (p2.1+p2.1) (p2.2+p2.2) := by
  intro w HH HJ A₀ M K aP cP e p0 p1 p2
  have hT : ContDiff ℝ ω A₀ :=
    actual_axis_solution_endpoint_smooth hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS
  have hφ' : ContDiff ℝ 3 φ := by
    rw [show (⇑φ : W→W)=fun y=>A₀ (x,y) from funext hφ]
    exact (hT.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  let A := fderiv ℝ φ
  let L : W→Op := fun y=>fderiv ℝ φ.symm (φ y)
  let C := centerJac A₀ x
  obtain ⟨hA,hL,hAL,hLA⟩ := ColdStartV13.ClockFittedAllSlots.flow_inverse_witness φ hφ' hψ
  have hC := centerJac_smooth A₀ (hT.of_le (by simp)) x
  have hM : ContDiff ℝ 2 M := (hL.clm_comp hC).neg
  have hNat1 (y : W) : nativeJac (fun x y=>S (x,y) s-y) (some ()) x y =
      A y-ContinuousLinearMap.id ℝ W := by
    rw [show A=fderiv ℝ (fun y=>A₀ (x,y)) from congrArg (fderiv ℝ) (funext hφ)]
    exact (axis_residual_native_read A₀ (hT.of_le (by simp)) x y).2
  have hNat0 (y : W) : nativeJac (fun x y=>S (x,y) s-y) none x y=C y :=
    (axis_residual_native_read A₀ (hT.of_le (by simp)) x y).1
  have hN := actual_axis_solution_marked_banks hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS x w (some ())
  have hC' := actual_axis_solution_marked_banks hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS x w none
  dsimp only at hN hC'
  rw [funext hNat1,b1_sub_id A w ((hA.differentiable (by norm_num)) w),
    b2_sub_id A w (hA.differentiable (by norm_num))] at hN
  obtain ⟨_,ha0,ha1,ha2⟩ := hN
  rw [funext hNat0] at hC'
  obtain ⟨_,hc0,hc1,hc2⟩ := hC'
  have hHH : ∀ v,0≤HH v := actualAxisQuadratic_nonneg hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 S x w
  have hE := actual_inverse_deviation_b0 A L w (fun v=>Real.sqrt (HH v))
    ha0 (hAL w) (hLA w) hJop
  have hPos (q : Option Unit) (n : ℕ) : 0≤(axisPrice a r s q n).1 :=
    axisPrice_nonneg ha.le hr hs.le q n
  have hj : 0≤j := (norm_nonneg _).trans hJop
  have he : 0≤e.1 := by dsimp [e]; positivity
  obtain ⟨hM0,hM1,hM2⟩ := actual_skew_allSlots A L C w hA hL hC hAL hLA
    (fun v=>Real.sqrt (HH v)) (fun _=>Real.sqrt_nonneg _) he
    (hPos (some ()) 1) (hPos (some ()) 2) (hPos none 0) (hPos none 1) (hPos none 2)
    hE ha1 ha2 hc0 hc1 hc2
  change Bound (b0 M w) (fun v=>Real.sqrt (HH v)) p0.1 p0.2 at hM0
  change Bound (b1 M w) (fun v=>Real.sqrt (HH v)) p1.1 p1.2 at hM1
  change Bound (b2 M w) (fun v=>Real.sqrt (HH v)) p2.1 p2.2 at hM2
  rw [b0_raw] at hM0
  rw [b1_raw] at hM1
  rw [b2_raw _ _ hM] at hM2
  have hM0' := Bound.unrelabel _ hM0
  have hM1' := Bound.unrelabel _ hM1
  have hM2' := Bound.unrelabel _ hM2
  have hPa {p q : Price} (hp : 0≤p.1) (hq : 0≤q.1) : 0≤(pa p q).1 := add_nonneg hp hq
  have hPc {p q : Price} (hp : 0≤p.1) (hq : 0≤q.1) : 0≤(pc p q).1 := mul_nonneg hp hq
  have he₂ : 0≤e.2 := mul_nonneg hj (hPos (some ()) 0)
  have heG : Good e := ⟨he,he₂⟩
  have hAg (n : ℕ) : Good (aP n) := ⟨hPos (some ()) n,hPos (some ()) n⟩
  have hCg (n : ℕ) : Good (cP n) := ⟨hPos none n,hPos none n⟩
  have g0 : Good p0 := good_jl heG (hCg 0)
  have g1 : Good p1 := good_pa (good_jl heG (hCg 1))
    (good_pc (good_js heG (hAg 1)) (hCg 0))
  have g2 : Good p2 := good_pa
    (good_pa (good_jl heG (hCg 2)) (good_pc (good_js heG (hAg 1)) (hCg 1)))
    (good_pa (good_pc (good_js heG (hAg 1)) (hCg 1)) (good_pc (good_j2 heG (hAg 1) (hAg 2)) (hCg 0)))
  have h0 := jointSkew_raw_bound M z 0 (hM.of_le (by norm_num)) HH hHH g0.1 g0.2 hM0'
  have h1 := jointSkew_raw_bound M z 1 (hM.of_le (by norm_num)) HH hHH g1.1 g1.2 hM1'
  have h2 := jointSkew_raw_bound M z 2 hM HH hHH g2.1 g2.2 hM2'
  exact ⟨fun v=>add_nonneg (hHH _) (hHH _),h2.1,h0.2,h1.2,h2.2⟩

end
end ColdStartV13.ClockActualIdealJointBanks
#print axioms ColdStartV13.ClockActualIdealJointBanks.actual_ideal_joint_banks
