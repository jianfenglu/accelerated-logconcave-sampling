import ColdStartV13.RoundingController
import ColdStartV13.ApproxLMCTransfer

/-!
# Exact gradient-only production of the fallback's rounded geometry

This rescales the zero-noise midpoint controller's exact output to the
two certificates in v13 Proposition Large Condition Numbers, including
the original 320 d^(3/2) r outer radius and the needed operator scale.
-/

namespace ColdStartV13.V13RoundingCertificates

open Set InnerProductSpace Metric MeasureTheory
open ColdStartV13.ProxEllipsoid ColdStartV13.RoundingController ColdStartV13.RoundingMidpoints
open ColdStartV13.ApproxLMCTransfer
open scoped RealInnerProductSpace NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]

def normalizedPotential (d κ : ℝ) (U : E → ℝ) (x : E) : ℝ :=
  d⁻¹ * U (Real.sqrt (d*κ) • x)

def normalizedOracle (d κ : ℝ) (g : E → E) (x : E) : E :=
  (Real.sqrt (d*κ)/d) • g (Real.sqrt (d*κ) • x)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem normalized_differentiable {U : E → ℝ} (hD : Differentiable ℝ U) (d κ : ℝ) :
    Differentiable ℝ (normalizedPotential d κ U) := by
  unfold normalizedPotential
  exact (hD.comp ((differentiable_id : Differentiable ℝ (id : E → E)).const_smul _)).const_mul _

omit [FiniteDimensional ℝ E] in
theorem normalized_gradient {U : E → ℝ} (hD : Differentiable ℝ U) (d κ : ℝ) :
    gradient (normalizedPotential d κ U) = normalizedOracle d κ (gradient U) := by
  funext x
  let c := Real.sqrt (d*κ)
  have hh := ((hD (c • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)).const_mul d⁻¹
  have hdiff : fderiv ℝ (normalizedPotential d κ U) x =
      (c/d) • fderiv ℝ U (c • x) := by
    convert hh.fderiv using 1
    · rfl
    · ext v
      simp only [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]
      ring
  apply (toDual ℝ E).injective
  unfold normalizedOracle
  rw [toDual_gradient,map_smul,toDual_gradient]
  exact hdiff

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem normalized_curvature {U : E → ℝ} {d κ : ℝ} (hd : 0 < d) (hk : 0 < κ)
    (hU : StrongConvexOn univ κ⁻¹ U) :
    StrongConvexOn univ 1 (normalizedPotential d κ U) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  let c := Real.sqrt (d*κ)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c^2 = d*κ := Real.sq_sqrt (by positivity)
  have h := hU.2 (mem_univ (c • x)) (mem_univ (c • y)) ha hb hab
  change U (a • (c • x)+b • (c • y)) ≤ a*U (c • x)+b*U (c • y)-
    a*b*(κ⁻¹/2*‖c • x-c • y‖^2) at h
  change d⁻¹*U (c • (a • x+b • y)) ≤ a*(d⁻¹*U (c • x))+b*(d⁻¹*U (c • y))-
    a*b*(1/2*‖x-y‖^2)
  rw [smul_add,smul_comm c a,smul_comm c b]
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hc,mul_pow,hc2] at h
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hd.le)).trans_eq ?_
  field_simp [hd.ne',hk.ne']

omit [FiniteDimensional ℝ E] in
theorem normalized_smoothness {U : E → ℝ} {d : ℝ} {κ : ℝ≥0} (hd : 0 < d)
    (hD : Differentiable ℝ U) (hG : LipschitzWith 1 (gradient U)) :
    LipschitzWith κ (gradient (normalizedPotential d κ U)) := by
  rw [normalized_gradient hD]
  refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
  let c := Real.sqrt (d*(κ:ℝ))
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c^2 = d*(κ:ℝ) := Real.sq_sqrt (by positivity)
  have hN := hG.dist_le_mul (c • x) (c • y)
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hc] at hN
  unfold normalizedOracle
  change dist ((c/d) • gradient U (c • x)) ((c/d) • gradient U (c • y)) ≤ _
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (div_nonneg hc hd.le),dist_eq_norm]
  refine (mul_le_mul_of_nonneg_left hN (div_nonneg hc hd.le)).trans_eq ?_
  calc
    c/d*(c*‖x-y‖) = (c^2/d)*‖x-y‖ := by ring
    _ = (κ:ℝ)*‖x-y‖ := by rw [hc2]; field_simp

def roundedMap (S : Ellipsoid E) (r d κ : ℝ) : E →L[ℝ] E :=
  (Real.sqrt (d*κ)/r) • innerFactor S

def roundedCenter (S : Ellipsoid E) (hS : S.det ≠ 0) (r : ℝ) : E :=
  (r*(10*Real.sqrt (Module.finrank ℝ E)/vertexScale E)) •
    ((S.factor : E →ₗ[ℝ] E).equivOfDetNeZero hS).symm (innerCenter S)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem innerFactor_norm_le {F : E → ℝ} {S : Ellipsoid E}
    (hBall : ∀ x, ‖x‖ ≤ 1 → F (innerCenter S+innerFactor S x) ≤ 1)
    (hOuter : sublevel F ⊆ closedBall (0:E) (Real.sqrt 2)) :
    ‖innerFactor S‖ ≤ Real.sqrt 2 := by
  refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_))
  by_cases hx0 : x = 0
  · simp [hx0]
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let v := ‖x‖⁻¹ • x
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hx.le),inv_mul_cancel₀ hx.ne']
  have hp : ‖innerCenter S+innerFactor S v‖ ≤ Real.sqrt 2 := by
    simpa only [mem_closedBall,dist_zero_right] using hOuter (hBall v hv.le)
  have hm : ‖innerCenter S-innerFactor S v‖ ≤ Real.sqrt 2 := by
    have hh := hOuter (hBall (-v) (by simpa only [norm_neg] using hv.le))
    simpa only [map_neg,← sub_eq_add_neg,mem_closedBall,dist_zero_right] using hh
  have hEq : (2:ℝ) • innerFactor S v =
      (innerCenter S+innerFactor S v)-(innerCenter S-innerFactor S v) := by module
  have hh := norm_sub_le (innerCenter S+innerFactor S v) (innerCenter S-innerFactor S v)
  rw [← hEq,norm_smul,show ‖(2:ℝ)‖ = 2 by norm_num] at hh
  have hB : ‖innerFactor S v‖ ≤ Real.sqrt 2 := by linarith only [hp,hm,hh]
  have he : ‖innerFactor S x‖ = ‖x‖*‖innerFactor S v‖ := by
    unfold v
    rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hx.le)]
    field_simp
  rw [he,mul_comm ‖x‖]
  exact mul_le_mul_of_nonneg_right hB hx.le

omit [CompleteSpace E] in
/-- Scaling a successful normalized controller output gives exactly the
original rounded certificates for H=U∘T, not an affinely shifted U. -/
theorem rounded_output_certificates {U : E → ℝ} {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (S : Ellipsoid E) (hS : S.det ≠ 0) (hd : 1 ≤ Module.finrank ℝ E)
    (h0 : U 0 = 0)
    (hK : sublevel (normalizedPotential (Module.finrank ℝ E) κ U) ⊆ S.region)
    (hI : ∀ x, ‖x‖ ≤ 1 → normalizedPotential (Module.finrank ℝ E) κ U
      (innerCenter S+innerFactor S x) ≤ 1)
    (hOuter : sublevel (normalizedPotential (Module.finrank ℝ E) κ U) ⊆
      closedBall (0:E) (Real.sqrt 2)) :
    let d : ℝ := Module.finrank ℝ E
    let T := roundedMap S r d κ
    let z := roundedCenter S hS r
    let R := 320*d*Real.sqrt d*r
    let H := fun x => U (T x)
    LinearMap.det (T : E →ₗ[ℝ] E) ≠ 0 ∧
      (∀ x, ‖x-z‖ ≤ r → H x ≤ d) ∧
      (∀ x, H x ≤ d → ‖x‖ ≤ R) ∧
      r*‖T‖ ≤ Real.sqrt (2*d*κ) := by
  intro d T z R H
  let a := vertexScale E/(10*Real.sqrt d)
  let b := Real.sqrt (d*κ)
  let Q := S.factor
  let P := (S.factor : E →ₗ[ℝ] E).equivOfDetNeZero hS
  have hd0 : 0 < d := by unfold d; exact_mod_cast (zero_lt_one.trans_le hd)
  have hb : 0 < b := by unfold b; positivity
  have hg : 0 < vertexScale E := by unfold vertexScale; positivity
  have ha : 0 < a := by unfold a; positivity
  have hT : T = (b/r*a) • Q := by
    unfold T roundedMap innerFactor a b Q
    rw [smul_smul]
  have hTd : LinearMap.det (T : E →ₗ[ℝ] E) ≠ 0 := by
    rw [hT,ContinuousLinearMap.toLinearMap_smul,LinearMap.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by positivity)) hS
  refine ⟨hTd,?_,?_,?_⟩
  · intro x hx
    let w := r⁻¹ • (x-z)
    have hw : ‖w‖ ≤ 1 := by
      unfold w
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),← div_eq_inv_mul]
      exact (div_le_one hr).2 hx
    have hh := hI w hw
    unfold H
    have ha' : (10*Real.sqrt d/vertexScale E) = a⁻¹ := by unfold a; rw [inv_div]
    have hz : Q z = (r*a⁻¹) • innerCenter S := by
      unfold z roundedCenter Q
      rw [map_smul]
      change (r*(10*Real.sqrt d/vertexScale E)) • P (P.symm (innerCenter S)) = _
      rw [P.apply_symm_apply,ha']
    have he : T x = b • (innerCenter S+innerFactor S w) := by
      rw [hT]
      change (b/r*a) • Q x = b • (innerCenter S+a • Q w)
      unfold w
      rw [map_smul,map_sub,hz,smul_sub,smul_smul,← mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]
      rw [smul_sub,smul_smul,smul_smul,mul_inv_cancel₀ ha.ne',one_smul,smul_add,smul_sub,smul_smul]
      rw [div_eq_mul_inv]
      module
    rw [he]
    change d⁻¹*U (b • (innerCenter S+innerFactor S w)) ≤ 1 at hh
    simpa only [mul_one] using (inv_mul_le_iff₀ hd0).1 hh
  · intro x hx
    let y := (a/r) • x
    have he : T x = b • Q y := by
      rw [hT]
      unfold y
      rw [smul_apply,map_smul,smul_smul]
      congr 1
      ring
    have hFx : Q y ∈ sublevel (normalizedPotential d κ U) := by
      change d⁻¹*U (b • Q y) ≤ 1
      rw [← he]
      exact (inv_mul_le_iff₀ hd0).2 (by simpa [H] using hx)
    have hF0 : (0:E) ∈ sublevel (normalizedPotential d κ U) := by
      simp [sublevel,normalizedPotential,h0]
    obtain ⟨v,hv,he'⟩ := Ellipsoid.mem_region.mp (hK hFx)
    obtain ⟨v0,hv0,he0⟩ := Ellipsoid.mem_region.mp (hK hF0)
    have hQ : Function.Injective Q := P.injective
    have hY : y = v-v0 := by
      apply hQ
      rw [map_sub,he']
      have he0' : Q v0 = -S.center := by
        change (0:E) = S.center+Q v0 at he0
        calc
          _ = (S.center+Q v0)-S.center := by abel
          _ = _ := by rw [← he0,zero_sub]
      rw [he0']
      abel
    have hy : ‖y‖ ≤ 2 := by
      rw [hY]
      exact (norm_sub_le _ _).trans (by linarith only [hv,hv0])
    unfold y at hy
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg ha.le hr.le)] at hy
    have heR : (a/r)*R = 4 := by
      unfold a R vertexScale
      have hds : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
      change ((1/(8*d))/(10*Real.sqrt d)/r)*(320*d*Real.sqrt d*r) = _
      field_simp [hd0.ne',hds.ne',hr.ne']; ring
    apply le_of_mul_le_mul_left _ (div_pos ha hr)
    rw [heR]
    linarith only [hy]
  · have hbnd := innerFactor_norm_le hI hOuter
    unfold T roundedMap
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg hb.le hr.le)]
    change r*(b/r*‖innerFactor S‖) ≤ _
    have he : r*(b/r*‖innerFactor S‖) = b*‖innerFactor S‖ := by field_simp
    rw [he]
    exact (mul_le_mul_of_nonneg_left hbnd hb.le).trans_eq (by unfold b; rw [mul_comm,← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]; congr 1; ring)

section Controller

variable [MeasurableSpace E] [BorelSpace E]

/-- V12.01: actual finite normalized midpoint controller on the original
gradient oracle returns a nonsingular T with both manuscript geometry
certificates. Each batch location uses one gradient call to U. -/
theorem v13_gradient_rounding {U : E → ℝ} (hD : Differentiable ℝ U)
    {κ : ℝ≥0} (hκ : 1 ≤ κ) (hU : StrongConvexOn univ (κ:ℝ)⁻¹ U)
    (hG : LipschitzWith 1 (gradient U)) (h0 : U 0 = 0) (hn : ∀ x, 0 ≤ U x)
    (hd : 1 ≤ Module.finrank ℝ E) {δ : ℝ} (hδ : 0 < δ) :
    let d : ℝ := Module.finrank ℝ E
    let r := d/δ
    let n := roundLimit (Module.finrank ℝ E) κ
    let out := search (normalizedOracle d κ (gradient U)) n (Ellipsoid.start 2)
    out.1 ≤ 2*(Module.finrank ℝ E)*n ∧
    ∃ S : Ellipsoid E, out.2 = some S ∧
      ∃ hS : S.det ≠ 0,
        let T := roundedMap S r d κ
        let z := roundedCenter S hS r
        let H := fun x => U (T x)
        LinearMap.det (T : E →ₗ[ℝ] E) ≠ 0 ∧
        (∀ x, ‖x-z‖ ≤ d/δ → H x ≤ d) ∧
        (∀ x, H x ≤ d → ‖x‖ ≤ fallbackR d δ) ∧
        r*‖T‖ ≤ Real.sqrt (2*d*κ) := by
  intro d r n out
  let F := normalizedPotential d κ U
  have hd0 : 0 < d := by unfold d; exact_mod_cast (zero_lt_one.trans_le hd)
  have hκ0 : 0 < (κ:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hκ)
  have hr : 0 < r := by unfold r; positivity
  have hF : StrongConvexOn univ 1 F := normalized_curvature hd0 hκ0 hU
  have hFD : Differentiable ℝ F := normalized_differentiable hD _ _
  have hFL : LipschitzWith κ (gradient F) := normalized_smoothness hd0 hD hG
  have hF0 : F 0 = 0 := by simp [F,normalizedPotential,h0]
  have hFn (x : E) : 0 ≤ F x := mul_nonneg (inv_nonneg.mpr hd0.le) (hn _)
  have hFG : gradient F = normalizedOracle d κ (gradient U) := normalized_gradient hD d κ
  obtain ⟨hcost,S,hOut,hS,hK,hI⟩ := normalized_rounding hF hFD hF0 hFn hκ hFL hd
  rw [hFG] at hcost hOut
  refine ⟨hcost,S,hOut,hS.ne',?_⟩
  have hOuter := (initial_ball_certificates hF hFD hF0 hFn hκ hFL).2
  simpa only [fallbackR,r] using rounded_output_certificates hκ0 hr S hS.ne' hd h0 hK hI hOuter

end Controller
end
end ColdStartV13.V13RoundingCertificates
