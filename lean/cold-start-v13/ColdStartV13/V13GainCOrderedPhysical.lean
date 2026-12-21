import ColdStartV13.V13GainPhysicalC
import ColdStartV13.ImplicitRowBlockHessian
import ColdStartV13.VisitGrid
import ColdStartV13.VisitScales
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Exact angular C zero-split on the graded two-leg path

Primitive B/H are the force Jacobian and physical posterior Hessian
on one path. This file supplies the true signed gain slope, its
absolute mass, the exact normalized angular tangent, and the
measurability of all prefix inverse expressions, without assuming
those facts as properties of C.
-/
namespace ColdStartV13.V13GainCOrderedPhysical

open Set MeasureTheory Filter ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.V13GainPhysicalC ColdStartV13.VisitGrid ColdStartV13.VisitShift
open scoped Topology

noncomputable section

private theorem sm_comp_operator {D E G : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ→E→L[ℝ]G} {P : ℝ→D→L[ℝ]E}
    (hF : StronglyMeasurable F) (hP : StronglyMeasurable P) :
    StronglyMeasurable (fun y=>(F y).comp (P y)) :=
  (compL ℝ D E G).continuous₂.comp_stronglyMeasurable (hF.prodMk hP)

private theorem prefix_stronglyMeasurable {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {μ : Measure ℝ} [SFinite μ] (r : ℝ)
    (dg : ℝ→E→L[ℝ]G) (B : ℝ→G→L[ℝ]E)
    (hd : StronglyMeasurable dg) (hB : StronglyMeasurable B)
    (hSmall : ∀ s,‖prefixOperator μ r dg B s‖<1) :
    StronglyMeasurable (prefixInverse μ r dg B) := by
  let U := prefixOperator μ r dg B
  let F : ℝ×ℝ→G→L[ℝ]G := fun p=>(dg p.2).comp (B p.2)
  let cut := {p : ℝ×ℝ | p.2≤p.1}
  have hc : MeasurableSet cut := measurableSet_le measurable_snd measurable_fst
  have hFs : StronglyMeasurable (cut.indicator F) :=
    ((sm_comp_operator hd hB).comp_measurable measurable_snd).indicator hc
  have hI := hFs.integral_prod_right' (ν:=μ)
  have hEq (s : ℝ) : U s = r • ∫ t,cut.indicator F (s,t) ∂μ := by
    unfold U prefixOperator
    congr 1
    rw [← integral_indicator measurableSet_Iic]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t=>by rfl)
  have hU : StronglyMeasurable U := by
    change StronglyMeasurable (fun s=>U s)
    simp_rw [hEq]
    exact hI.const_smul r
  have hN : ∀ s, HasSum (fun n : ℕ=>U s^n) (prefixInverse μ r dg B s) :=
    fun s=>hasSum_geom_series_inverse _ (hSmall s)
  apply stronglyMeasurable_of_tendsto atTop
    (f:=fun n : ℕ=>fun s=>∑ k∈Finset.range n,U s^k)
  · intro n
    have he : (fun s=>∑ k∈Finset.range n,U s^k) = ∑ k∈Finset.range n,U^k := by
      funext s
      simp only [Finset.sum_apply,Pi.pow_apply]
    rw [he]
    exact Finset.stronglyMeasurable_sum (Finset.range n) (fun i _=>hU.pow i)
  · rw [tendsto_pi_nhds]
    exact fun s=>(hN s).tendsto_sum_nat

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Joint := V (Option Bool × ι)
abbrev Noise := V (Bool × ι)

def observationMeasure : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

def leg (j : Bool) : Set ℝ := if j then Icc 0 (1/2) else Icc (1/2) 1

def signedSlope (t θ : ℝ) (j : Bool) (u : ℝ) : ℝ :=
  (leg j).indicator (fun _=>if j then 2*θ else 2*t) u

def orderedDg (t θ : ℝ) (s : ℝ) : V ι→L[ℝ]Joint (ι:=ι) :=
  ∑ j : Bool,signedSlope t θ j s • includeBlock (B:=Option Bool) (ι:=ι) (some j)

omit [DecidableEq ι] in
private theorem includeBlock_norm_le (j : Option Bool) :
    ‖includeBlock (B:=Option Bool) (ι:=ι) j‖≤1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [includeBlock_norm,one_mul]

private theorem leg_measurable (j : Bool) : MeasurableSet (leg j) := by cases j <;> exact measurableSet_Icc

private theorem leg_subset (j : Bool) : leg j ⊆ Icc (0:ℝ) 1 := by
  cases j <;> intro t ht <;> constructor <;> have h := ht.1 <;> have h' := ht.2 <;> linarith

private theorem ordered_slope_scalar (t θ : ℝ) (j : Bool) :
    Integrable (fun s=>|signedSlope t θ j s|) observationMeasure ∧
      (∫ s,|signedSlope t θ j s| ∂observationMeasure)=|if j then θ else t| := by
  let c := if j then 2*θ else 2*t
  have he : (fun s=>|signedSlope t θ j s|)=(leg j).indicator (fun _=>|c|) := by
    funext s
    by_cases h : s∈leg j <;> simp [signedSlope,c,h]
  rw [he]
  have hμ : observationMeasure.restrict (leg j)=volume.restrict (leg j) := by
    rw [observationMeasure,Measure.restrict_restrict (leg_measurable j),
      inter_eq_left.mpr (leg_subset j)]
  refine ⟨(integrable_indicator_iff (leg_measurable j)).2 ?_,?_⟩
  · change Integrable (fun _ : ℝ=>|c|) (observationMeasure.restrict (leg j))
    rw [hμ]
    cases j <;> exact integrableOn_const (measure_Icc_lt_top (μ:=volume)).ne
  · rw [integral_indicator (leg_measurable j),hμ]
    cases j <;> rw [setIntegral_const] <;>
      norm_num [leg,Real.volume_real_Icc,c,abs_mul] <;> ring

omit [DecidableEq ι] in
private theorem ordered_dg_meas (t θ : ℝ) : StronglyMeasurable (orderedDg (ι:=ι) t θ) := by
  have h (j : Bool) : StronglyMeasurable (fun s=>signedSlope t θ j s •
      includeBlock (B:=Option Bool) (ι:=ι) (some j)) :=
    (stronglyMeasurable_const.indicator (leg_measurable j)).smul_const _
  change StronglyMeasurable (fun s=>∑ j : Bool,signedSlope t θ j s •
    includeBlock (B:=Option Bool) (ι:=ι) (some j))
  simp_rw [Fintype.sum_bool]
  exact (h true).add (h false)

omit [DecidableEq ι] in
theorem ordered_dg_mass (t θ : ℝ) (ht : |t|≤1) (hθ : |θ|≤1) :
    Integrable (fun s=>‖orderedDg (ι:=ι) t θ s‖) observationMeasure ∧
      (∫ s,‖orderedDg (ι:=ι) t θ s‖ ∂observationMeasure)≤2 := by
  let F := fun s=>∑ j : Bool,|signedSlope t θ j s|
  have hF : Integrable F observationMeasure := integrable_finsetSum _ fun j _=>(ordered_slope_scalar t θ j).1
  have hb (s : ℝ) : ‖orderedDg (ι:=ι) t θ s‖≤F s := by
    unfold orderedDg F
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _=>?_ )
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (includeBlock_norm_le j) (abs_nonneg _)).trans_eq (mul_one _)
  have hd : Integrable (orderedDg (ι:=ι) t θ) observationMeasure :=
    hF.mono' (ordered_dg_meas t θ).aestronglyMeasurable (Eventually.of_forall hb)
  refine ⟨hd.norm,(integral_mono hd.norm hF hb).trans ?_⟩
  unfold F
  rw [integral_finsetSum _ (fun j _=>(ordered_slope_scalar t θ j).1),Fintype.sum_bool]
  have hF0 : (∫ s,|signedSlope t θ false s| ∂observationMeasure)=|t| := by
    simpa using (ordered_slope_scalar t θ false).2
  have hF1 : (∫ s,|signedSlope t θ true s| ∂observationMeasure)=|θ| := by
    simpa using (ordered_slope_scalar t θ true).2
  rw [hF0,hF1]
  linarith

theorem scheduled_a_le {A K : ℕ} (hk : 1≤K) (hn : 2≤Precision.n A K) (hA : 5≤A) :
    Precision.a A K≤1/128 := by
  have hk₂ : 2≤K := by
    by_contra! h
    have he : K=1 := by omega
    subst K
    simp [Precision.n,Precision.M₀] at hn
  have hN : (2:ℝ)≤Precision.n A K := by exact_mod_cast hn
  have hP : (4:ℝ)≤(Precision.n A K : ℝ)^K := calc
    _ = (2:ℝ)^2 := by norm_num
    _ ≤ (Precision.n A K : ℝ)^2 := pow_le_pow_left₀ (by norm_num) hN _
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hk₂
  have hq : Precision.q A K≤1/4 := by
    unfold Precision.q
    rw [one_div]
    exact (inv_le_inv₀ (by linarith) (by norm_num)).mpr hP
  calc
    _ ≤ (1/4:ℝ)^A := pow_le_pow_left₀ (Precision.q_pos hk).le hq _
    _ ≤ (1/4:ℝ)^5 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hA
    _ ≤ _ := by norm_num

def angularTangent (R L : ℝ) : V ι→L[ℝ]Joint (ι:=ι) :=
  (-(R^2/L)) • includeBlock (B:=Option Bool) (ι:=ι) (some true)

omit [DecidableEq ι] in
theorem angularTangent_norm {R L t θ : ℝ} (g : Geometry R L t θ) :
    ‖((radial t θ)^2)⁻¹ • angularTangent (ι:=ι) R L‖≤2/L := by
  have hL : 0<L := by linarith [g.precision]
  have hp : (0:ℝ)<radial t θ := by linarith [g.radial_bounds.2.2.1,g.ratio_pos]
  have hR : R^2 ≤ 2 * (radial t θ)^2 := by
    have h := pow_le_pow_left₀ (show 0≤R/Real.sqrt 2 from div_nonneg g.ratio_pos.le (Real.sqrt_nonneg _)) g.radial_bounds.2.1 2
    rw [div_pow,Real.sq_sqrt (by norm_num)] at h
    linarith
  unfold angularTangent
  rw [smul_smul,norm_smul,Real.norm_eq_abs,abs_mul,abs_neg,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),abs_of_nonneg (by positivity : 0≤R^2/L)]
  calc
    _ ≤ (((radial t θ)^2)⁻¹*(R^2/L))*1 :=
      mul_le_mul_of_nonneg_left (includeBlock_norm_le _) (by positivity)
    _ = (R^2/(radial t θ)^2)/L := by ring
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos hp)).mpr (by simpa [mul_comm] using hR)) hL.le

omit [DecidableEq ι] in
/-- Exact derivative of the angular gain component, before the
source divides by the fixed endpoint radius ρ². -/
theorem angularTangent_hasDeriv (R L z : ℝ) :
    HasDerivAt (fun w=>tilt R L w • includeBlock (ι:=ι) (some true))
      (angularTangent (ι:=ι) R L) z := by
  have h := (hasDerivAt_const z (R^2/L)).mul
    ((hasDerivAt_const z (1/2:ℝ)).sub (hasDerivAt_id z))
  let ell := includeBlock (ι:=ι) (some true)
  have he : angularTangent (ι:=ι) R L = -((R^2/L) • ell) := by
    change (-(R^2/L)) • ell = -((R^2/L) • ell)
    exact neg_smul (R^2/L) ell
  rw [he]
  simpa [tilt,ell] using h.smul_const ell

set_option maxHeartbeats 1000000 in
/-- Angular zeroth split with actual two-leg signed slope and the
selected a. B and H are the two primitive derivatives, assumed
strongly measurable in path time and satisfying the checked source
spatial bounds. There is no separate inverse or C hypothesis. -/
theorem angular_coefficient_gaussian_split {A K : ℕ} {r R L t θ : ℝ}
    (hk : 1≤K) (hn : 2≤Precision.n A K) (hA : 5≤A)
    (hr : 0≤r) (hr₁ : r≤1) (geom : Geometry R L t θ)
    (B : ℝ→Joint (ι:=ι)→L[ℝ]V ι) (H : ℝ→V ι→L[ℝ]V ι)
    (hBs : StronglyMeasurable B) (hHs : StronglyMeasurable H)
    (hB : ∀ u,‖B u‖≤32*Precision.a A K*r) (hH : ∀ u,‖H u‖≤Precision.a A K)
    (S : Noise (ι:=ι)→L[ℝ]Joint (ι:=ι)) (hS : ‖S‖≤1) :
    let ρ := radial t θ
    let C := coefficient observationMeasure r (includeBlock (ι:=ι) (none : Option Bool))
      (angularTangent R L) (orderedDg t θ) B H
    splitBound (fun i k=>(((ρ^2)⁻¹) • C) (S (basisDir k)) i) (10/L) := by
  intro ρ C
  let a := Precision.a A K
  let dg := orderedDg (ι:=ι) t θ
  let h := ((ρ^2)⁻¹) • angularTangent (ι:=ι) R L
  let e₀ := includeBlock (ι:=ι) (none : Option Bool)
  let J := prefixInverse observationMeasure r dg B
  have ha : 0≤a := (Precision.a_pos hk).le
  have ha₁ : a≤1/128 := scheduled_a_le hk hn hA
  have hLg : 0<L := by linarith [geom.precision]
  have ht : |t|≤1 := by rw [abs_of_nonneg geom.time_lo]; exact geom.time_hi.trans geom.endpoint_bounds.2.1
  have hθ : |θ|≤1 := geom.angle.trans (by
    apply (div_le_one hLg).mpr
    nlinarith [geom.ratio_pos,geom.ratio_hi,geom.precision])
  have hd : StronglyMeasurable dg := ordered_dg_meas t θ
  obtain ⟨hi,hm⟩ := ordered_dg_mass (ι:=ι) t θ ht hθ
  have hF : ∀ s,AEStronglyMeasurable (fun u=>(dg u).comp (B u)) (observationMeasure.restrict (Iic s)) :=
    fun _ => (sm_comp_operator hd hBs).aestronglyMeasurable
  have hU (s : ℝ) : ‖prefixOperator observationMeasure r dg B s‖<1 := calc
    _ ≤ r*(32*a*r)*2 := prefixOperator_norm_le hr (by positivity) dg B s hi hm hB (hF s)
    _ ≤ 1*(32*(1/128:ℝ)*1)*2 := by gcongr
    _ < _ := by norm_num
  let _ : SFinite observationMeasure := by unfold observationMeasure; infer_instance
  have hJs : StronglyMeasurable J := prefix_stronglyMeasurable r dg B hd hBs hU
  have hdt : StronglyMeasurable (fun s=>(dg s).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp_stronglyMeasurable hd
  have hJt : StronglyMeasurable (fun s=>(J s).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp_stronglyMeasurable hJs
  have hSkew : StronglyMeasurable (fun s=>skew h (dg s) (H s)) :=
    (sm_comp_operator stronglyMeasurable_const (sm_comp_operator hHs hdt)).sub
      (sm_comp_operator hd (sm_comp_operator hHs stronglyMeasurable_const))
  have hC : AEStronglyMeasurable (fun t=>skewRead (J t) (skew h (dg t) (H t))) observationMeasure :=
    (sm_comp_operator hJs (sm_comp_operator hSkew hJt)).aestronglyMeasurable
  have hc := coefficient_gaussian_split_zero hr hr₁ ha ha₁ (by positivity : 0≤2/L)
    e₀ h (includeBlock_norm_le _) (angularTangent_norm geom) dg B H hi hm hB hH hF hC S hS
  have he : coefficient observationMeasure r e₀ h dg B H = ((ρ^2)⁻¹) • C :=
    coefficient_tangent_smul observationMeasure r _ e₀ (angularTangent R L) dg B H
  rw [he] at hc
  convert hc using 1
  ring

end
end ColdStartV13.V13GainCOrderedPhysical
