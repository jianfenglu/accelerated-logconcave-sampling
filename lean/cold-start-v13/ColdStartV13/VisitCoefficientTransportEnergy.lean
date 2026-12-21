import ColdStartV13.VisitCoefficientTwoRows
import ColdStartV13.AppellTestedSlot
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! At fixed time the actual source transports compact test functions in
the coefficient velocity; the likelihood derivative is not a free input. -/
namespace ColdStartV13.VisitCoefficientTransportEnergy
open Finset MeasureTheory ProbabilityTheory Set Filter
open ColdStartV13.GaussianSobolev (V partialD basisDir)
open ColdStartV13.GaussianGibbsIBP ColdStartV13.VisitCoefficientTwoRows
open ColdStartV13.VisitCoefficientLieDivergence ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientArrayCurvature
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientScoreMotion
open ColdStartV13.RetainedWarmLikelihood
open private partial_contDiff partial_compact from ColdStartV13.GaussianSobolev
open private cauchy_integral from ColdStartV13.AppellTestedSlot
open scoped Topology ENNReal
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem compact_ibp (W : V I→ℝ) (hW : ContDiff ℝ 1 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V I)))
    (w : V I→V I) (hw : ContDiff ℝ 1 w) (g : V I→ℝ)
    (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) :
    (∫ x,g x * rowAdjoint W w x ∂gibbs W) = ∫ x, fderiv ℝ g x (w x) ∂gibbs W := by
  let : IsProbabilityMeasure (gibbs W) := isProbabilityMeasure_tilted hZ
  let b := EuclideanSpace.basisFun I ℝ
  let f := fun (i : I) (x : V I) => w x i
  have hf (i : I) : ContDiff ℝ 1 (f i) := (PiLp.proj (𝕜:=ℝ) 2 (fun _ : I => ℝ) i).contDiff.comp hw
  have hspace (x : V I) : fderiv ℝ g x (w x) = ∑ i, partialD i g x * f i x := by
    have hrep : w x = ∑ i, f i x • b i := by
      simpa only [b,EuclideanSpace.basisFun_repr] using (b.sum_repr (w x)).symm
    conv_lhs => rw [hrep]
    simp only [map_sum,map_smul,smul_eq_mul]
    apply sum_congr rfl;intro i _
    change f i x * fderiv ℝ g x (b i) = fderiv ℝ g x (basisDir i) * f i x
    rw [show b i=basisDir i from EuclideanSpace.basisFun_apply _ _ _,mul_comm]
  let A := fun i x => g x*(partialD i W x*f i x)
  let B := fun i x => partialD i g x * f i x
  let D := fun i x => g x*partialD i (f i) x
  have hiA (i : I) : Integrable (A i) (gibbs W) :=
    (hg.continuous.mul (((partial_contDiff (k:=0) hW i).continuous).mul (hf i).continuous)).integrable_of_hasCompactSupport hs.mul_right
  have hiB (i : I) : Integrable (B i) (gibbs W) :=
    (((partial_contDiff (k:=0) hg i).continuous).mul (hf i).continuous).integrable_of_hasCompactSupport
      (partial_compact hs i).mul_right
  have hiD (i : I) : Integrable (D i) (gibbs W) :=
    (hg.continuous.mul ((partial_contDiff (k:=0) (hf i) i).continuous)).integrable_of_hasCompactSupport hs.mul_right
  have hcomp (i : I) : (∫ x,A i x - D i x ∂gibbs W) = ∫ x,B i x ∂gibbs W := by
    have ht := ColdStartV13.WeightedRowBochner.weighted_adjoint_pair W hW hZ i hg (hf i) hs
    have he : (fun x => ColdStartV13.WeightedRowBochner.adjoint W i g x * f i x) =
        fun x => A i x - B i x := by
      funext x;unfold A B ColdStartV13.WeightedRowBochner.adjoint;ring
    rw [he,integral_sub (hiA i) (hiB i)] at ht
    rw [integral_sub (hiA i) (hiD i)]
    change (∫ x, A i x ∂gibbs W)-(∫ x,B i x ∂gibbs W) = ∫ x,D i x ∂gibbs W at ht
    linarith
  have hl (x : V I) : g x * rowAdjoint W w x = ∑ i,(A i x-D i x) := by
    rw [intrinsic W w (hw.differentiable one_ne_zero)]
    unfold ColdStartV13.WeightedRowBochner.divergence
    rw [mul_sum]
    apply sum_congr rfl;intro i _
    unfold ColdStartV13.WeightedRowBochner.adjoint A D f;ring
  simp_rw [hl,hspace]
  change (∫ x,∑ i,(A i x-D i x) ∂gibbs W) = ∫ x,∑ i,B i x ∂gibbs W
  rw [integral_finsetSum (f:=fun i x => A i x-D i x) univ (fun i _ => (hiA i).sub (hiD i)),
    integral_finsetSum (f:=B) univ (fun i _ => hiB i)]
  exact sum_congr rfl (fun i _ => hcomp i)

variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "Γ" => stdGaussian Y

theorem source_transport_test (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ}
    (hb : 0<β) (hβ : β^2<1) (e h : Fin m→ℝ) (he : (∑ i,e i^2)=β^2)
    (ho : (∑ i,e i*h i)=0) (g : Y→ℝ) (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) :
    let w := velocity μ β e h
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    (∫ x, g x * inner ℝ (w x) x ∂law) = ∫ x,fderiv ℝ g x (w x) ∂law := by
  intro w law
  obtain ⟨hG,hZ⟩ := source_gibbs μ hb hβ e he
  have hw := velocity_C2 (d:=d) μ hβ e h
  have hW := actual_C2 (d:=d) μ hβ e
  have hh := compact_ibp _ (hW.of_le (by norm_num)) hZ w (hw.of_le (by norm_num)) g hg hs
  have hrow (x : Y) : rowAdjoint (arrayV μ β e) w x = inner ℝ (w x) x := by
    unfold rowAdjoint
    rw [show ColdStartV13.ClockWeightedDivergence.divergence w x=0 from velocity_divergence_zero μ hβ e h ho x,
      sub_zero]
    exact potential_space μ hβ e h ho x
  simp_rw [hrow] at hh
  simpa only [law,hG] using hh

def weight (μ : Measure X) (β : ℝ) (e : Fin m→ℝ) (y : Y) :=
  Real.exp (ell μ β (normalizedRead β e y))

theorem expect_density (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ}
    (hb : 0<β) (hβ : β^2<1) (e : Fin m→ℝ) (he : (∑ i,e i^2)=β^2) (F : Y→ℝ) :
    (∫ y, F y ∂(sourceRetainedJoint μ (axis β e) β).fst) = ∫ y, weight μ β e y * F y ∂Γ := by
  rw [law_density μ hb hβ e he,integral_withDensity_eq_integral_toReal_smul]
  · simp only [weight,ENNReal.toReal_ofReal (Real.exp_nonneg _),smul_eq_mul]
  · exact ((Real.continuous_exp.comp ((ell_contDiff μ hβ).continuous.comp (normalizedRead β e).continuous)).measurable).ennreal_ofReal
  · exact ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)

theorem weight_time (μ : Measure X) [IsProbabilityMeasure μ] {β t : ℝ} (hβ : β^2<1)
    (e : ℝ→Fin m→ℝ) (h : Fin m→ℝ) (he : ∀ i,HasDerivAt (fun s => e s i) (h i) t) (y : Y) :
    HasDerivAt (fun s => weight μ β (e s) y)
      (weight μ β (e t) y * inner ℝ (velocity μ β (e t) h y) y) t := by
  have hh := potential_time μ hβ e h he y
  have hl := (hh.const_sub (quad y-Real.log (ColdStartV13.HeatEquation.prefactor X 1))).exp
  convert hl using 1
  · funext s
    unfold weight
    rw [actual_log_density μ hβ]
    congr 1;ring
  · simp only [neg_neg,actual_log_density μ hβ]
    unfold weight
    ring_nf

theorem squared_energy (μ : Measure X) [IsProbabilityMeasure μ] {β t : ℝ} (hb : 0<β)
    (hβ : β^2<1) (e h : ℝ→Fin m→ℝ) (J : Set ℝ) (hJ : J∈𝓝 t)
    (he : ∀ s∈J,∀ i,HasDerivAt (fun r => e r i) (h s i) s)
    (hlen : ∀ s∈J,(∑ i,e s i^2)=β^2) (E D : ℝ→Y→ℝ)
    (hd : ∀ s∈J,∀ y,HasDerivAt (fun r => E r y) (D s y) s)
    (hE : ∀ s∈J,ContDiff ℝ 1 (E s)) (hs : HasCompactSupport (E t))
    (hDt : Continuous (D t))
    (K : Y→ℝ) (hiK : Integrable K Γ)
    (hK : ∀ᵐ y ∂Γ, ∀ s∈J, |weight μ β (e s) y *
      (2*E s y*D s y+(E s y)^2*inner ℝ (velocity μ β (e s) (h s) y) y)| ≤ K y) :
    let w := velocity μ β (e t) (h t)
    let law := fun s => (sourceRetainedJoint μ (axis β (e s)) β).fst
    HasDerivAt (fun s => ∫ y,(E s y)^2 ∂law s)
      (2*∫ y, E t y*(D t y+fderiv ℝ (E t) y (w y)) ∂law t) t := by
  intro w law
  have hJt := mem_of_mem_nhds hJ
  let T := fun s y => (E s y)^2 * inner ℝ (velocity μ β (e s) (h s) y) y
  let S := fun s y => 2*E s y*D s y
  let F := fun s y => weight μ β (e s) y * (E s y)^2
  let F' := fun s y => weight μ β (e s) y * (S s y+T s y)
  have hwgt (s : ℝ) : Continuous (weight (m:=m) μ β (e s)) :=
    Real.continuous_exp.comp ((ell_contDiff μ hβ).continuous.comp (normalizedRead β (e s)).continuous)
  have hFm : ∀ᶠ s in 𝓝 t,AEStronglyMeasurable (F s) Γ := by
    filter_upwards [hJ] with s hs'
    exact ((hwgt s).mul ((hE s hs').continuous.pow 2)).aestronglyMeasurable
  have het := hE t hJt
  have hsq : HasCompactSupport (fun y => (E t y)^2) := by
    rw [show (fun y => (E t y)^2)= E t * E t from funext (fun y => pow_two _)]
    exact hs.mul_right
  have hFint : Integrable (F t) Γ := ((hwgt t).mul (het.continuous.pow 2)).integrable_of_hasCompactSupport
    (hsq.mul_left)
  have hsC : Continuous (S t) := (continuous_const.mul het.continuous).mul hDt
  have hw := (velocity_C2 (d:=d) μ hβ (e t) (h t)).continuous
  have htC : Continuous (T t) := (het.continuous.pow 2).mul (hw.inner continuous_id)
  have hF'm : AEStronglyMeasurable (F' t) Γ := ((hwgt t).mul (hsC.add htC)).aestronglyMeasurable
  have hFdiff : ∀ᵐ y ∂Γ,∀ s∈J,HasDerivAt (fun r => F r y) (F' s y) s := by
    apply ae_of_all
    intro y s hsj
    have hh := (weight_time μ hβ e (h s) (he s hsj) y).mul ((hd s hsj y).pow 2)
    apply hh.congr_deriv
    dsimp [F',S,T]
    ring
  obtain ⟨_,hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hJ hFm hFint hF'm
    (by simpa only [F',T,S,Real.norm_eq_abs] using hK) hiK hFdiff
  have hEq : (fun s => ∫ y,(E s y)^2 ∂law s) =ᶠ[𝓝 t] fun s => ∫ y,F s y ∂Γ := by
    filter_upwards [hJ] with s hs'
    exact expect_density μ hb hβ (e s) (hlen s hs') _
  apply (hder.congr_of_eventuallyEq hEq).congr_deriv
  rw [← expect_density μ hb hβ (e t) (hlen t hJt) (fun y => S t y+T t y)]
  have hSi : Integrable (S t) (law t) := hsC.integrable_of_hasCompactSupport (hs.mul_left.mul_right)
  have hTi : Integrable (T t) (law t) := htC.integrable_of_hasCompactSupport (hsq.mul_right)
  have hco : (∑ i,e t i*h t i)=0 := m_perp_dot (h t) (he t hJt) (Filter.mem_of_superset hJ (fun s hs' => hlen s hs'))
  have hT := source_transport_test μ hb hβ (e t) (h t) (hlen t hJt) hco (fun y => (E t y)^2)
    (het.pow 2) hsq
  have hg (y : Y) : fderiv ℝ (fun x => (E t x)^2) y (w y) = 2*E t y*(fderiv ℝ (E t) y (w y)) := by
    rw [((het.differentiable one_ne_zero y).hasFDerivAt.pow 2).fderiv]
    simp [Nat.cast_ofNat,smul_eq_mul,mul_assoc]
  have hD : Continuous (fun y => fderiv ℝ (E t) y (w y)) := (het.continuous_fderiv (by norm_num)).clm_apply hw
  have hprod (G : Y→ℝ) (hG : Continuous G) : Integrable (fun y => E t y*G y) (law t) :=
    (het.continuous.mul hG).integrable_of_hasCompactSupport hs.mul_right
  have hT' : (∫ y,T t y ∂law t)=∫ y,2*(E t y*fderiv ℝ (E t) y (w y)) ∂law t := by
    change (∫ y,T t y ∂law t) = ∫ x,fderiv ℝ (fun y => (E t y)^2) x (w x) ∂law t at hT
    simpa only [hg,mul_assoc] using hT
  change (∫ y,S t y+T t y ∂law t) = _
  rw [integral_add hSi hTi,hT']
  dsimp only [S]
  simp_rw [mul_assoc,mul_add]
  rw [integral_const_mul,integral_const_mul,integral_add (hprod _ hDt) (hprod _ hD)]
  ring

omit [DecidableEq I] in
/-- The regularized RMS inequality also covers zero residual energy. -/
theorem rms_speed (law : Measure (V I)) (E M : V I→ℝ) (hE : MemLp E 2 law) (hM : MemLp M 2 law)
    (k : ℝ→ℝ) {t δ : ℝ} (hδ : 0<δ) (ht : k t=∫ y,(E y)^2 ∂law)
    (hd : HasDerivAt k (2*∫ y,E y*M y ∂law) t) :
    |deriv (fun s => Real.sqrt (k s+δ)) t|^2 ≤ ∫ y,(M y)^2 ∂law := by
  have h0 : 0≤k t := ht ▸ integral_nonneg (fun _ => sq_nonneg _)
  have hp : 0<k t+δ := by linarith
  have h := ((hd.add_const δ).sqrt hp.ne').deriv
  have hcs := cauchy_integral law hE hM
  rw [←ht] at hcs
  have hA := Real.sqrt_pos.mpr hp
  have hB : 0≤∫ y,(M y)^2 ∂law := integral_nonneg (fun _ => sq_nonneg _)
  have hnum : |∫ y,E y*M y ∂law| ≤ Real.sqrt (k t+δ) * Real.sqrt (∫ y,(M y)^2 ∂law) :=
    hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _))
  have heq : deriv (fun s => Real.sqrt (k s+δ)) t = (∫ y,E y*M y ∂law)/Real.sqrt (k t+δ) := by
    rw [h];ring
  rw [heq,abs_div,abs_of_pos hA]
  have hsmall := (div_le_iff₀ hA).mpr (hnum.trans_eq (mul_comm ..))
  have hsq := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hA.le) hsmall 2
  rwa [Real.sq_sqrt hB] at hsq

end
end ColdStartV13.VisitCoefficientTransportEnergy
#print axioms ColdStartV13.VisitCoefficientTransportEnergy.source_transport_test
#print axioms ColdStartV13.VisitCoefficientTransportEnergy.squared_energy
#print axioms ColdStartV13.VisitCoefficientTransportEnergy.rms_speed
