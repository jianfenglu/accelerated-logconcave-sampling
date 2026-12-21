import ColdStartV13.SobolevConvolutionL2

/-!
# Density of smooth compact tests on compactly supported weighted Sobolev data

A positive continuous density and ambient Haar measure are equivalent
on fixed compact supports, with quantitative two-sided comparisons.
One common compact mollifier approximates both a function and its genuine
distributional derivative in that weighted L² norm.
-/

namespace ColdStartV13.WeightedCompactSobolev

open MeasureTheory Filter Set
open ColdStartV13.WeakSquareRootMollifier ColdStartV13.SobolevConvolutionL2
open scoped ENNReal NNReal Topology Convolution ContDiff Pointwise

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "𝓁" => (volume : Measure E)
local notation "H" => E →L[ℝ] ℝ

def weightedHaar (w : E → ℝ) : Measure E :=
  (𝓁).withDensity (fun x => ENNReal.ofReal (w x))

/-- Weighted and ambient Haar a.e. classes agree for positive density. -/
theorem haar_ac_weightedHaar {w : E → ℝ} (hw : Continuous w) (hw₀ : ∀ x, 0 < w x) :
    𝓁 ≪ weightedHaar w :=
  withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun x => ENNReal.ofReal_ne_zero_iff.mpr (hw₀ x))

private theorem compact_weight_comparison {w : E → ℝ} (hw : Continuous w) (hw₀ : ∀ x, 0 < w x)
    {K : Set E} (hK : IsCompact K) (h0 : 0 ∈ K) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (𝓁).restrict K ≤ ENNReal.ofReal a • (weightedHaar w).restrict K ∧
      (weightedHaar w).restrict K ≤ ENNReal.ofReal b • (𝓁).restrict K := by
  obtain ⟨z,hz,hzm⟩ := hK.exists_isMinOn ⟨0,h0⟩ hw.continuousOn
  obtain ⟨y,hy,hym⟩ := hK.exists_isMaxOn ⟨0,h0⟩ hw.continuousOn
  have hz₀ := hw₀ z
  let c := ENNReal.ofReal (w z)
  have hc : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hz₀
  have hcT : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hforward : c • (𝓁).restrict K ≤ (weightedHaar w).restrict K := by
    rw [weightedHaar, restrict_withDensity hK.measurableSet, ← withDensity_const]
    apply withDensity_mono
    change ∀ᵐ x ∂(𝓁).restrict K, c ≤ ENNReal.ofReal (w x)
    rw [ae_restrict_iff' hK.measurableSet]
    exact Eventually.of_forall fun x hx => ENNReal.ofReal_le_ofReal (hzm hx)
  have hInv : ENNReal.ofReal ((w z)⁻¹) = c⁻¹ := ENNReal.ofReal_inv_of_pos hz₀
  refine ⟨(w z)⁻¹,w y,inv_pos.mpr hz₀,hw₀ y,?_,?_⟩
  · rw [hInv]
    have h : c⁻¹ • (c • (𝓁).restrict K) ≤ c⁻¹ • (weightedHaar w).restrict K := by
      gcongr
    rwa [smul_smul,ENNReal.inv_mul_cancel hc hcT,one_smul] at h
  · rw [weightedHaar, restrict_withDensity hK.measurableSet, ← withDensity_const]
    apply withDensity_mono
    change ∀ᵐ x ∂(𝓁).restrict K, ENNReal.ofReal (w x) ≤ ENNReal.ofReal (w y)
    rw [ae_restrict_iff' hK.measurableSet]
    exact Eventually.of_forall fun x hx => ENNReal.ofReal_le_ofReal (hym hx)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem indicator_eq_of_support {F : Type*} [Zero F] {u : E → F} {K : Set E}
    (hu : Function.support u ⊆ K) : K.indicator u = u := by
  classical
  funext x
  by_cases hx : x ∈ K
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx]
    exact (Function.notMem_support.mp (fun h => hx (hu h))).symm

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem energy_eq_restrict {F : Type*} [NormedAddCommGroup F]
    {μ : Measure E} {u : E → F} {K : Set E} (hK : MeasurableSet K)
    (hu : Function.support u ⊆ K) : energy μ u = energy (μ.restrict K) u := by
  classical
  unfold energy
  rw [← lintegral_indicator hK]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx,Function.notMem_support.mp (fun h => hx (hu h))]
    simp

/-- Positive continuous weights on a fixed compact support give the same
square-integrable functions as Haar. -/
theorem memLp_two_haar_of_compact_weighted {F : Type*} [NormedAddCommGroup F] {w : E → ℝ}
    (hw : Continuous w) (hw₀ : ∀ x, 0 < w x) {u : E → F}
    (hu : MemLp u 2 (weightedHaar w)) (hS : HasCompactSupport u) :
    MemLp u 2 𝓁 := by
  let K := insert 0 (tsupport u)
  have hK : IsCompact K := hS.isCompact.insert _
  have h0 : 0 ∈ K := by simp [K]
  obtain ⟨a,_,_,_,hBound,_⟩ := compact_weight_comparison hw hw₀ hK h0
  have hSupp : Function.support u ⊆ K := subset_closure.trans (subset_insert _ _)
  have hi := ((hu.mono_measure (Measure.restrict_le_self (s := K))).of_measure_le_smul
    ENNReal.ofReal_ne_top hBound)
  rw [← indicator_eq_of_support hSupp]
  exact (memLp_indicator_iff_restrict hK.measurableSet).2 hi

/-- Compact support on a fixed set lets the weighted error be controlled
by the corresponding unweighted error by one finite constant. -/
theorem compact_weighted_energy_le {F : Type*} [NormedAddCommGroup F] {w : E → ℝ}
    (hw : Continuous w) (hw₀ : ∀ x, 0 < w x) {K : Set E}
    (hK : IsCompact K) (h0 : 0 ∈ K) :
    ∃ b > 0, ∀ u : E → F, Function.support u ⊆ K →
      energy (weightedHaar w) u ≤ ENNReal.ofReal b * energy 𝓁 u := by
  obtain ⟨_,b,_,hb,_,hcmp⟩ := compact_weight_comparison hw hw₀ hK h0
  refine ⟨b,hb,fun u hu => ?_⟩
  rw [energy_eq_restrict hK.measurableSet hu,energy_eq_restrict (μ := 𝓁) hK.measurableSet hu]
  refine (lintegral_mono' hcmp le_rfl).trans_eq ?_
  rw [lintegral_smul_measure,smul_eq_mul]
  rfl

private theorem bump_probability {r : ℝ} (hr : 0 < r) :
    ∃ k : E → ℝ, ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧ (∀ x, 0 ≤ k x) ∧
      Function.support k ⊆ Metric.ball 0 r ∧
      IsProbabilityMeasure (weightedHaar k) ∧
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ weightedHaar k ≤ C • 𝓁 := by
  let b : ContDiffBump (0:E) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let k := b.normed (𝓁)
  have hk := b.continuous_normed (μ := 𝓁)
  have hkc := b.hasCompactSupport_normed (μ := 𝓁)
  have hk₀ := b.nonneg_normed (μ := 𝓁)
  have hS : Function.support k = Metric.ball 0 r := b.support_normed_eq
  have hP : IsProbabilityMeasure (weightedHaar k) := ⟨by
    rw [weightedHaar,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal b.integrable_normed (Eventually.of_forall hk₀),
      b.integral_normed]
    simp⟩
  let K := insert 0 (tsupport k)
  have hK := hkc.isCompact.insert (0 : E)
  obtain ⟨y,_,hy⟩ := hK.exists_isMaxOn (by exact ⟨0,mem_insert _ _⟩) hk.continuousOn
  refine ⟨k,b.contDiff_normed,hkc,hk₀,hS.subset,hP,ENNReal.ofReal (k y),
    ENNReal.ofReal_ne_top,?_⟩
  rw [weightedHaar,← withDensity_const]
  apply withDensity_mono
  exact Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (by
    by_cases hx : x ∈ K
    · exact hy hx
    have hz := Function.notMem_support.mp (fun h => hx ((subset_insert _ _)
      (subset_closure h)))
    rw [hz]
    exact hk₀ _)

private theorem convolution_eq_weightedAverage {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {u : E → F} {k : E → ℝ}
    (hk : Continuous k) (hkn : ∀ x, 0 ≤ k x) (y : E) :
    (u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, 𝓁] k) y =
      ∫ x, u (y-x) ∂(weightedHaar k) := by
  rw [← convolution_flip,weightedHaar,integral_withDensity_eq_integral_toReal_smul₀
    hk.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [convolution_def,ContinuousLinearMap.flip_flip,ENNReal.toReal_ofReal (hkn _)]
  rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
private theorem diff_support {F : Type*} [AddGroup F] {a b : E → F} {K : Set E}
    (ha : Function.support a ⊆ K) (hb : Function.support b ⊆ K) :
    Function.support (fun x => a x-b x) ⊆ K := by
  intro x hx
  contrapose! hx
  exact Function.notMem_support.mpr (by
    rw [Function.notMem_support.mp (fun h => hx (ha h)),
      Function.notMem_support.mp (fun h => hx (hb h)),sub_zero])

/-- Compactly supported weighted Sobolev data have smooth compact
approximants with both function and weak derivative close in the true
weighted L² norm; nonnegativity, if present a.e., is preserved. -/
theorem weak_compact_smooth_approx {w f : E → ℝ} {D : E → H}
    (hw : Continuous w) (hw₀ : ∀ x, 0 < w x) (hD : HasWeakFDeriv f D)
    (hf : MemLp f 2 (weightedHaar w)) (hD2 : MemLp D 2 (weightedHaar w))
    (hfs : HasCompactSupport f) (hDs : HasCompactSupport D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ((∀ᵐ x ∂(weightedHaar w), 0 ≤ f x) → (∀ x, 0 ≤ g x)) ∧
      energy (weightedHaar w) (fun x => g x - f x) ≤ ENNReal.ofReal ε ∧
      energy (weightedHaar w) (fun x => fderiv ℝ g x - D x) ≤ ENNReal.ofReal ε := by
  let K := insert 0 ((tsupport f ∪ tsupport D) + Metric.closedBall (0:E) 1)
  have hK : IsCompact K := ((hfs.isCompact.union hDs.isCompact).add
    (isCompact_closedBall _ _)).insert _
  have h0 : 0 ∈ K := by simp [K]
  obtain ⟨b,hb,hWb⟩ := compact_weighted_energy_le (F := ℝ) hw hw₀ hK h0
  obtain ⟨c,hc,hWc⟩ := compact_weighted_energy_le (F := H) hw hw₀ hK h0
  let δ := ε/(b+c+1)
  have hδ : 0 < δ := by positivity
  have hbc : 0 < b+c+1 := by positivity
  obtain ⟨r,hr,hR⟩ := small_radius_average_L2 (memLp_two_haar_of_compact_weighted hw hw₀ hf hfs) hδ
  obtain ⟨s,hs,hS⟩ := small_radius_average_L2 (memLp_two_haar_of_compact_weighted hw hw₀ hD2 hDs) hδ
  let t := min (min r s) 1
  have ht : 0 < t := lt_min (lt_min hr hs) zero_lt_one
  have htr : t ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hts : t ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  have ht1 : t ≤ 1 := min_le_right _ _
  obtain ⟨k,hk,hks,hk₀,hkt,hP,C,hC,hCk⟩ := bump_probability (E := E) ht
  let ν := weightedHaar k
  let : IsProbabilityMeasure ν := hP
  have hνs : ∀ᵐ z ∂ν, z ∈ Metric.ball (0:E) t := by
    rw [show ν = (𝓁).withDensity (fun z => ENNReal.ofReal (k z)) by rfl,
      ae_withDensity_iff hk.continuous.measurable.ennreal_ofReal]
    exact Eventually.of_forall fun z hz => hkt (Function.mem_support.mpr
      fun hz' => hz (by simp [hz']))
  have hνr : ∀ᵐ z ∂ν, ‖z‖ < r :=
    hνs.mono fun z hz => ((mem_ball_zero_iff.mp hz)).trans_le htr
  have hνs' : ∀ᵐ z ∂ν, ‖z‖ < s :=
    hνs.mono fun z hz => ((mem_ball_zero_iff.mp hz)).trans_le hts
  let g := f ⋆[ContinuousLinearMap.mul ℝ ℝ, 𝓁] k
  have hg : ContDiff ℝ ∞ g :=
    hks.contDiff_convolution_right _ hD.1 hk
  have hgs : HasCompactSupport g := hfs.convolution _ hks
  have hgEq (x : E) : g x = ∫ z, f (x-z) ∂ν := by
    dsimp only [g]
    rw [show ContinuousLinearMap.mul ℝ ℝ = (ContinuousLinearMap.lsmul ℝ ℝ).flip by
      apply ContinuousLinearMap.ext
      intro a
      apply ContinuousLinearMap.ext
      intro b
      change a*b = b*a
      ring]
    exact convolution_eq_weightedAverage hk.continuous hk₀ x
  have hDEq (x : E) : fderiv ℝ g x = ∫ z, D (x-z) ∂ν :=
    (fderiv_convolution_of_weak hD hk hks x).trans
      (convolution_eq_weightedAverage hk.continuous hk₀ x)
  have hR₁ : energy 𝓁 (fun x => g x - f x) ≤ ENNReal.ofReal δ := by
    simp_rw [hgEq]
    exact hR ν hC hCk hνr
  have hS₁ : energy 𝓁 (fun x => fderiv ℝ g x - D x) ≤ ENNReal.ofReal δ := by
    simp_rw [hDEq]
    exact hS ν hC hCk hνs'
  have hfK : Function.support f ⊆ K := by
    intro x hx
    apply subset_insert
    exact ⟨x,Or.inl (subset_closure hx),0,by simp,by simp⟩
  have hDK : Function.support D ⊆ K := by
    intro x hx
    apply subset_insert
    exact ⟨x,Or.inr (subset_closure hx),0,by simp,by simp⟩
  have hk1 : Function.support k ⊆ Metric.closedBall (0:E) 1 :=
    hkt.trans ((Metric.ball_subset_closedBall).trans (Metric.closedBall_subset_closedBall ht1))
  have hgK : Function.support g ⊆ K :=
    (support_convolution_subset _).trans ((add_subset_add
      (subset_closure.trans subset_union_left) hk1).trans (subset_insert _ _))
  have hDgK : Function.support (fderiv ℝ g) ⊆ K := by
    rw [funext (fderiv_convolution_of_weak hD hk hks)]
    exact (support_convolution_subset _).trans ((add_subset_add
      (subset_closure.trans subset_union_right) hk1).trans (subset_insert _ _))
  refine ⟨g,hg,hgs,?_,?_,?_⟩
  · intro hnon x
    rw [hgEq]
    apply integral_nonneg_of_ae
    have hh := (haar_ac_weightedHaar hw hw₀).ae_le hnon
    exact (withDensity_absolutelyContinuous 𝓁 _).ae_le
      (((𝓁).measurePreserving_sub_left x).quasiMeasurePreserving.ae hh)
  · refine (hWb _ (diff_support hgK hfK)).trans
      ((show ENNReal.ofReal b * energy 𝓁 (fun x => g x - f x) ≤
          ENNReal.ofReal b * ENNReal.ofReal δ by gcongr).trans ?_)
    rw [← ENNReal.ofReal_mul hb.le]
    exact ENNReal.ofReal_le_ofReal (by
      dsimp [δ]
      rw [← mul_div_assoc,div_le_iff₀ hbc]
      nlinarith)
  · refine (hWc _ (diff_support hDgK hDK)).trans
      ((show ENNReal.ofReal c * energy 𝓁 (fun x => fderiv ℝ g x - D x) ≤
          ENNReal.ofReal c * ENNReal.ofReal δ by gcongr).trans ?_)
    rw [← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_le_ofReal (by
      dsimp [δ]
      rw [← mul_div_assoc,div_le_iff₀ hbc]
      nlinarith)


end

end ColdStartV13.WeightedCompactSobolev
