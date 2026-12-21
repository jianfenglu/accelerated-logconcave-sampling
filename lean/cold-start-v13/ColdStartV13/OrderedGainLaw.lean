import ColdStartV13.GainActualForwardClock
import ColdStartV13.GainBackward

/-! Exact distribution of the ordered two-leg local gain read, from fresh
Gaussian rows or from the same Gaussian-preserving skew clock. -/

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace Metric
open scoped Topology NNReal
open ColdStartV13.GainAngleFlow ColdStartV13.GainAngleRead
open ColdStartV13.GaussianObservationTwo ColdStartV13.GainPath ColdStartV13.GainFlow
open ColdStartV13.GainBackward ColdStartV13.GainFieldLipschitz
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.ForceContinuity

namespace ColdStartV13.OrderedGainLaw

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def verticalGain (θ u : ℝ) : Gain := (0,θ*u)
def horizontalGain (θ u : ℝ) : Gain := (u,θ)

private theorem verticalGain_deriv (θ u : ℝ) : deriv (verticalGain θ) u = (0,θ) := by
  have h : HasDerivAt (verticalGain θ) (0,θ) u := by
    have hh := (hasDerivAt_const u (0:ℝ)).prodMk ((hasDerivAt_id u).const_mul θ)
    exact hh.congr_deriv (by simp)
  exact h.deriv

private theorem horizontalGain_deriv (θ u : ℝ) : deriv (horizontalGain θ) u = (1,0) :=
  ((hasDerivAt_id u).prodMk (hasDerivAt_const u θ)).deriv

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem path_eq (v : ℝ→(E×E)→(E×E)) {C : ℝ≥0} {b : ℝ}
    (hL : ∀ t ∈ Ico 0 b, LipschitzWith C (v t)) {X Y : ℝ→(E×E)}
    (hX : ∀ t ∈ Icc 0 b, HasDerivAt X (v t (X t)) t)
    (hY : ∀ t ∈ Icc 0 b, HasDerivAt Y (v t (Y t)) t)
    (h₀ : X 0 = Y 0) :
    EqOn X Y (Icc 0 b) :=
  ODE_solution_unique_of_mem_Icc_right (s:=fun _ => Set.univ)
    (fun t ht => (hL t ht).lipschitzOnWith)
    (fun t ht => (hX t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hX t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (fun t ht => (hY t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hY t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
    h₀

set_option maxHeartbeats 800000 in
/-- Exact pushforward law for the actual two-leg local posterior read.
One need not assume identity of the scalar path and the two-row gain
transport; it follows twice from ODE uniqueness. -/
theorem v13_ordered_gain_law {U : E→ℝ} {κ a r s b e : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hbs : s < b)
    (he : 0 < e) (x : E)
    (A : ℝ→ℝ→E→E→E) (hA₀ : ∀ θ x w, A 0 θ x w = w)
    (hAC : ContDiffOn ℝ 1 (fun p : AngleState E => A p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Ioo (-b) b ×ˢ (univ : Set (ℝ×(E×E)))))
    (hPos : ∀ u ∈ Ioo (-b) b, ∀ θ, |θ| ≤ e → 0 < 1-u^2-θ^2)
    (hDt : ∀ u ∈ Ioo (-b) b, ∀ θ, |θ| ≤ e → ∀ y w,
      HasDerivAt (fun v => A v θ y w)
        (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
          (r*Real.sqrt (1-u^2-θ^2)) (y+(r*u) • A u θ y w)) u)
    (θ t : ℝ) (hθ : |θ| ≤ e) (hθb : |θ| < b) (ht : t ∈ Icc 0 s) :
    let F := scaledPotential U a
    let μ := gibbs F
    let Γ := (stdGaussian E).prod (stdGaussian E)
    let R := fun z : E×E => (orderedRead A r x z.1 z.2 t θ,A θ 0 x z.2)
    Measure.map R Γ = (pairObservationJoint μ x r t θ).fst := by
  intro F μ Γ R
  have hb : 0 < b := hs.trans hbs
  have hθ0 : |(0:ℝ)| ≤ e := by simpa using he.le
  have hθ1 : θ^2 < 1 := by
    have h := hPos 0 ⟨by linarith,hb⟩ θ hθ
    nlinarith
  let L := fun z : E×E => (z.1,A θ 0 x z.2)
  have hLim : Measurable L := by
    have hθI : θ ∈ Ioo (-b) b := abs_lt.mp hθb
    have hLC : ContDiff ℝ 1 (fun g => A θ 0 x g) := by
      rw [← contDiffOn_univ]
      have h : ContDiff ℝ 1 (fun g : E => (θ,(0:ℝ),x,g) : E→AngleState E) := by fun_prop
      exact hAC.comp h.contDiffOn (fun _ _ => ⟨hθI,mem_univ _⟩)
    exact measurable_fst.prodMk (hLC.continuous.measurable.comp measurable_snd)
  have hVert : Measure.map L Γ = (pairObservationJoint μ x r (0:ℝ) θ).fst := by
    let V := verticalGain θ
    have hV : ContDiff ℝ 1 V := contDiff_const.prodMk (contDiff_const.mul contDiff_id)
    have hVD (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : V u ∈ disk := by
      have hmul : |θ*u| ≤ |θ| := by
        rw [abs_mul,abs_of_nonneg hu.1]
        exact mul_le_of_le_one_right (abs_nonneg _) hu.2
      have hh := pow_le_pow_left₀ (abs_nonneg _) hmul 2
      simp only [sq_abs] at hh
      simpa [V,verticalGain,disk] using hh.trans_lt hθ1
    obtain ⟨P,hP₀,hPd,hPm⟩ := v13_gain_transport_from_zero hk ha hr hr1 hU hsc hLip x₀ hmode
      x V hV (by norm_num : (0:ℝ) < 1) hVD (by simp [V,verticalGain])
    let B := fun (z : E×E) (u : ℝ) => (z.1,A (θ*u) 0 x z.2)
    have hB₀ (z : E×E) : B z 0 = z := by simp [B,hA₀]
    have hB (z : E×E) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
        HasDerivAt (B z) (actualVelocity μ F r x V u (B z u)) u := by
      have hmul : |θ*u| < b := by
        rw [abs_mul,abs_of_nonneg hu.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) hu.2).trans_lt hθb
      have hd := ((hDt (θ*u) (abs_lt.mp hmul) 0 hθ0 x z.2).scomp u
        ((hasDerivAt_id u).const_mul θ))
      have hh := (hasDerivAt_const u z.1).prodMk hd
      simpa [B,V,actualVelocity,pairForce,verticalGain,verticalGain_deriv,radius,
        smul_smul,mul_comm,mul_left_comm,mul_assoc] using hh
    have hVL (u : ℝ) (hu : u ∈ Ico (0:ℝ) 1) :
        LipschitzWith (2* ‖r‖₊^2 * ⟨a,ha.le⟩ * ‖((0:ℝ),θ)‖₊)
          (actualVelocity μ F r x V u) := by
      have hdu : deriv V u = (0,θ) := verticalGain_deriv θ u
      unfold actualVelocity
      simp only [hdu]
      exact v13_gainField_space_uniform hk ha hr hr1 hU hsc hLip x₀ hmode x
        (hVD u (Ico_subset_Icc_self hu)) ((0:ℝ),θ)
    have hEq (z : E×E) : P z 1 = L z := by
      have hh := path_eq (actualVelocity μ F r x V) hVL
        (fun u hu => hPd z u hu) (hB z) ((hP₀ z).trans (hB₀ z).symm)
        (right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
      simpa [B,L] using hh
    rw [← funext hEq]
    simpa [V,verticalGain] using hPm 1 (right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
  let c := (s+b)/2
  have hc1 : s < c := by dsimp [c]; linarith
  have hc2 : c < b := by dsimp [c]; linarith
  have hc0 : 0 < c := hs.trans hc1
  let H := horizontalGain θ
  have hHC : ContDiff ℝ 1 H := contDiff_id.prodMk contDiff_const
  have hHI (u : ℝ) (hu : u ∈ Icc (-c) c) : H u ∈ disk := by
    have h := hPos u ⟨by linarith [hu.1],hu.2.trans_lt hc2⟩ θ hθ
    change u^2+θ^2 < 1
    linarith
  obtain ⟨P,hPd,hPm⟩ := v13_gain_law_transport hk ha hr hr1 hU hsc hLip x₀ hmode
    x H hHC (show -c < c by linarith) hHI
  let D := fun (z : E×E) (u : ℝ) => (A u θ (x+(r*θ) • z.2) z.1,z.2)
  have hD₀ (z : E×E) : D z 0 = z := by simp [D,hA₀]
  have hD (z : E×E) (u : ℝ) (hu : u ∈ Icc 0 s) :
      HasDerivAt (D z) (actualVelocity μ F r x H u (D z u)) u := by
    have h := (hDt u ⟨by linarith [hu.1],hu.2.trans_lt hbs⟩ θ hθ (x+(r*θ) • z.2) z.1).prodMk
      (hasDerivAt_const u z.2)
    simpa [D,H,horizontalGain,horizontalGain_deriv,actualVelocity,pairForce,radius,smul_add,
      smul_smul,add_assoc,add_left_comm,add_comm,sub_sub] using h
  have hHL (u : ℝ) (hu : u ∈ Ico 0 s) :
      LipschitzWith (2* ‖r‖₊^2 * ⟨a,ha.le⟩ * ‖((1:ℝ),(0:ℝ))‖₊)
        (actualVelocity μ F r x H u) := by
    have hdu : deriv H u = (1,0) := horizontalGain_deriv θ u
    unfold actualVelocity
    simp only [hdu]
    exact v13_gainField_space_uniform hk ha hr hr1 hU hsc hLip x₀ hmode x
      (hHI u ⟨by linarith [hu.1],hu.2.le.trans hc1.le⟩) ((1:ℝ),(0:ℝ))
  have h0I : (0:ℝ) ∈ Ioo (-c) c := ⟨by linarith,hc0⟩
  have hEq (z : E×E) : P t ((P 0).symm z) = D z t := path_eq (actualVelocity μ F r x H)
    hHL (fun u hu => hPd u ⟨by linarith [hu.1],hu.2.trans_lt hc1⟩ ((P 0).symm z))
    (hD z) (((P 0).apply_symm_apply z).trans (hD₀ z).symm) ht
  have hDlaw : Measure.map (fun z => D z t) (pairObservationJoint μ x r 0 θ).fst =
      (pairObservationJoint μ x r t θ).fst := by
    rw [← funext hEq]
    exact hPm 0 h0I t ⟨by linarith [ht.1],ht.2.trans_lt hc1⟩
  have hDm : Measurable (fun z => D z t) := by
    have hTI : t ∈ Ioo (-b) b := ⟨by linarith [ht.1],ht.2.trans_lt hbs⟩
    have hC' : ContDiff ℝ 1 (fun z : E×E => A t θ (x+(r*θ) • z.2) z.1) := by
      rw [← contDiffOn_univ]
      have h : ContDiff ℝ 1 (fun z : E×E => (t,θ,x+(r*θ) • z.2,z.1) : (E×E)→AngleState E) := by
        fun_prop
      exact hAC.comp h.contDiffOn (fun _ _ => ⟨hTI,mem_univ _⟩)
    exact hC'.continuous.measurable.prodMk measurable_snd
  have hR : R = (fun z => D z t) ∘ L := rfl
  rw [hR,← Measure.map_map hDm hLim,hVert,hDlaw]

/-- First identity in (curvature-mixing) without a C² prior. The
posterior observations themselves supply the exact disintegration. -/
theorem pair_gain_force_tower_c1 (μ : Measure E) [IsProbabilityMeasure μ] (F : E→ℝ)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F)) (x : E) {r : ℝ} (hr : 0 < r)
    (g : Gain) (hg : g ∈ disk) :
    (∫ z, pairForce μ F r x g z ∂(pairObservationJoint μ x r g.1 g.2).fst) =
      meanForce μ F r x := by
  let ν := (pairObservationJoint μ x r g.1 g.2).fst
  let κ := pairPosteriorKernel μ x r g.1 g.2
  let : IsProbabilityMeasure (pairObservationJoint μ x r g.1 g.2) :=
    pairObservation_probability μ x hr g.1 g.2
  let : IsMarkovKernel κ := pairPosteriorKernel_markov μ x hr hg
  have hBase : (ν ⊗ₘ κ).snd = ColdStartV13.GaussianConvolution.posterior μ r x := by
    rw [← pairObservationJoint_disintegrates μ x hr hg]
    exact pairObservation_snd μ x r g.1 g.2
  have hScale : noiseScale g.1 g.2 = radius g := by
    unfold noiseScale gainNorm radius
    rw [Real.sq_sqrt (by positivity)]
  have hPost := pairPosteriorKernel_apply μ x r g.1 g.2
  simp_rw [hScale] at hPost
  exact revealedForce_tower μ F hL ν κ hr x
    (fun z : E×E => x+r • (g.1 • z.1+g.2 • z.2)) hBase hPost

omit [BorelSpace E] in
/-- A Gaussian-preserving skew slice does not change the exact
two-row observation law when placed before the ordered gain read. -/
theorem ordered_law_after_preserving_map (μ : Measure E) (x : E) (r θ t : ℝ)
    (A : ℝ→ℝ→E→E→E) (Ψ : E×E→E×E)
    (hΨm : AEMeasurable Ψ ((stdGaussian E).prod (stdGaussian E)))
    (hΨ : Measure.map Ψ ((stdGaussian E).prod (stdGaussian E)) =
      (stdGaussian E).prod (stdGaussian E))
    (hA : Measurable (fun z : E×E => (orderedRead A r x z.1 z.2 t θ,A θ 0 x z.2)))
    (hR : Measure.map (fun z : E×E => (orderedRead A r x z.1 z.2 t θ,A θ 0 x z.2))
      ((stdGaussian E).prod (stdGaussian E)) = (pairObservationJoint μ x r t θ).fst) :
    Measure.map (fun z : E×E => (orderedRead A r x (Ψ z).1 (Ψ z).2 t θ,A θ 0 x (Ψ z).2))
      ((stdGaussian E).prod (stdGaussian E)) = (pairObservationJoint μ x r t θ).fst := by
  let Γ := (stdGaussian E).prod (stdGaussian E)
  let B := fun z : E×E => (orderedRead A r x z.1 z.2 t θ,A θ 0 x z.2)
  change Measure.map (B ∘ Ψ) Γ = _
  rw [← AEMeasurable.map_map_of_aemeasurable hA.aemeasurable hΨm,hΨ]
  exact hR

/-- Actual mean force on the ordered read after any Gaussian-preserving
skew slice. Under the exact transport law, no unproved regularity of
the test or moment assumption is needed for this vector identity. -/
theorem ordered_force_tower_after_preserving_map (μ : Measure E) [IsProbabilityMeasure μ]
    (F : E→ℝ) {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (x : E) {r : ℝ} (hr : 0 < r) (θ t : ℝ) (hg : (t,θ) ∈ disk)
    (A : ℝ→ℝ→E→E→E) (Ψ : E×E→E×E)
    (hΨm : AEMeasurable Ψ ((stdGaussian E).prod (stdGaussian E)))
    (hΨ : Measure.map Ψ ((stdGaussian E).prod (stdGaussian E)) =
      (stdGaussian E).prod (stdGaussian E))
    (hA : Measurable (fun z : E×E => (orderedRead A r x z.1 z.2 t θ,A θ 0 x z.2)))
    (hR : Measure.map (fun z : E×E => (orderedRead A r x z.1 z.2 t θ,A θ 0 x z.2))
      ((stdGaussian E).prod (stdGaussian E)) = (pairObservationJoint μ x r t θ).fst) :
    (∫ z, orderedForce A (meanForce μ F) r x (Ψ z).1 (Ψ z).2 t θ
      ∂((stdGaussian E).prod (stdGaussian E))) = meanForce μ F r x := by
  let Γ := (stdGaussian E).prod (stdGaussian E)
  let B := fun z : E×E => (orderedRead A r x (Ψ z).1 (Ψ z).2 t θ,A θ 0 x (Ψ z).2)
  have hBM : AEMeasurable B Γ := hA.comp_aemeasurable hΨm
  have hbl : Measure.map B Γ = (pairObservationJoint μ x r t θ).fst :=
    ordered_law_after_preserving_map μ x r θ t A Ψ hΨm hΨ hA hR
  have hC : Continuous (pairForce μ F r x (t,θ)) := by
    rw [continuous_iff_continuousAt]
    intro y
    have h := pairForce_continuousAt μ hL hr x ((t,θ),y) hg
    exact h.comp (continuous_const.prodMk continuous_id).continuousAt
  have hAt (z : E×E) : orderedForce A (meanForce μ F) r x (Ψ z).1 (Ψ z).2 t θ =
      pairForce μ F r x (t,θ) (B z) := by
    simp [orderedForce,pairForce,radius,shiftedCenter,B,smul_add,smul_smul,
      add_assoc,add_comm,sub_sub]
  simp_rw [hAt]
  rw [← integral_map hBM hC.stronglyMeasurable.aestronglyMeasurable,hbl]
  exact pair_gain_force_tower_c1 μ F hL x hr (t,θ) hg

end
end ColdStartV13.OrderedGainLaw
