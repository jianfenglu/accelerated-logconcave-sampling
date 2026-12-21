import ColdStartV13.GainFlowInverseDerivative
import ColdStartV13.GainMovingTest
import ColdStartV13.GainFlowJoint
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real


/-! Smooth compact tests separate probability measures in finite dimensions. -/

open MeasureTheory Set Filter Metric
open scoped Topology

namespace ColdStartV13.GainSmoothMeasureExt

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

omit [MeasurableSpace W] [BorelSpace W] in
/-- Continuous compactly supported tests admit uniformly close smooth
compactly supported approximants. -/
theorem smooth_compact_approx (f : W → ℝ) (hf : Continuous f)
    (hfs : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : W → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ ∀ z, ‖f z-g z‖ ≤ ε := by
  have hft : Tendsto f (cocompact W) (𝓝 0) := by
    have h : f =ᶠ[cocompact W] 0 := by
      rwa [hasCompactSupport_iff_eventuallyEq,Filter.coclosedCompact_eq_cocompact] at hfs
    exact tendsto_const_nhds.congr' h.symm
  obtain ⟨g,hg,hAp⟩ := (hf.uniformContinuous_of_tendsto_cocompact hft).exists_contDiff_dist_le hε
  obtain ⟨R,hR⟩ := hfs.isBounded.subset_closedBall (0:W)
  let M := max 1 R
  let χ : ContDiffBump (0:W) := ⟨M,M+1,zero_lt_one.trans_le (le_max_left ..),by linarith⟩
  let G := fun z => χ z*g z
  have hGF (z : W) : χ z*f z = f z := by
    by_cases hz : z ∈ tsupport f
    · have hh : z ∈ closedBall (0:W) χ.rIn :=
        (closedBall_subset_closedBall (le_max_right ..)) (hR hz)
      rw [χ.one_of_mem_closedBall hh,one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  refine ⟨G,χ.contDiff.mul (hg.of_le (by norm_num)),
    χ.hasCompactSupport.mul_right,fun z => ?_⟩
  change ‖f z-χ z*g z‖ ≤ ε
  rw [← hGF z,← mul_sub,norm_mul,Real.norm_of_nonneg χ.nonneg]
  have hd := hAp z
  rw [dist_comm,dist_eq_norm] at hd
  exact (mul_le_mul χ.le_one hd.le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Equality of all compactly supported C¹ test integrals determines a
probability measure on a finite-dimensional normed space. -/
theorem probability_ext_smooth_compact (μ ν : Measure W)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ φ : W → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ z, φ z ∂μ) = ∫ z, φ z ∂ν) : μ = ν := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨g,hg,hgs,hfg⟩ := smooth_compact_approx f f.continuous f.hasCompactSupport
    (by positivity : 0 < ε/2)
  have hI (ω : Measure W) [IsProbabilityMeasure ω] :
      ‖(∫ z, f z ∂ω)-(∫ z, g z ∂ω)‖ ≤ ε/2 := by
    have hfi : Integrable (fun z : W => f z) ω :=
      f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
    have hgi : Integrable (fun z : W => g z) ω :=
      hg.continuous.integrable_of_hasCompactSupport hgs
    rw [← integral_sub hfi hgi]
    simpa using norm_integral_le_of_norm_le_const (μ:=ω) (Filter.Eventually.of_forall hfg)
  rw [show (∫ z, f z ∂μ)-(∫ z, f z ∂ν) =
      ((∫ z, f z ∂μ)-(∫ z, g z ∂μ))-((∫ z, f z ∂ν)-(∫ z, g z ∂ν)) by rw [h g hg hgs]; ring]
  exact ((norm_sub_le _ _).trans (add_le_add (hI μ) (hI ν))).trans_eq (by ring)

end
end ColdStartV13.GainSmoothMeasureExt
/-!
# Smooth backward characteristics for the compact-time ODE

A time-preserving lift of a spatial flow has an invertible block
triangular derivative. Local inverse regularity of that lift gives
the joint regularity of the backward flow.
-/

open Set Filter
open scoped NNReal Topology

namespace ColdStartV13.GainBackward

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] [CompleteSpace W]

private local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace

omit [CompleteSpace W] in
/-- Invertibility of the derivative of a time-preserving lift follows from
invertibility of the spatial derivative, without a separate time-block
calculation. -/
theorem lifted_derivative_bijective (g : ℝ → W → W) (p : ℝ×W)
    {L : (ℝ×W) →L[ℝ] (ℝ×W)} {J : W→L[ℝ]W}
    (hL : HasFDerivAt (fun q : ℝ×W => (q.1,g q.1 q.2)) L p)
    (hJ : HasFDerivAt (g p.1) J p.2) (hI : Function.Injective J) :
    Function.Bijective L := by
  let P := fun q : ℝ×W => (q.1,g q.1 q.2)
  let A := ContinuousLinearMap.fst ℝ ℝ W
  let B : W →L[ℝ] ℝ×W := ContinuousLinearMap.inr ℝ ℝ W
  have hA : A.comp L = A := by
    have h := A.hasFDerivAt.comp p hL
    exact h.unique hasFDerivAt_fst
  have hB : L.comp B = (0 : W →L[ℝ] ℝ).prod J := by
    let j : W → ℝ×W := fun w => (p.1,w)
    have hj : HasFDerivAt j B p.2 := hasFDerivAt_prodMk_right p.1 p.2
    have hP : HasFDerivAt P L (j p.2) := hL
    have h := hP.comp p.2 hj
    have hh := (hasFDerivAt_const p.1 p.2).prodMk hJ
    exact h.unique hh
  have h₀ (q : ℝ×W) (hq : L q = 0) : q = 0 := by
    have hf : q.1 = 0 := by
      have h := congrFun (congrArg DFunLike.coe hA) q
      change (L q).1 = q.1 at h
      rw [hq] at h
      exact h.symm
    have hq' : q = B q.2 := by apply Prod.ext <;> simp [B,hf]
    have hh := congrFun (congrArg DFunLike.coe hB) q.2
    have hs : J q.2 = 0 := by
      have h := congrArg Prod.snd hh
      change (L (B q.2)).2 = J q.2 at h
      rw [← hq',hq] at h
      exact h.symm
    apply Prod.ext
    · exact hf
    · exact hI (hs.trans (map_zero J).symm)
  have hLinj : Function.Injective L := by
    intro p q he
    exact sub_eq_zero.mp (h₀ _ (by rw [map_sub,he,sub_self]))
  exact ⟨hLinj, (LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mp hLinj⟩

/-- A family of spatial equivalences with invertible derivatives has a
jointly C¹ inverse whenever its joint forward flow is C¹. -/
theorem inverse_family_contDiffOn (S : Set ℝ) (hS : IsOpen S)
    (e : ℝ → W ≃ W)
    (hE : ContDiffOn ℝ 1 (fun p : ℝ×W => e p.1 p.2) (S ×ˢ Set.univ))
    (hJ : ∀ t ∈ S, ∀ x, ∃ J : W→L[ℝ]W,
      HasFDerivAt (e t) J x ∧ Function.Injective J) :
    ContDiffOn ℝ 1 (fun p : ℝ×W => (e p.1).symm p.2) (S ×ˢ Set.univ) := by
  let P : ℝ×W → ℝ×W := fun p => (p.1,e p.1 p.2)
  let Q : ℝ×W → ℝ×W := fun p => (p.1,(e p.1).symm p.2)
  let C : Set (ℝ×W) := S ×ˢ Set.univ
  have hC : IsOpen C := hS.prod isOpen_univ
  have hPC : ContDiffOn ℝ 1 P C := contDiff_fst.contDiffOn.prodMk hE
  have hQP (p : ℝ×W) : Q (P p) = p := by simp [P,Q]
  have hPQ (p : ℝ×W) : P (Q p) = p := by simp [P,Q]
  have hInj : Function.Injective P := fun p q h => by rw [← hQP p,h,hQP q]
  intro q hq
  let p := Q q
  have hp : p ∈ C := ⟨hq.1,trivial⟩
  have hPC' : ContDiffAt ℝ 1 P p := (hPC p hp).contDiffAt (hC.mem_nhds hp)
  have hP := (hPC'.differentiableAt (by norm_num)).hasFDerivAt
  obtain ⟨J,hJd,hJi⟩ := hJ p.1 hp.1 p.2
  have hBij := lifted_derivative_bijective (fun t z => e t z) p hP hJd hJi
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ P p)
    (LinearMap.ker_eq_bot.mpr hBij.1) (LinearMap.range_eq_top.mpr hBij.2)
  have hDer : HasFDerivAt P (L : (ℝ×W) →L[ℝ] (ℝ×W)) p := hP
  have hstrict := hPC'.hasStrictFDerivAt' hDer (by norm_num)
  let R := hPC'.localInverse hDer (by norm_num)
  have hR : ContDiffAt ℝ 1 R (P p) := hPC'.to_localInverse hDer (by norm_num)
  have hR' : ∀ᶠ z in 𝓝 (P p), P (R z) = z := hstrict.eventually_right_inverse
  have hEq : Q =ᶠ[𝓝 (P p)] R := by
    filter_upwards [hR'] with z hz
    exact hInj ((hPQ z).trans hz.symm)
  have hh := hR.congr_of_eventuallyEq hEq
  rw [show P p = q from hPQ q] at hh
  exact (contDiff_snd.contDiffAt.comp q hh).contDiffWithinAt

section Nondegeneracy

private local instance : NormedAddCommGroup (W→L[ℝ]W) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (W→L[ℝ]W) := ContinuousLinearMap.toNormedSpace

omit [FiniteDimensional ℝ W] [CompleteSpace W] in
/-- The finite-dimensional linear variational equation preserves
invertibility of its initial identity matrix. -/
theorem linear_variation_injective {a b : ℝ} {K : ℝ≥0}
    (A J : ℝ → W→L[ℝ]W) (hK : ∀ t ∈ Icc a b, ‖A t‖ ≤ K)
    (hJ₀ : J a = ContinuousLinearMap.id ℝ W)
    (hJ : ∀ t ∈ Icc a b, HasDerivWithinAt J ((A t).comp (J t)) (Icc a b) t)
    (t : ℝ) (ht : t ∈ Icc a b) : Function.Injective (J t) := by
  intro w z he
  let u := w-z
  let α := fun s : ℝ => J s u
  have hC (s : ℝ) (hs : s ∈ Icc a t) :
      HasDerivWithinAt α (A s (α s)) (Icc a t) s :=
    (ContinuousLinearMap.apply ℝ W u).hasFDerivAt.comp_hasDerivWithinAt s
      ((hJ s (Icc_subset_Icc_right ht.2 hs)).mono (Icc_subset_Icc_right ht.2))
  have h0 : α t = 0 := by dsimp [α,u]; rw [map_sub,he,sub_self]
  have hL (s : ℝ) (hs : s ∈ Ioc a t) : LipschitzOnWith K (A s) Set.univ := by
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro y x
    simp only [dist_eq_norm,← map_sub]
    exact ((A s).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (hK s ⟨hs.1.le,hs.2.trans ht.2⟩) (norm_nonneg _))
  have hE : EqOn α (fun _ => (0:W)) (Icc a t) :=
    ODE_solution_unique_of_mem_Icc_left (s:=fun _ => Set.univ) (v:=fun s w => A s w)
      hL (fun s hs => (hC s hs).continuousWithinAt)
      (fun s hs => (hC s (Ioc_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem hs))
      (fun _ _ => Set.mem_univ _) continuousOn_const
      (fun _ _ => by simpa only [map_zero] using (hasDerivWithinAt_const _ _ (0:W)))
      (fun _ _ => Set.mem_univ _) h0
  have h := hE (left_mem_Icc.mpr ht.1)
  change J a u = 0 at h
  rw [hJ₀,ContinuousLinearMap.id_apply] at h
  exact sub_eq_zero.mp h

end Nondegeneracy

section Tests

open Metric MeasureTheory

omit [FiniteDimensional ℝ W] [CompleteSpace W] in
/-- A compactly supported endpoint test pulled back by the backward flow
can be cut off in time around any point without changing it nearby.
The cutoff is a globally C¹, compactly supported joint test. -/
theorem compact_backward_test_local (S : Set ℝ) (hS : IsOpen S)
    (e : ℝ → W ≃ W) (b t : ℝ) (hb : b ∈ S) (ht : t ∈ S)
    (hE : ContDiffOn ℝ 1 (fun p : ℝ×W => e p.1 p.2) (S ×ˢ Set.univ))
    (hI : ContDiffOn ℝ 1 (fun p : ℝ×W => (e p.1).symm p.2) (S ×ˢ Set.univ))
    (φ : W → ℝ) (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) :
    ∃ T : ℝ×W → ℝ, ContDiff ℝ 1 T ∧ HasCompactSupport T ∧
      ∀ᶠ s in 𝓝 t, ∀ z, T (s,z) = φ (e b ((e s).symm z)) := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds ht)
  let χ : ContDiffBump t := ⟨δ/4,δ/2,by positivity,by linarith⟩
  have hχS : tsupport (χ : ℝ → ℝ) ⊆ S := by
    rw [χ.tsupport_eq]
    intro s hs
    apply hsub
    exact (show dist s t ≤ δ/2 from hs).trans_lt (by linarith)
  let T : ℝ×W → ℝ := fun p => χ p.1 * φ (e b ((e p.1).symm p.2))
  have hfw : ContDiff ℝ 1 (e b : W → W) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    have h := (hE (b,z) ⟨hb,trivial⟩).contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hb,trivial⟩)
    exact h.comp z (contDiff_const.contDiffAt.prodMk contDiff_id.contDiffAt)
  have hiw : Continuous (e b).symm := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have h := (hI (b,z) ⟨hb,trivial⟩).contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hb,trivial⟩)
    exact (h.comp z (contDiff_const.contDiffAt.prodMk contDiff_id.contDiffAt)).continuousAt
  have hTc : ContDiff ℝ 1 T := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p.1 ∈ S
    · have h := (hI p ⟨hp,trivial⟩).contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hp,trivial⟩)
      exact ((χ.contDiff (n:=1)).contDiffAt.comp p contDiffAt_fst).mul
        (hφ.contDiffAt.comp p (hfw.contDiffAt.comp p h))
    · have hOutside : p.1 ∉ tsupport (χ : ℝ → ℝ) := fun h => hp (hχS h)
      have he : ∀ᶠ q : ℝ×W in 𝓝 p, q.1 ∉ tsupport (χ : ℝ → ℝ) :=
        continuous_fst.continuousAt ((isClosed_tsupport (f:=(χ : ℝ → ℝ))).isOpen_compl.mem_nhds hOutside)
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [he] with q hq
      have hz : χ q.1 = 0 := image_eq_zero_of_notMem_tsupport hq
      simp [T,hz]
  let K : Set W := (e b).symm '' tsupport φ
  let Kt : Set ℝ := tsupport (χ : ℝ → ℝ)
  let P : ℝ×W → W := fun q => e q.1 q.2
  let Ky : Set W := P '' (Kt ×ˢ K)
  have hK : IsCompact K := hφs.image hiw
  have hKt : IsCompact Kt := by
    dsimp [Kt]
    rw [χ.tsupport_eq]
    exact isCompact_closedBall t χ.rOut
  have hKy : IsCompact Ky := (hKt.prod hK).image_of_continuousOn
    (hE.continuousOn.mono (Set.prod_mono hχS (subset_univ _)))
  have hTs : HasCompactSupport T := by
    apply HasCompactSupport.intro (hKt.prod hKy)
    intro p hp
    by_contra hne
    have hp₁ : p.1 ∈ Kt := subset_tsupport _ (by
      intro hz
      exact hne (by simp [T,hz]))
    have hp₂ : e b ((e p.1).symm p.2) ∈ tsupport φ := subset_tsupport _ (by
      intro hz
      exact hne (by simp only [T,hz,mul_zero]))
    have hpre : (e p.1).symm p.2 ∈ K := ⟨_,hp₂, (e b).symm_apply_apply _⟩
    exact hp ⟨hp₁,⟨(p.1,(e p.1).symm p.2),⟨hp₁,hpre⟩,(e p.1).apply_symm_apply p.2⟩⟩
  refine ⟨T,hTc,hTs,?_⟩
  filter_upwards [closedBall_mem_nhds t χ.rIn_pos] with s hs
  intro z
  have he : χ s = 1 := χ.one_of_mem_closedBall hs
  simp [T,he]

end Tests

section GainLaw

open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.GainPath ColdStartV13.GainFlow ColdStartV13.GainMovingTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : NormedAddCommGroup ((ℝ×(E×E)) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((ℝ×(E×E)) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

set_option maxHeartbeats 800000 in
/-- Duality for the actual gain law on an open interval admitting smooth
forward and backward characteristics. The temporal cutoff is constructed
from a compactly supported endpoint test, not assumed globally. -/
theorem gainLaw_characteristics_test {F : E → ℝ} (hF : ContDiff ℝ 1 F) {L : ℝ≥0}
    (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    (x : E) {r : ℝ} (hr : 0 < r) (G : ℝ → Gain) (hG : ContDiff ℝ 1 G)
    (S : Set ℝ) (hS : IsOpen S) (hSc : IsPreconnected S)
    (hg : ∀ s ∈ S, G s ∈ disk) (e : ℝ → (E×E) ≃ (E×E))
    (hE : ContDiffOn ℝ 1 (fun p : ℝ×(E×E) => e p.1 p.2) (S ×ˢ Set.univ))
    (hI : ContDiffOn ℝ 1 (fun p : ℝ×(E×E) => (e p.1).symm p.2) (S ×ˢ Set.univ))
    (hpath : ∀ s ∈ S, ∀ y, HasDerivAt (fun t => e t y)
      (actualVelocity (gibbs F) F r x G s (e s y)) s)
    (a b : ℝ) (ha : a ∈ S) (hb : b ∈ S)
    (φ : (E×E) → ℝ) (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) :
    let μ := gibbs F
    let ν := fun s => (pairObservationJoint μ x r (G s).1 (G s).2).fst
    (∫ z, φ (e b ((e a).symm z)) ∂ν a) = ∫ z, φ z ∂ν b := by
  intro μ ν
  let I := fun s => ∫ z, φ (e b ((e s).symm z)) ∂ν s
  have hIt (t : ℝ) (ht : t ∈ S) : HasDerivAt I 0 t := by
    obtain ⟨T,hT,hTs,hTe⟩ := compact_backward_test_local S hS e b t hb ht hE hI φ hφ hφs
    obtain ⟨B,hB⟩ := hT.continuous.norm.bddAbove_range_of_hasCompactSupport hTs.norm
    have hTD : Continuous (fderiv ℝ T) := (contDiff_one_iff_fderiv.mp hT).2
    have hSD : HasCompactSupport (fderiv ℝ T) := HasCompactSupport.fderiv ℝ hTs
    have hCD : Continuous (fun p => ‖fderiv ℝ T p‖) := hTD.norm
    have hCSD : HasCompactSupport (fun p => ‖fderiv ℝ T p‖) := hSD.norm
    obtain ⟨C,hC⟩ := hCD.bddAbove_range_of_hasCompactSupport hCSD
    have hBB (p : ℝ×(E×E)) : ‖T p‖ ≤ B := hB (mem_range_self p)
    have hCC (p : ℝ×(E×E)) : ‖fderiv ℝ T p‖ ≤ C := hC (mem_range_self p)
    have h := gainPath_weak_moving_test hF hL hZ x hr T hT hBB hCC G hG t (hg t ht)
    let v := actualVelocity μ F r x G t
    have hz (z : E×E) :
        fderiv ℝ T (t,z) ((1:ℝ),0) + fderiv ℝ (fun y => T (t,y)) z (v z) = 0 := by
      let y := (e t).symm z
      have hy : e t y = z := (e t).apply_symm_apply z
      have hTy : HasDerivAt (fun s => T (s,e s y))
          (fderiv ℝ T (t,z) ((1:ℝ),v z)) t := by
        have hp : HasDerivAt (fun s => (s,e s y)) ((1:ℝ),v z) t :=
          (hasDerivAt_id t).prodMk (by simpa only [hy] using hpath t ht y)
        let p := fun s : ℝ => (s,e s y)
        have hh : HasFDerivAt T (fderiv ℝ T (t,z)) (p t) := by
          change HasFDerivAt T (fderiv ℝ T (t,z)) (t,e t y)
          rw [hy]
          exact (hT.differentiable (by norm_num) _).hasFDerivAt
        exact hh.comp_hasDerivAt t hp
      have hT0 : HasDerivAt (fun s => T (s,e s y)) 0 t := by
        apply (hasDerivAt_const t (φ (e b y))).congr_of_eventuallyEq
        filter_upwards [hTe] with s hs
        rw [hs (e s y),(e s).symm_apply_apply]
      have hEq := hTy.unique hT0
      have hsp : HasFDerivAt (fun y => T (t,y))
          ((fderiv ℝ T (t,z)).comp (ContinuousLinearMap.inr ℝ ℝ (E×E))) z :=
        (hT.differentiable (by norm_num) _).hasFDerivAt.comp z (hasFDerivAt_prodMk_right t z)
      rw [hsp.fderiv]
      change fderiv ℝ T (t,z) ((1:ℝ),0) + fderiv ℝ T (t,z) ((0:ℝ),v z) = 0
      rw [← map_add, show ((1:ℝ),(0:E×E)) + ((0:ℝ),v z) = (1,v z) by
        ext <;> simp]
      exact hEq
    have hi :
        (∫ z, fderiv ℝ T (t,z) ((1:ℝ),0) ∂ν t) +
         (∫ z, fderiv ℝ (fun y => T (t,y)) z (v z) ∂ν t) = 0 := by
      have hn (z : E×E) :
          fderiv ℝ (fun y => T (t,y)) z (v z) = -fderiv ℝ T (t,z) ((1:ℝ),0) := by
        linarith [hz z]
      simp only [hn,integral_neg,add_neg_cancel]
    have h₀ : HasDerivAt (fun s => ∫ z, T (s,z) ∂ν s) 0 t := h.congr_deriv hi
    apply h₀.congr_of_eventuallyEq
    filter_upwards [hTe] with s hs
    unfold I
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => (hs z).symm)
  have he := hS.is_const_of_deriv_eq_zero hSc
    (fun t ht => (hIt t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hIt t ht).deriv) ha hb
  simpa only [I,Equiv.apply_symm_apply] using he

end GainLaw

section Actual

open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.GainPath ColdStartV13.GainFlow ColdStartV13.GainFlowJoint
open ColdStartV13.ForceMixing ColdStartV13.GainFieldLipschitz ColdStartV13.CurvatureBridge
open ColdStartV13.PosteriorHessianContinuity ColdStartV13.GainSmoothMeasureExt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

set_option maxHeartbeats 800000 in
/-- The actual law of the gain observations is the pushforward by the
actual nonlinear gain ODE. Both endpoints belong to the interior of a
compact interval on which the gain path remains in the open gain disk. -/
theorem v13_gain_law_transport {U : E → ℝ} {κ a r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (x : E)
    (G : ℝ → Gain) (hG : ContDiff ℝ 1 G)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hgain : ∀ t ∈ Icc t₀ t₁, G t ∈ disk) :
    let F := scaledPotential U a
    let μ := gibbs F
    let ν := fun s => (pairObservationJoint μ x r (G s).1 (G s).2).fst
    let v := actualVelocity μ F r x G
    ∃ e : ℝ → (E×E) ≃ (E×E),
      (∀ s ∈ Ioo t₀ t₁, ∀ y, HasDerivAt (fun t => e t y) (v s (e s y)) s) ∧
      (∀ s ∈ Ioo t₀ t₁, ∀ t ∈ Ioo t₀ t₁,
        Measure.map (e t ∘ (e s).symm) (ν s) = ν t) := by
  classical
  intro F μ ν v
  let S := Ioo t₀ t₁
  have hS : IsOpen S := isOpen_Ioo
  have hk' : 0 < κ := zero_lt_one.trans_le hk
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  have hFs : ContDiff ℝ 1 F := hU.comp (contDiff_const.smul contDiff_id)
  have hFL : LipschitzWith a₀ (gradient F) :=
    lipschitz_scaled_gradient (hU.differentiable (by norm_num)) hLip a₀
  obtain ⟨α,J,hα,he,hJ₀,hJ,_,hJD,hEC⟩ :=
    v13_gain_flow_jointC1 hk ha hr hr1 hU hsc hLip x₀ hmode x G hG ht hgain
  choose e₀ he₀ using he
  let e : ℝ → (E×E) ≃ (E×E) := fun t => if h : t ∈ Icc t₀ t₁ then e₀ t h else Equiv.refl _
  have hEq (s : ℝ) (hs : s ∈ Icc t₀ t₁) (z : E×E) : e s z = α z s := by
    dsimp [e]
    split
    · rename_i hs'
      exact he₀ s hs' z
    · contradiction
  have hpath (s : ℝ) (hs : s ∈ S) (z : E×E) :
      HasDerivAt (fun t => e t z) (v s (e s z)) s := by
    rw [hEq s (Ioo_subset_Icc_self hs)]
    apply ((hα z).2 s (Ioo_subset_Icc_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2) |>.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht'
    exact hEq t ht' z
  have hE : ContDiffOn ℝ 1 (fun p : ℝ×(E×E) => e p.1 p.2) (S ×ˢ Set.univ) :=
    hEC.congr (fun p hp => hEq p.1 (Ioo_subset_Icc_self hp.1) p.2)
  have hDg : Continuous (deriv G) := by
    have hf := (contDiff_one_iff_fderiv.mp hG).2
    simpa only [fderiv_apply_one_eq_deriv] using hf.clm_apply (continuous_const (y := (1:ℝ)))
  have hne : (Icc t₀ t₁).Nonempty := ⟨t₀,left_mem_Icc.mpr ht.le⟩
  obtain ⟨td,_,hd⟩ := isCompact_Icc.exists_isMaxOn hne hDg.nnnorm.continuousOn
  let K : ℝ≥0 := 2*‖r‖₊^2*a₀*‖deriv G td‖₊
  have hVL (t : ℝ) (ht' : t ∈ Icc t₀ t₁) : LipschitzWith K (v t) :=
    (v13_gainField_space_uniform hk ha hr hr1 hU hsc hLip x₀ hmode x (hgain t ht')
      (deriv G t)).weaken (mul_le_mul_of_nonneg_left (hd ht') zero_le)
  have hJinj (s : ℝ) (hs : s ∈ S) (z : E×E) :
      ∃ J' : (E×E) →L[ℝ] (E×E), HasFDerivAt (e s) J' z ∧ Function.Injective J' := by
    let A := fun t => fieldJacobian μ x r (G t) (deriv G t) (α z t)
    have hK (t : ℝ) (ht' : t ∈ Icc t₀ t₁) : ‖A t‖ ≤ K := by
      have h := gainField_hasFDerivAt_space hFs hFL hZ x hr G t (hgain t ht') (α z t)
      rw [← show fderiv ℝ (v t) (α z t) = A t from h.fderiv]
      exact norm_fderiv_le_of_lipschitz ℝ (hVL t ht')
    refine ⟨J z s,?_,linear_variation_injective A (J z) hK (hJ₀ z) (hJ z)
      s (Ioo_subset_Icc_self hs)⟩
    exact (hJD s (Ioo_subset_Icc_self hs) z).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (hEq s (Ioo_subset_Icc_self hs)))
  have hI := inverse_family_contDiffOn S hS e hE hJinj
  have hGS (s : ℝ) (hs : s ∈ S) : G s ∈ disk := hgain s (Ioo_subset_Icc_self hs)
  refine ⟨e,hpath,fun s hs t ht' => ?_⟩
  have hν (u : ℝ) : IsProbabilityMeasure (ν u) := by
    have : IsProbabilityMeasure (pairObservationJoint μ x r (G u).1 (G u).2) :=
      pairObservation_probability μ x hr (G u).1 (G u).2
    infer_instance
  let : IsProbabilityMeasure (ν s) := hν s
  let : IsProbabilityMeasure (ν t) := hν t
  have hM : Measurable (e t ∘ (e s).symm) := by
    have hfwd := hE.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (show MapsTo (fun z : E×E => (t,z)) Set.univ (S ×ˢ Set.univ) from fun _ _ => ⟨ht',trivial⟩)
    have hrev := hI.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (show MapsTo (fun z : E×E => (s,z)) Set.univ (S ×ˢ Set.univ) from fun _ _ => ⟨hs,trivial⟩)
    exact (continuousOn_univ.mp hfwd.continuousOn).measurable.comp
      (continuousOn_univ.mp hrev.continuousOn).measurable
  let : IsProbabilityMeasure (Measure.map (e t ∘ (e s).symm) (ν s)) :=
    (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).2 inferInstance
  apply probability_ext_smooth_compact
  intro φ hφ hφs
  rw [integral_map hM.aemeasurable hφ.continuous.stronglyMeasurable.aestronglyMeasurable]
  exact gainLaw_characteristics_test hFs hFL hZ x hr G hG S hS isPreconnected_Ioo hGS e hE hI
    hpath s t hs ht' φ hφ hφs

set_option maxHeartbeats 800000 in
/-- V13 §3, Eq. (transport) from gain zero: the true two-row gain ODE
pushes the independent Gaussian rows to the actual tilted observation law
throughout the compact path. The C¹ gain path may be evaluated at its
endpoints; validity in a slightly larger interval follows from openness
of the disk and continuity at the endpoints. -/
theorem v13_gain_transport_from_zero {U : E → ℝ} {κ a r : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (x : E)
    (G : ℝ → Gain) (hG : ContDiff ℝ 1 G)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hgain : ∀ t ∈ Icc t₀ t₁, G t ∈ disk) (hzero : G t₀ = 0) :
    let F := scaledPotential U a
    let μ := gibbs F
    let ν := fun s => (pairObservationJoint μ x r (G s).1 (G s).2).fst
    let v := actualVelocity μ F r x G
    let Γ := (stdGaussian E).prod (stdGaussian E)
    ∃ Y : (E×E) → ℝ → (E×E), (∀ z, Y z t₀ = z) ∧
      (∀ z t, t ∈ Icc t₀ t₁ → HasDerivAt (Y z) (v t (Y z t)) t) ∧
      (∀ t ∈ Icc t₀ t₁, Measure.map (fun z => Y z t) Γ = ν t) := by
  intro F μ ν v Γ
  have h₀ : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.mpr ht.le
  have h₁ : t₁ ∈ Icc t₀ t₁ := right_mem_Icc.mpr ht.le
  obtain ⟨δ₀,hδ₀,hb₀⟩ := Metric.mem_nhds_iff.mp
    (hG.continuous.continuousAt (disk_open.mem_nhds (hgain t₀ h₀)))
  obtain ⟨δ₁,hδ₁,hb₁⟩ := Metric.mem_nhds_iff.mp
    (hG.continuous.continuousAt (disk_open.mem_nhds (hgain t₁ h₁)))
  let l := t₀-δ₀/2
  let u := t₁+δ₁/2
  have hlt : l < t₀ := by dsimp [l]; linarith
  have htu : t₁ < u := by dsimp [u]; linarith
  have hsub (t : ℝ) (h : t ∈ Icc t₀ t₁) : t ∈ Ioo l u :=
    ⟨hlt.trans_le h.1,h.2.trans_lt htu⟩
  have hbig (t : ℝ) (h : t ∈ Icc l u) : G t ∈ disk := by
    have hl := h.1
    have hu := h.2
    by_cases he : t < t₀
    · apply hb₀
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr he.le)]
      dsimp [l] at hl
      linarith
    · by_cases hf : t₁ < t
      · apply hb₁
        rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hf.le)]
        dsimp [u] at hu
        linarith
      · exact hgain t ⟨le_of_not_gt he,le_of_not_gt hf⟩
  obtain ⟨e,he,hm⟩ := v13_gain_law_transport hk ha hr hr1 hU hsc hLip x₀ hmode x G hG
    (hlt.trans (ht.trans htu)) hbig
  let Y := fun z t => e t ((e t₀).symm z)
  have hk' : 0 < κ := zero_lt_one.trans_le hk
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  have hprob : IsProbabilityMeasure (posterior μ r x) :=
    (ColdStartV13.PosteriorMoments.position_memLp μ hr x).1
  have hν₀ : ν t₀ = Γ := by
    dsimp [ν,Γ]
    rw [hzero]
    change (pairObservationJoint μ x r 0 0).fst = _
    rw [pairObservationJoint_zero_gain μ x hr,Measure.fst_prod]
  refine ⟨Y,fun z => (e t₀).apply_symm_apply z,fun z t h => he t (hsub t h) ((e t₀).symm z),?_⟩
  intro t h
  rw [← hν₀]
  exact hm t₀ (hsub t₀ h₀) t (hsub t h)

end Actual

end
end ColdStartV13.GainBackward
