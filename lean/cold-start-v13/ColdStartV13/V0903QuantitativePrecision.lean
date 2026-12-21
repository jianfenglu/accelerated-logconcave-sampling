import ColdStartV13.VisitTerminalProjectionEndpoint
import ColdStartV13.VisitAdjointHilbertPair
import ColdStartV13.StandardAxiomAudit
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! The two actual momentum defects pay for changing the terminal pair
from the lifted observation to the diagonal read. No smoothness of the
discarded entropy at negative precision and no separate uniform bound
on its derivative are needed. -/
namespace ColdStartV13.V0903QuantitativePrecision
open MeasureTheory Set Real Filter Topology InnerProductSpace VisitPrecisionAverage
open scoped MeasureTheory RealInnerProductSpace
noncomputable section

/-- Nonnegativity of the squared defects makes the precision derivative
automatically integrable. In addition, only positive physical precisions
are used to justify continuity (extend the actual entropy constantly
below ten). -/
theorem dissipate (D F : ℝ→ℝ) {L S : ℝ} (hL : 1≤L) (hS : 0≤S)
    (hDiff : ∀p,10≤p→DifferentiableAt ℝ D p)
    (hn : ∀p,10≤p→0≤D p) (hcap : D (endPoint L)≤(2:ℝ)^(20*L)*S)
    (hRate : ∀p,10≤p→F p=2*(1+p)^2*deriv D p)
    (hF : ∀p,10≤p→0≤F p) :
    average L F ≤ 2*(1+endPoint L)^2*average L D+(2:ℝ)^(-4*L)*S := by
  let K := endPoint L
  have hK : 10≤K := by dsimp [K,endPoint]; linarith
  let c := fun x : ℝ=>max 10 x
  let E := D ∘ c
  have hc : Continuous c := continuous_const.max continuous_id
  have hDc : ContinuousOn D (Ici 10) := fun x hx=>(hDiff x hx).continuousAt.continuousWithinAt
  have hE : Continuous E := hDc.comp_continuous hc (fun x=>le_max_left 10 x)
  have he {x : ℝ} (hx : 10≤x) : E x=D x := congrArg D (max_eq_right hx)
  have hde (p : ℝ) (hp : p∈Ioo 10 K) : HasDerivAt E (deriv D p) p := by
    have hh : E=ᶠ[𝓝 p] D := (eventually_gt_nhds hp.1).mono (fun _ ha=>he ha.le)
    exact (hDiff p hp.1.le).hasDerivAt.congr_of_eventuallyEq hh
  have hd (p : ℝ) (hp : p∈Ioo 10 K) : 0≤deriv D p := by
    have hf := hF p hp.1.le
    rw [hRate p hp.1.le] at hf
    have hc' : 0<(2:ℝ)*(1+p)^2 := by have := hp.1; positivity
    exact nonneg_of_mul_nonneg_right hf hc'
  have hi : IntervalIntegrable (deriv D) volume 10 K := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg hE.continuousOn
    · simpa only [min_eq_left hK,max_eq_right hK] using hde
    · simpa only [min_eq_left hK,max_eq_right hK] using hd
  have h := VisitTerminalProjectionEndpoint.average_with_iStar E (deriv D) F hL hS hE hde hi
    (fun p hp=>he hp.1 ▸ hn p hp.1) (by rw [he hK];exact hcap) (fun p hp=>hRate p hp.1)
  have ha : average L E=average L D := by
    unfold VisitPrecisionAverage.average
    congr 1
    apply intervalIntegral.integral_congr
    intro p hp
    rw [uIcc_of_le hK] at hp
    change Real.exp (-p) * E p = Real.exp (-p) * D p
    rw [he hp.1]
  rwa [ha] at h

section Pair
variable {A X : Type*} [m : MeasurableSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X]

/-- An upper U and a lower CE[U|read] can be placed on the same original
tape without an error term; after this the only defect is in momentum. -/
theorem fixed (P : Measure A) [IsProbabilityMeasure P] {n : MeasurableSpace A} (hn : n≤m)
    (U Z W : A→X) (hU : MemLp U 2 P) (hZ : MemLp Z 2 P) (hW : MemLp W 2 P)
    (mW : StronglyMeasurable[n] W) :
    |(∫z,inner ℝ (U z) (Z z) ∂P)-(∫z,inner ℝ (P[U|n] z) (W z) ∂P)| ≤
      ((∫z,‖U z‖^2 ∂P)+(∫z,‖Z z-W z‖^2 ∂P))/2 := by
  let : MeasurableSpace A := m
  have hs := (VisitAdjointHilbertPair.inner_pair_energy P W U hW hU).1
  have e := condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ) mW.aestronglyMeasurable hs (hU.integrable (by norm_num))
  have he : (∫z,inner ℝ (W z) (U z) ∂P)=∫z,inner ℝ (W z) (P[U|n] z) ∂P :=
    (integral_condExp hn).symm.trans (integral_congr_ae e)
  have he' : (∫z,inner ℝ (U z) (W z) ∂P)=∫z,inner ℝ (P[U|n] z) (W z) ∂P := by
    calc
      _ = ∫z,inner ℝ (W z) (U z) ∂P := integral_congr_ae (ae_of_all _ fun z=>real_inner_comm _ _)
      _ = _ := he
      _ = _ := integral_congr_ae (ae_of_all _ fun z=>real_inner_comm _ _)
  have h₁ := (VisitAdjointHilbertPair.inner_pair_energy P U Z hU hZ).1
  have h₂ := (VisitAdjointHilbertPair.inner_pair_energy P U W hU hW).1
  have hΔ := (VisitAdjointHilbertPair.inner_pair_energy P U (fun z=>Z z-W z) hU (hZ.sub hW)).2
  rw [←he',←integral_sub h₁ h₂]
  simp_rw [←inner_sub_right]
  apply hΔ.trans
  have a : 0≤∫z,‖U z‖^2 ∂P := integral_nonneg (fun _=>sq_nonneg _)
  have b : 0≤∫z,‖Z z-W z‖^2 ∂P := integral_nonneg (fun _=>sq_nonneg _)
  nlinarith only [sq_nonneg (sqrt (∫z,‖U z‖^2 ∂P)-sqrt (∫z,‖Z z-W z‖^2 ∂P)),sq_sqrt a,sq_sqrt b]
end Pair
end
end ColdStartV13.V0903QuantitativePrecision
#assert_standard_axioms ColdStartV13.V0903QuantitativePrecision.dissipate
#assert_standard_axioms ColdStartV13.V0903QuantitativePrecision.fixed
