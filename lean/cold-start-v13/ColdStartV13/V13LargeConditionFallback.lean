import ColdStartV13.FallbackScheduleExecution
import ColdStartV13.V13FallbackReadout
import ColdStartV13.FallbackQueryAccounting

/-!
# Large-condition-number fallback: exact program and query budget

The law uses the checked rounded-map production, actual exact arithmetic
schedule, and actual approximate-gradient LMC implementation. This
module counts all calls to the input gradient oracle. Full scalar cost
for matrix operations inside the rounding/search controllers is separate.
-/

namespace ColdStartV13.V13LargeConditionFallback

open Set InnerProductSpace Metric MeasureTheory ProbabilityTheory
open ColdStartV13.ProxEllipsoid ColdStartV13.RoundingController
open ColdStartV13.ApproxLMCTransfer ColdStartV13.GibbsCurvature
open ColdStartV13.V13RoundingCertificates ColdStartV13.RoundingCapExecution ColdStartV13.RoundingDyadicCap
open ColdStartV13.FallbackScheduleExecution ColdStartV13.FallbackQueryAccounting ColdStartV13.V13FallbackReadout
open ColdStartV13.VisitArithmetic
open scoped RealInnerProductSpace NNReal ENNReal ProbabilityTheory

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

def fallbackPrecision (d ε : ℝ) : ℝ := max (max d ε⁻¹) 16

def fallbackSetup (U : E → ℝ) (κ ε : ℝ) : ((ℕ × Option (Ellipsoid E)) × Params) :=
  let d := Module.finrank ℝ E
  let δ := ε/32
  let u := fallbackPrecision d ε
  let cap := roundLimitRun d κ
  (search (normalizedOracle d κ (gradient U)) cap.value (Ellipsoid.start 2), (paramsRun d κ δ u).value)

/-- Large-κ fallback law, with the same 2d midpoint tests and local
gradient-only search as in the manuscript. -/
def fallbackLaw (U : E → ℝ) (κ ε : ℝ) : Measure E :=
  let d := Module.finrank ℝ E
  let δ := ε/32
  let p := fallbackSetup U κ ε
  match p.1.2 with
  | none => stdGaussian E
  | some S =>
    let T := roundedMap S (d/δ) d κ
    let V := fun x => U (T x)+(δ/(fallbackR d δ)^2)*‖x‖^2/2
    (lmcLaw (proximalSearchDrift V p.2.ell p.2.cuts) p.2.h p.2.steps).map T

/-- A tape of Gaussian draws determines an exact path of this program.
The count includes all calls, including the final test of each search. -/
def fallbackDrawPath (U : E → ℝ) (κ ε : ℝ) (x : E) (l : List E) : ℕ × E :=
  let d := Module.finrank ℝ E
  let δ := ε/32
  let p := fallbackSetup U κ ε
  match p.1.2 with
  | none => (p.1.1,x)
  | some S =>
    let T := roundedMap S (d/δ) d κ
    let V := fun x => U (T x)+(δ/(fallbackR d δ)^2)*‖x‖^2/2
    let run := countedLMCPath V p.2.ell p.2.h p.2.cuts x l
    (p.1.1+run.1,T run.2)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The exact path trace is bounded uniformly in its Gaussian values. -/
theorem fallbackDrawPath_queries (U : E → ℝ) (κ ε : ℝ) (x : E) (l : List E) :
    let d := Module.finrank ℝ E
    let p := fallbackSetup U κ ε
    (fallbackDrawPath U κ ε x l).1 ≤
      2*d*(roundLimitRun d κ).value + l.length*(proximalSearchFuel E p.2.cuts+1) := by
  intro d p
  have hround : p.1.1 ≤ 2*d*(roundLimitRun d κ).value := search_cost _ _ _
  unfold fallbackDrawPath
  dsimp only
  change (match p.1.2 with
    | none => (p.1.1,x)
    | some S =>
      let T := roundedMap S (d/(ε/32)) d κ
      let V := fun x => U (T x)+((ε/32)/(fallbackR d (ε/32))^2)*‖x‖^2/2
      let run := countedLMCPath V p.2.ell p.2.h p.2.cuts x l
      (p.1.1+run.1,T run.2)).1 ≤ _
  split
  · exact hround.trans (Nat.le_add_right _ _)
  · exact add_le_add hround (countedLMCPath_calls _ _ _ _ _ _)

set_option maxRecDepth 4000 in
/-- V12.08 accuracy for the actual large-κ fallback on the original
target. All analytic and arithmetic schedule hypotheses are discharged
by the checked rounding output and explicit numerical constants. -/
theorem fallbackLaw_tv {U : E → ℝ} (hD : Differentiable ℝ U)
    {κ : ℝ≥0} (hκ : 1 ≤ κ) (hU : StrongConvexOn univ (κ:ℝ)⁻¹ U)
    (hG : LipschitzWith 1 (gradient U)) (h0 : U 0 = 0) (hn : ∀ x, 0 ≤ U x)
    (hd : 1 ≤ Module.finrank ℝ E) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/4) :
    TVTransfer.eventTV (fallbackLaw U κ ε) (gibbs U) ≤ ε := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R:=ℝ) (by omega)
  let d : ℝ := Module.finrank ℝ E
  let δ := ε/32
  let u := fallbackPrecision d ε
  let p := fallbackSetup U κ ε
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ₁ : δ ≤ 1/6 := by unfold δ; linarith only [hε']
  have hu : 2 ≤ u := (by norm_num : (2:ℝ) ≤ 16).trans (le_max_right _ _)
  have hdu : d ≤ u := (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨hc,hc',hC,hK,hlarge,hpower⟩ := calibration_constants
  have hδu : δ⁻¹ ≤ scheduleK*u := by
    unfold δ scheduleK
    rw [inv_div]
    have hh : ε⁻¹ ≤ u := (le_max_right _ _).trans (le_max_left _ _)
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 32)
  obtain ⟨_,S,hSout,hS,hT,hIn,hOut,hTn⟩ :=
    v13_gradient_rounding_execution hD hκ hU hG h0 hn hd hδ
  let T := roundedMap S (d/δ) d κ
  let h := fallbackH scheduleCstep d δ
  let N := fallbackN scheduleC d δ h u
  let ell := (u^(schedulePower+11))⁻¹
  let j := firstDyadic (2*(4*(κ:ℝ))^2/ell)
  let V := fun x => U (T x)+(δ/(fallbackR d δ)^2)*‖x‖^2/2
  have hSetupParams : p.2 = (paramsRun d κ δ u).value := rfl
  have hP : p.2 = ⟨h,N,ell,j⟩ := hSetupParams.trans (paramsRun_exact d κ δ u)
  have hS' : p.1.2 = some S := hSout
  have hj : 2*(4*(κ:ℝ))^2/ell ≤ (2:ℝ)^j := (firstDyadic_spec _).1
  have htv := fallback_mapped_readout hD hκ hU hG h0 hn hd T hT (roundedCenter S hS (d/δ))
    hδ hδ₁ hC hc hc' hu hdu hK hδu hlarge schedulePower j hpower hIn hOut hTn hj
  have hLaw : fallbackLaw U κ ε = (lmcLaw (proximalSearchDrift V ell j) h N).map T := by
    change (match p.1.2 with
      | none => stdGaussian E
      | some A =>
        let T' := roundedMap A (d/δ) d κ
        let V' := fun x => U (T' x)+(δ/(fallbackR d δ)^2)*‖x‖^2/2
        (lmcLaw (proximalSearchDrift V' p.2.ell p.2.cuts) p.2.h p.2.steps).map T') = _
    rw [hS',hP]
  rw [hLaw]
  exact htv.trans (by unfold δ; linarith only [hε])

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
omit [MeasurableSpace E] [BorelSpace E] in
/-- Closed polynomial query bound for the whole fallback. The logarithmic
quantities here only bound comparison loops, and are not evaluated by
the sampler. -/
theorem fallbackDrawPath_query_polynomial (U : E → ℝ) {κ ε : ℝ}
    (hκ : 1 ≤ κ) (hε : 0 < ε) (hd : 1 ≤ Module.finrank ℝ E) (x : E) (l : List E)
    (hN : l.length = (fallbackSetup U κ ε).2.steps) :
    let d : ℝ := Module.finrank ℝ E
    let u := fallbackPrecision d ε
    let Nmax := (scheduleC*(1+102400*scheduleK^3)^2*scheduleK^2/scheduleCstep+1)*u^20
    let jmax := (Real.log 32+2*Real.log κ+(schedulePower+11:ℕ)*Real.log u)/Real.log 2+1
    let rmax := 2+8*d^2*(Real.log (8*Real.sqrt κ)/Real.log 2+1)
    ((fallbackDrawPath U κ ε x l).1 : ℝ) ≤
      2*d*rmax+Nmax*(2*(d+1)*d*(jmax+1)+1) := by
  intro d u Nmax jmax rmax
  let δ := ε/32
  let p := fallbackSetup U κ ε
  let h := fallbackH scheduleCstep d δ
  let N := fallbackN scheduleC d δ h u
  let ell := (u^(schedulePower+11))⁻¹
  let j := firstDyadic (2*(4*κ)^2/ell)
  have hδ : 0 < δ := by unfold δ; positivity
  have hu : 1 ≤ u := (by norm_num : (1:ℝ) ≤ 16).trans (le_max_right _ _)
  have hdu : d ≤ u := (le_max_left _ _).trans (le_max_left _ _)
  have hd' : 0 < d := by unfold d; exact_mod_cast (zero_lt_one.trans_le hd)
  obtain ⟨hc,_,hC,hK,_,_⟩ := calibration_constants
  have hδu : δ⁻¹ ≤ scheduleK*u := by
    unfold δ scheduleK
    rw [inv_div]
    have hh : ε⁻¹ ≤ u := (le_max_right _ _).trans (le_max_left _ _)
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 32)
  have hP : p.2 = ⟨h,N,ell,j⟩ := by
    change (paramsRun d κ δ u).value = _
    exact paramsRun_exact d κ δ u
  have hN' : (N:ℝ) ≤ Nmax :=
    fallbackN_poly_bound hd' hdu hu hδ hK hδu hC hc (ColdStartV13.V13ExactLMCSchedule.fallbackChi_bound hd'.le hdu hδ hu hK.le hδu)
  have hj : (j:ℝ) ≤ jmax := by
    have h := paramsRun_cuts_log d (δ:=δ) hκ hu
    have he := congrArg Params.cuts (paramsRun_exact d κ δ u)
    change (paramsRun d κ δ u).value.cuts = j at he
    rwa [he] at h
  have hr : ((roundLimitRun (Module.finrank ℝ E) κ).value : ℝ) ≤ rmax := by
    rw [roundLimitRun_value]
    exact publicRoundLimit_cost _ hκ
  have hQ0 := fallbackDrawPath_queries U κ ε x l
  have hQ : ((fallbackDrawPath U κ ε x l).1 : ℝ) ≤
      2*d*((roundLimitRun (Module.finrank ℝ E) κ).value : ℝ) +
        (l.length : ℝ)*(2*(d+1)*d*((p.2.cuts : ℝ)+1)+1) := by
    have hh : ((fallbackDrawPath U κ ε x l).1 : ℝ) ≤
        ↑(2*Module.finrank ℝ E*(roundLimitRun (Module.finrank ℝ E) κ).value +
          l.length*(proximalSearchFuel E p.2.cuts+1)) := by exact_mod_cast hQ0
    unfold proximalSearchFuel at hh
    push_cast at hh
    exact hh
  change l.length = p.2.steps at hN
  rw [hN,hP] at hQ
  have hcut : 2*(d+1)*d*((j:ℝ)+1)+1 ≤ 2*(d+1)*d*(jmax+1)+1 :=
    add_le_add (mul_le_mul_of_nonneg_left (add_le_add hj le_rfl) (show 0 ≤ 2*(d+1)*d by positivity)) le_rfl
  have hcut0 : 0 ≤ 2*(d+1)*d*((j:ℝ)+1)+1 := by positivity
  exact hQ.trans (add_le_add (mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*d by positivity))
    (mul_le_mul hN' hcut hcut0 ((Nat.cast_nonneg N).trans hN')))

end
end ColdStartV13.V13LargeConditionFallback
