import ColdStartV13.VisitPathAccuracy
import ColdStartV13.OrderedGainLaw
import ColdStartV13.GainActualForwardClock

/-! Exact conditional data for a fresh v13 cube. The ideal center is
the original skew clock followed by the ordered gain legs, and its
law really is the center kernel used by the finite path estimate. -/
namespace ColdStartV13.FreshIdealGaussianRead
open MeasureTheory ProbabilityTheory Set InnerProductSpace GaussianConvolution
open ColdStartV13.VisitPathAccuracy ColdStartV13.VisitCenterTelescope
open ColdStartV13.VisitCenterWasserstein
open ColdStartV13.GainAngleFlow ColdStartV13.GainAngleRead ColdStartV13.OrderedGainLaw
open ColdStartV13.GainSkewScalar ColdStartV13.GainActualForwardClock
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GaussianObservationTwo ColdStartV13.GaussianPosterior
open scoped NNReal ENNReal ProbabilityTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def orderedPair (A : ℝ→ℝ→E→E→E) (r t θ : ℝ) (x : E) (z : E×E) : E×E :=
  (orderedRead A r x z.1 z.2 t θ,A θ 0 x z.2)

def read (A : ℝ→ℝ→E→E→E) (r t θ : ℝ) (Ψ : E×(E×E)→E×E) (z : E×(E×E)) : E :=
  fromObservation r t θ z.1 (orderedPair A r t θ z.1 (Ψ z))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem read_eq_ordered_center (A : ℝ→ℝ→E→E→E) (r t θ : ℝ)
    (Ψ : E×(E×E)→E×E) (z : E×(E×E)) :
    read A r t θ Ψ z =
      shiftedCenter A r z.1 (Ψ z).2 θ + (r*t) • orderedRead A r z.1 (Ψ z).1 (Ψ z).2 t θ := by
  simp only [read,fromObservation,orderedPair,shiftedCenter,smul_add,smul_smul]
  abel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem read_axis (A : ℝ→ℝ→E→E→E) (r t : ℝ) (Ψ : E×(E×E)→E×E) (z : E×(E×E)) :
    read A r t 0 Ψ z=z.1+(r*t) • A t 0 z.1 (Ψ z).1 := by
  simp [read_eq_ordered_center,shiftedCenter,orderedRead]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem orderedForce_eq_read (A : ℝ→ℝ→E→E→E) (f : ℝ→E→E)
    (r t θ : ℝ) (Ψ : E×(E×E)→E×E) (z : E×(E×E)) :
    orderedForce A f r z.1 (Ψ z).1 (Ψ z).2 t θ =
      f (r*Real.sqrt (1-t^2-θ^2)) (read A r t θ Ψ z) := by
  rw [read_eq_ordered_center]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem orderedPair_continuous {A : ℝ→ℝ→E→E→E} {b : ℝ}
    (hA : ContDiffOn ℝ 1 (fun p : AngleState E => A p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Ioo (-b) b ×ˢ (univ : Set (ℝ×(E×E)))))
    {r t θ : ℝ} (ht : t∈Ioo (-b) b) (hθ : θ∈Ioo (-b) b) :
    Continuous (fun z : E×(E×E) => orderedPair A r t θ z.1 z.2) := by
  have hG : Continuous (fun z : E×(E×E) => A θ 0 z.1 z.2.2) :=
    hA.continuousOn.comp_continuous (by fun_prop : Continuous
      (fun z : E×(E×E) => (θ,(0:ℝ),z.1,z.2.2))) (fun _ => ⟨hθ,mem_univ _⟩)
  have hX : Continuous (fun z : E×(E×E) => shiftedCenter A r z.1 z.2.2 θ) := by
    unfold shiftedCenter
    exact continuous_fst.add (continuous_const.smul hG)
  have hW : Continuous (fun z : E×(E×E) => A t θ (shiftedCenter A r z.1 z.2.2 θ) z.2.1) :=
    hA.continuousOn.comp_continuous ((continuous_const (y:=t)).prodMk
      ((continuous_const (y:=θ)).prodMk (hX.prodMk (continuous_fst.comp continuous_snd))))
      (fun _ => ⟨ht,mem_univ _⟩)
  exact hW.prodMk hG

set_option maxHeartbeats 320000 in
/-- The actual root and local ordered Gaussian clocks induce one
jointly measurable comparison read for random retained centers. -/
theorem read_law_of_actual_witnesses {U : E→ℝ} {κ a r s b e : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀≤U x) (hs : 0<s) (hsb : s<b) (he : 0<e)
    (A : ℝ→ℝ→E→E→E)
    (hA₀ : ∀ θ x w, A 0 θ x w=w)
    (hAC : ContDiffOn ℝ 1 (fun p : AngleState E => A p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Ioo (-b) b ×ˢ (univ : Set (ℝ×(E×E)))))
    (hPos : ∀ u∈Ioo (-b) b, ∀ θ, |θ|≤e → 0<1-u^2-θ^2)
    (hDt : ∀ u∈Ioo (-b) b, ∀ θ, |θ|≤e → ∀ y w,
      HasDerivAt (fun v => A v θ y w)
        (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
          (r*Real.sqrt (1-u^2-θ^2)) (y+(r*u) • A u θ y w)) u)
    (Ψ : E×(E×E)→E×E) (hΨ : Measurable Ψ)
    (hLaw : ∀ x, (gaussianPair E).map (fun z => Ψ (x,z))=gaussianPair E)
    {t θ : ℝ} (ht : t∈Icc 0 s) (hθ : |θ|≤e) (hθb : |θ|<b) :
    let F := scaledPotential U a
    let p := gibbs F
    let : IsProbabilityMeasure p := gibbs_probability (scaled_integrable ha
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode))
    Measurable (read A r t θ Ψ) ∧
    (∀ x, (gaussianPair E).map (fun z => read A r t θ Ψ (x,z)) =
      centerKernel p r (t^2+θ^2) x) := by
  intro F p hp
  let := hp
  have ht' : t∈Ioo (-b) b := ⟨by linarith [ht.1],ht.2.trans_lt hsb⟩
  have hθ' : θ∈Ioo (-b) b := abs_lt.mp hθb
  have hPair := orderedPair_continuous hAC (r:=r) ht' hθ'
  have hMap : Measurable (fun z : E×(E×E) => orderedPair A r t θ z.1 (Ψ z)) :=
    hPair.measurable.comp (measurable_fst.prodMk hΨ)
  have hRm : Measurable (read A r t θ Ψ) := by
    unfold read fromObservation
    exact measurable_fst.add (measurable_const.smul ((measurable_const.smul
      (measurable_fst.comp hMap)).add (measurable_const.smul (measurable_snd.comp hMap))))
  have hOut (x : E) : (gaussianPair E).map (fun z => read A r t θ Ψ (x,z)) =
      centerKernel p r (t^2+θ^2) x := by
    have hR := v13_ordered_gain_law hk ha hr hr1 hU hsc hLip x₀ hmode hs hsb he x A hA₀ hAC hPos hDt θ t hθ hθb ht
    have hPx : Measurable (orderedPair A r t θ x) := hPair.measurable.comp measurable_prodMk_left
    have hh := ordered_law_after_preserving_map p x r θ t A (fun z => Ψ (x,z))
      (hΨ.comp measurable_prodMk_left).aemeasurable (hLaw x) hPx hR
    exact map_observation_center p hr t θ x (hMap.comp measurable_prodMk_left) hh
  exact ⟨hRm,hOut⟩

/-- The true law can be evaluated through the original random
history/tape product certificate, not by conditioning on a deterministic
center or replacing the adaptive tape by an unrelated sample. -/
theorem mix_actual_read {Ω : Type*} [MeasurableSpace Ω]
    (H : Measure Ω) (m : Measure E) [IsProbabilityMeasure m]
    {pick : Ω→E×(E×E)} (hPick : MeasurePreserving pick H (m.prod (gaussianPair E)))
    {B : E×(E×E)→E} (hB : Measurable B) (K : Kernel E E)
    (hOut : ∀ x, (gaussianPair E).map (fun z => B (x,z))=K x) :
    H.map (B ∘ pick) = K ∘ₘ m := by
  have hK : readKernel (gaussianPair E) B=K := by
    ext x s hs
    rw [readKernel_apply _ hB,hOut]
  rw [← Measure.map_map hB hPick.measurable,hPick.map_eq,← readKernel_mix m _ hB,hK]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem endpoint_force_and_clock {r R δ : ℝ} (hR : 0<R) (hR1 : R≤1/2)
    (A : ℝ→ℝ→E→E→E) (f : ℝ→E→E) (x : E)
    (Ψ : ℝ→E×E) (u : ℝ) (V : E)
    (hΨ : HasDerivAt Ψ
      (δ • (V,f r x-f (r*Real.sqrt (1-(Real.sqrt (1-R^2))^2))
        (x+(r*Real.sqrt (1-R^2)) • A (Real.sqrt (1-R^2)) 0 x (Ψ u).1))) u) :
    let s := Real.sqrt (1-R^2)
    let Y := read A r s 0 (fun _ => Ψ u) (x,(Ψ u))
    orderedForce A f r x (Ψ u).1 (Ψ u).2 s 0 = f (r*R) Y ∧
    HasDerivAt (fun t => (Ψ t).2) (δ • (f r x-f (r*R) Y)) u := by
  intro s Y
  obtain ⟨_,_,hr⟩ := local_clock_gain hR hR1
  have hh : Real.sqrt (1-s^2)=R := hr
  constructor
  · rw [orderedForce_eq_read A f r s 0 (fun _ : E×(E×E)=>Ψ u) (x,Ψ u)]
    change f (r*Real.sqrt (1-s^2-0^2)) Y = _
    simp only [zero_pow (by norm_num : (2:ℕ)≠0),sub_zero,hh]
  · have h := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt u hΨ
    change HasDerivAt (fun t => (Ψ t).2) (δ • (f r x-f (r*Real.sqrt (1-s^2))
      (x+(r*s) • A s 0 x (Ψ u).1))) u at h
    rw [hh] at h
    simpa only [Y,read_axis] using h

end
end ColdStartV13.FreshIdealGaussianRead

#print axioms ColdStartV13.FreshIdealGaussianRead.read_law_of_actual_witnesses
#print axioms ColdStartV13.FreshIdealGaussianRead.mix_actual_read
#print axioms ColdStartV13.FreshIdealGaussianRead.endpoint_force_and_clock
