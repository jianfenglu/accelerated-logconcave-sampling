import ColdStartV13.FreshChartWidth
import ColdStartV13.GainAngleWindow
import ColdStartV13.FreshJointOrderedClock
import ColdStartV13.FreshIdealGaussianRead

/-! Actual source-wide ordered and Gaussian-skew witness on the physical
graded cube. The fixed row tape is used throughout; the theorem does
not assume another exact two-gain kernel or an independent sample. -/
namespace ColdStartV13.FreshJointPhysical
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.FreshChartWidth ColdStartV13.FreshJointOrderedClock
open ColdStartV13.FreshJointMeasure ColdStartV13.FreshIdealGaussianRead
open ColdStartV13.GainAngleFlow ColdStartV13.GainForwardClock ColdStartV13.GainAngleWindow
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitGrid ColdStartV13.VisitCenterTelescope ColdStartV13.VisitPathAccuracy
open scoped NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

set_option maxHeartbeats 650000 in
/-- Joint original witness with exact physical law at every cube point
and exact skew identity on the same tape, for the normalized prior. -/
theorem v13_joint_physical {Ω : Type*} [MeasurableSpace Ω]
    {U : E→ℝ} {κ a r R L δ : ℝ} (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀≤U x) (hR : 0<R) (hR1 : R≤1/2) (hL : 16≤L) (hδ : 0<δ)
    (p : ℕ) (H : Measure Ω) (m : Measure E) [IsProbabilityMeasure m]
    {pick : Ω→E×(E×E)} (hPick : MeasurePreserving pick H (m.prod (gaussianPair E))) :
    let s := ColdStartV13.VisitShift.endpoint R
    let e := (1-s)/16
    let b := (s+1)/2
    let F := scaledPotential U a
    let μ := gibbs F
    let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable ha
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode))
    let f := meanForce μ F
    ∃ A : ℝ→ℝ→E→E→E, ∃ Ψ : ℝ→E→(E×E)→(E×E),
      (∀ θ x w, A 0 θ x w=w) ∧
      ContDiffOn ℝ 1 (fun z : AngleState E => A z.1 z.2.1 z.2.2.1 z.2.2.2)
        (Ioo (-b) b ×ˢ (univ : Set (ℝ×(E×E)))) ∧
      (∀ t∈Ioo (-b) b, ∀ θ, |θ|≤e → ∀ x w, HasDerivAt (fun y => A y θ x w)
          (-r • f (r*Real.sqrt (1-t^2-θ^2)) (x+(r*t) • A t θ x w)) t) ∧
      (∀ x z, Ψ 0 x z=z) ∧
      Measurable (fun q : Icc (0:ℝ) 1 × (E×(E×E)) => Ψ q.1 q.2.1 q.2.2) ∧
      (∀ x z, ContinuousOn (fun u => (Ψ u x z).1) (Icc (0:ℝ) 1)) ∧
      (∀ x z, let W := fun u => (Ψ u x z).1
              let G := fun u => (Ψ u x z).2
              let C := fun u => A s 0 x (W u)
              (∀ u∈Icc (0:ℝ) 1, HasDerivAt G (δ • (f r x-f (r*R) (x+(r*s) • C u))) u) ∧
              ∀ u∈Icc (0:ℝ) 1,
                C u=C 0+δ • (∫ v in (0:ℝ)..u, deriv (angleImpulse A f r s x (W v) (G v)) 0)) ∧
      ∀ (u : Icc (0:ℝ) 1) (v z : ℝ), v∈Icc (0:ℝ) 1 → z∈Icc (0:ℝ) 1 →
        let t := time p R v
        let θ := tilt R L z
        H.map (read A r t θ (fun q => Ψ u q.1 q.2) ∘ pick) = centerKernel μ r (t^2+θ^2) ∘ₘ m := by
  intro s e b F μ hμ f
  let := hμ
  obtain ⟨hs,hs1,hsb,he,heb,_,_,hTilt⟩ := graded_angle_width hR hR1 hL
  have hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)) :=
    actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hK (q : ℝ) (hq : 0<q) (hqr : q≤r) : LipschitzWith K (f q) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hqr.trans hr1)
  obtain ⟨e',b',he',hb',_,_,A,hAC,hA₀,hEven,hPos,hDt⟩ :=
    smooth_even_angle_flow_exact_window hr hs hs1 f hf K hK
  subst e'; subst b'
  have hA : ContDiffOn ℝ 1 (fun z : AngleState E => A z.1 z.2.1 z.2.2.1 z.2.2.2)
      (Ioo (-b) b ×ˢ (univ : Set (ℝ×(E×E)))) := hAC
  obtain ⟨Ψ,h0,hM,hLaw,hWC,hClock⟩ :=
    joint_ordered_skew hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hsb he δ hδ
      A hA hA₀ hEven hPos hDt
  have hRad : Real.sqrt (1-s^2)=R := by
    have hR2 : R^2≤1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hR1) (by positivity : 0≤1/2+R)]
    change Real.sqrt (1-(Real.sqrt (1-R^2))^2)=R
    rw [Real.sq_sqrt (by linarith),sub_sub_cancel,Real.sqrt_sq hR.le]
  refine ⟨A,Ψ,hA₀,hA,hDt,h0,hM,hWC,?_,?_⟩
  · intro x z
    obtain ⟨hG,hC⟩ := hClock x z
    refine ⟨?_,hC⟩
    intro u hu
    have hh := hG u hu
    change HasDerivAt (fun v => (Ψ v x z).2)
      (δ • (f r x-f (r*Real.sqrt (1-s^2)) (x+(r*s) • A s 0 x (Ψ u x z).1))) u at hh
    rwa [hRad] at hh
  · intro u v z hv hz t θ
    have hS : Measurable (fun q : E×(E×E) => Ψ u q.1 q.2) := hM.comp measurable_prodMk_left
    have ht : t∈Icc 0 s := time_bounds p R hv.1 hv.2
    have hθ : |θ|≤e := hTilt z hz
    obtain ⟨hB,hB'⟩ := read_law_of_actual_witnesses hk ha hr hr1 hU hsc hLip x₀ hmode hs hsb he
      A hA₀ hA hPos hDt (fun q => Ψ u q.1 q.2) hS (hLaw u u.property) ht hθ (hθ.trans_lt heb)
    exact mix_actual_read H m hPick hB _ hB'

end
end ColdStartV13.FreshJointPhysical

#print axioms ColdStartV13.FreshJointPhysical.v13_joint_physical
