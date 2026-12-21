import ColdStartV13.VisitCoefficientActualEightPortWiring

namespace ColdStartV13.VisitCoefficientFullCubeLaw
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitFreshLocalRows (Times)
open ColdStartV13.VisitGrid (time tilt)
open ColdStartV13.VisitFreshOrderedLaw (pairRead)
open ColdStartV13.VisitCoefficientActualEightPortWiring (SmoothGenuine)
open ColdStartV13.VisitCoefficientDerivativeFixture (R s tube tiltRadius geo)
open ColdStartV13.GainAngleFlow (AngleState)
open ColdStartV13.GainAngleRead (orderedRead)
open ColdStartV13.GibbsCurvature (scaledPotential gibbs)
open ColdStartV13.GaussianObservationTwo (pairObservationJoint)
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 780000
variable {d : ℕ}
local notation "X" => V (Fin d)
local notation "Z" => X×X

/-- Exact two-leg posterior law of the very orbit used in the
all-cube feedback argument. No independently selected comparison
orbit and no uniqueness hypothesis are required at the caller. -/
theorem actual (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1)
    (A : ℝ→ℝ→X→X→X) (φ : X→X≃X) (Ψ : X→ℝ→Z→Z)
    (HG : SmoothGenuine C r A φ Ψ) (u : Times) (x : X) :
    let Γ := (stdGaussian X).prod (stdGaussian X)
    let g := time C.p (R C) u.2.1
    let h := tilt (R C) C.L u.2.2
    let T := pairRead A r x g h ∘ Ψ x u.1
    g^2+h^2<1 ∧ Measurable T ∧
      Γ.map T=(pairObservationJoint (gibbs (scaledPotential C.U C.a)) x r g h).fst := by
  intro Γ g h T
  obtain ⟨hs,_,hb,he,hT,_,hH⟩ := geo C
  have hp : 0<tube C := hs.trans hb
  have hg := hT _ u.2.1.2
  have hh := hH _ u.2.2.2
  have hgI : g∈Ioo (-(tube C)) (tube C) :=
    ⟨(neg_lt_zero.mpr hp).trans_le hg.1,hg.2.trans_lt hb⟩
  have hPos : 0<1-g^2-h^2 := HG.2.2.2.1 _ hgI _ hh.2
  have hpart {v c : ℝ} (hv : v∈Ioo (-(tube C)) (tube C)) :
      ContDiff ℝ 1 (fun y : Z=>A v c y.1 y.2) := by
    rw [←contDiffOn_univ]
    have H : ContDiff ℝ 1 (fun y : Z=>(v,c,y.1,y.2) : Z→AngleState X) := by fun_prop
    exact HG.2.1.comp H.contDiffOn (fun _ _=>⟨hv,mem_univ _⟩)
  have hG : Measurable (fun y : Z=>A h 0 x y.2) :=
    (hpart (c:=0) hh.1).continuous.measurable.comp (measurable_const.prodMk measurable_snd)
  have hx : Measurable (fun y : Z=>x+(r*h) • A h 0 x y.2) :=
    measurable_const.add ((measurable_const : Measurable (fun _ : Z=>r*h)).smul hG)
  have hW : Measurable (fun y : Z=>orderedRead A r x y.1 y.2 g h) :=
    (hpart (c:=h) hgI).continuous.measurable.comp (hx.prodMk measurable_fst)
  have hR : Measurable (pairRead A r x g h) := hW.prodMk hG
  have hpres : MeasurePreserving (Ψ x u.1) Γ Γ := ((HG.1.2.2.2 x).2 u.1 u.1.2).1
  refine ⟨by linarith,hR.comp hpres.measurable,?_⟩
  change Γ.map (pairRead A r x g h ∘ Ψ x u.1)=_
  rw [←Measure.map_map hR hpres.measurable,hpres.map_eq]
  exact OrderedGainLaw.v13_ordered_gain_law C.hk C.pars.1 hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode
    hs hb he x A HG.1.1 HG.2.1 HG.2.2.2.1 HG.1.2.1 h g hh.2 (abs_lt.mpr hh.1) hg

end
end ColdStartV13.VisitCoefficientFullCubeLaw
#print axioms ColdStartV13.VisitCoefficientFullCubeLaw.actual
