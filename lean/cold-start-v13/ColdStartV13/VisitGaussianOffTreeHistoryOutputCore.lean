import ColdStartV13.VisitGaussianOffTreeHistoryState

namespace ColdStartV13.VisitGaussianOffTreeHistoryOutput
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeLive ColdStartV13.VisitGaussianOffTreeHistoryState
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.ComparisonImpulseGrowth
open MeasureTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

private theorem radius_eq {p : ℕ} {a b : Config p d} (h : layout a=layout b) :
    a.row.radius=b.row.radius := congrArg (Label.r ∘ Layout.row) h

private theorem speed_eq {p : ℕ} {a b : Config p d} (h : layout a=layout b) :
    a.row.speed=b.row.speed := congrArg (Label.δ ∘ Layout.row) h

/-- The normalized reference shift is measurable on the measured entry
history plus the native elementary noise/child-return coordinates. -/
theorem normalized_measurable {H : Type*} [MeasurableSpace H] {C : Data d}
    {b k : ℕ} {cfg : Config C.p d} {s : H→State C.p d}
    (T : Family C b k cfg s) (S : H→E) (hS : Measurable S) :
    Measurable (fun y=>normalizedW C (s y) (S y)) := by
  let c := (cfg.row.radius*VisitShift.endpoint (VisitScales.R C.q (cfg.row.radius*cfg.row.speed)))⁻¹
  have he : (fun y=>normalizedW C (s y) (S y)) =
      fun y=>c • (S y-readCorrection (s y)) := by
    funext y
    simp only [normalizedW,radiusRatio,c,radius_eq (T.layout y),speed_eq (T.layout y)]
  rw [he]
  exact (hS.sub (correction_measurable T)).const_smul c

/-- The actual solved force table is jointly continuous in the
entering center and both physical coordinates at fixed native geometry. -/
theorem force_continuous (C : Data d) {r R δ : ℝ} (hv : Valid C r R δ) (j : Cube C.p) :
    Continuous (fun y : E×(E×E)=>forceFit C hv y.1 y.2 j) := by
  have hrhs : Continuous (fun y : E×(E×E)=>rhs C r R y.1 y.2) := by
    apply continuous_pi
    intro i
    have hx : Continuous (fun y : E×(E×E)=>y.1) := continuous_fst
    have hW : Continuous (fun y : E×(E×E)=>y.2.1) := continuous_fst.comp continuous_snd
    have hG : Continuous (fun y : E×(E×E)=>y.2.2) := continuous_snd.comp continuous_snd
    exact (hx.add (hW.const_smul (r*tAt C.p R i))).add (hG.const_smul (r*θAt C.p R C.L i))
  have he := solve_lipschitz _ _ (force_lip C hv) (budget C hv).1 (contracts C hv)
  exact (force_lip C hv j).continuous.comp ((continuous_apply j).comp (he.continuous.comp hrhs))

/-- Every row of the literal rebuilt affine grid has a measurable formal
center before either child is evaluated. -/
theorem grid_center {H : Type*} [MeasurableSpace H] {C : Data d}
    {b k : ℕ} {cfg : Config C.p d} {s : H→State C.p d}
    (T : Family C b k cfg s) (S G : H→E) (hS : Measurable S) (hG : Measurable G)
    (j : Cube C.p) :
    Measurable (fun h=>toLp 2 (gridRows C.q C.L (s h).cfg (fun i=>S h i) (fun i=>G h i) j).center : H→E) := by
  let r := cfg.row.radius
  let R := VisitScales.R C.q (cfg.row.radius*cfg.row.speed)
  let α := tAt C.p R j/VisitShift.endpoint R
  let β := r*θAt C.p R C.L j
  have he : (fun h=>toLp 2 (gridRows C.q C.L (s h).cfg (fun i=>S h i) (fun i=>G h i) j).center : H→E) =
      fun h=>toLp 2 (s h).cfg.row.center+α • S h+β • G h := by
    funext h
    simp only [gridRows,α,β,r,R,radius_eq (T.layout h),speed_eq (T.layout h)]
    ext i
    rfl
  rw [he]
  exact (T.y.add (hS.const_smul α)).add (hG.const_smul β)

end
end ColdStartV13.VisitGaussianOffTreeHistoryOutput
#print axioms ColdStartV13.VisitGaussianOffTreeHistoryOutput.normalized_measurable
#print axioms ColdStartV13.VisitGaussianOffTreeHistoryOutput.force_continuous
#print axioms ColdStartV13.VisitGaussianOffTreeHistoryOutput.grid_center
