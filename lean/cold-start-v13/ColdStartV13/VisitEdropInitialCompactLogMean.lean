import ColdStartV13.VisitEdropInitialCompactLog
import ColdStartV13.VisitEdropInitialCompactGrowth
import ColdStartV13.VisitEdropInitialSignedSetup
import ColdStartV13.VisitEdropInitialCompactPhase

namespace ColdStartV13.VisitEdropInitialCompactLogMean
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitEdropInitialCompactLog ColdStartV13.VisitEdropInitialCompactPhase
open ColdStartV13.VisitEdropInitialSignedSetup ColdStartV13.VisitEdropInitialCompactGrowth
open ColdStartV13.VisitEdropInitialCompactTape ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitInitialEntropyMaterial ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.ExponentialSquareMoment ColdStartV13.ComparisonMomentStep
open ColdStartV13.VisitImpulseClockTame ColdStartV13.RelativeDeBruijn
noncomputable section
variable {d h p : ℕ}
local notation "X" => Space d
local notation "Ω" => (X×X)×(X×ArraySpace (Total p (h+1)+1) d)

def rootRead (v : (ℝ×ℝ)×Ω) : X×X :=
  let r := VisitEdropInitialCompactPhase.read (p:=p) (h:=h) v
  (r.1,r.2.1)

theorem read_measurable : Measurable (rootRead (p:=p) (h:=h) (d:=d)) :=
  (measurable_fst.prodMk measurable_snd.fst).comp VisitEdropInitialCompactPhase.read_measurable

theorem read_norm (hp : 1≤p) {s w : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hw : 10≤w) (a : Ω) :
    ‖rootRead (p:=p) (h:=h) ((s,w),a)‖≤4*‖a‖ := by
  have hx : ‖a.1.2‖≤‖a‖ := (norm_snd_le a.1).trans (norm_fst_le a)
  have hZ := (draw_root (h:=h) hp hs hw ((a.1.1,a.2.1),a.2.2))
  have hv : ‖(draw (p:=p) (h:=h) ((s,w),((a.1.1,a.2.1),a.2.2))).1‖≤4*‖a‖ := by
    apply hZ.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    change max (max ‖a.1.1‖ ‖a.2.1‖) ‖a.2.2‖ ≤ ‖a‖
    exact max_le (max_le ((norm_fst_le a.1).trans (norm_fst_le a))
      ((norm_fst_le a.2).trans (norm_snd_le a))) ((norm_snd_le a.2).trans (norm_snd_le a))
  change ‖(a.1.2,(draw (p:=p) (h:=h) ((s,w),((a.1.1,a.2.1),a.2.2))).1)‖≤_
  rw [Prod.norm_def,max_le_iff]
  exact ⟨hx.trans (by nlinarith only [norm_nonneg a]),hv⟩

def mean (C : Data d) (Λ : Measure (X×X)) (s w : ℝ) : ℝ :=
  ∫ z,row C (rootRead (p:=C.p) (h:=h) ((s,w),z))
    ∂VisitEdropInitialCompactPhase.source (p:=C.p) (h:=h) Λ

def original (q : Setup d h) : ℝ :=
  ∫ y,j q.ref q.root q.chart (1/2) y ∂q.law

/-- True same raw measure and original chart, with only the literal
old root/read marginal retained. -/
theorem fixed (q : Setup d h) (hξ : 0<q.ξ) (hw : 10≤q.w) :
    original q=mean (h:=h) q.C q.phase q.length q.w := by
  let F : X×(X×X)→ℝ := fun z=>row q.C (z.1,z.2.1)
  let R : q.M→X×(X×X) := fun y=>(y.1,(readBlock 0 y.2,(lift q.b).adjoint y.2))
  have hF : Measurable F := (row_measurable q.C).comp (measurable_fst.prodMk measurable_snd.fst)
  have hR : Measurable R := measurable_fst.prodMk
    (((readBlock (d:=d) (0:Fin (q.n+1))).continuous.measurable.comp measurable_snd).prodMk
      ((lift q.b).adjoint.continuous.measurable.comp measurable_snd))
  have hLaw : q.law.map R=push (p:=q.C.p) (h:=h) q.phase q.length q.w :=
    VisitEdropInitialCompactPhase.actual (h:=h) q.C q.depth hξ q.history q.jstep q.time q.g₁ q.g₂ hw
  have hread : Measurable (fun z : (X×X)×(X×ArraySpace (Total q.C.p (h+1)+1) d)=>
      VisitEdropInitialCompactPhase.read (p:=q.C.p) (h:=h) ((q.length,q.w),z)) :=
    VisitEdropInitialCompactPhase.read_measurable.comp (measurable_const.prodMk measurable_id)
  calc
    _ = ∫ y,F (R y) ∂q.law := integral_congr_ae (ae_of_all _ (raw_eq q.C))
    _ = ∫ z,F z ∂q.law.map R := (integral_map hR.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ z,F z ∂push (p:=q.C.p) (h:=h) q.phase q.length q.w := by rw [hLaw]
    _ = _ := integral_map hread.aemeasurable hF.aestronglyMeasurable

end
end ColdStartV13.VisitEdropInitialCompactLogMean
#print axioms ColdStartV13.VisitEdropInitialCompactLogMean.read_norm
#print axioms ColdStartV13.VisitEdropInitialCompactLogMean.fixed
