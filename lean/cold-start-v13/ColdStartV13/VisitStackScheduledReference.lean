import ColdStartV13.VisitStackConditionalReference
import ColdStartV13.ClockScheduledPathWords
import ColdStartV13.HeatEquation

namespace ColdStartV13.VisitStackScheduledReference
open MeasureTheory
open ColdStartV13.VisitStackConditionalReference ColdStartV13.VisitController
open ColdStartV13.ClockScheduledPathWords ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.GaussianObservationTwo ColdStartV13.VisitArrayConditioning
noncomputable section

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {d p : ℕ} {q L : ℝ}
local notation "E" => Space d

theorem heat_eq (μ : Measure E) (r : ℝ) (x : E) :
    heat μ r x=ColdStartV13.HeatEquation.density μ (r^2) x := rfl

theorem local_noise_scale (g h : ℝ) : noiseScale g h=radial g h := by
  unfold noiseScale gainNorm radial
  rw [Real.sq_sqrt (add_nonneg (sq_nonneg g) (sq_nonneg h))]
  congr 1
  ring

/-- Same physical ancestor word, exact radius and conditional
center, not a fresh independent Gibbs reference. -/
theorem ancestral (F : Frame p q L E) (R : Reads p Y E) (hp : 1≤p)
    (μ : Measure E) (i : Clock p) (l : List (Clock p)) (xy : E×Y) :
    heat μ (radius q i l) (inputs F R i l xy).1 =
      ColdStartV13.HeatEquation.density μ (rem (prefixWord q i l : Word p Y E))
        (read F R (prefixWord q i l : Word p Y E) xy) := by
  rw [prefix_rem F.q_ceil,prefix_read F R hp,heat_eq]

/-- The exact local final conditional reference in the two physical
gains is the same selected cube center and remaining path variance. -/
theorem local_grid (F : Frame p q L E) (R : Reads p Y E) (hp : 1≤p)
    (μ : Measure E) (i : Clock p) (l : List (Clock p)) (b : Cube p) (xy : E×Y) :
    let r := radius q i l
    let hr := radius_bounds F.q_pos F.q_ceil i l
    let x := inputs F R i l xy
    heat μ (r*noiseScale (tAt p (q^2) b) (θAt p (q^2) L b))
        (F.localSolve r hr.1 hr.2 x.1 x.2.1 x.2.2 b) =
      ColdStartV13.HeatEquation.density μ
        (rem (addCube (q:=q) (L:=L) (prefixWord q i l : Word p Y E) i l b))
        (read F R (addCube (q:=q) (L:=L) (prefixWord q i l : Word p Y E) i l b) xy) := by
  intro r hr x
  rw [cube_rem F _ _ _ _ (prefix_rem F.q_ceil _ _),cube_read F R hp,heat_eq,local_noise_scale,scale]
/-- Continuous local clock output at arbitrary real u. The
remaining radius is r q² on exactly the same fixed path. -/
theorem local_clock (F : Frame p q L E) (R : Reads p Y E) (hp : 1≤p)
    (μ : Measure E) (i : Clock p) (l : List (Clock p)) (u : ℝ) (xy : E×Y) :
    let r := radius q i l
    heat μ (r*noiseScale (endpoint (q^2)) 0)
      ((inputs F R i l xy).1+(r*endpoint (q^2)) • render F R (.localW i l u 1 (1/2)) xy) =
      ColdStartV13.HeatEquation.density μ
        (rem (addOutput (q:=q) (prefixWord q i l : Word p Y E) i l u))
        (read F R (addOutput (q:=q) (prefixWord q i l : Word p Y E) i l u) xy) := by
  intro r
  have hp0 : 0≤1-(q^2)^2 := by
    have hq := F.q_ceil
    have h2 : 0≤q^2 := sq_nonneg q
    nlinarith [mul_nonneg h2 (sub_nonneg.mpr hq)]
  have he : noiseScale (endpoint (q^2)) 0=q^2 := by
    rw [local_noise_scale,radial,endpoint,Real.sq_sqrt hp0]
    rw [show 1-(1-(q^2)^2)-(0:ℝ)^2=(q^2)^2 from by ring,
      Real.sqrt_sq_eq_abs,abs_of_nonneg (sq_nonneg q)]
  rw [output_rem _ _ _ _ F.q_ceil (prefix_rem F.q_ceil _ _),addOutput,
    more_read,prefix_read F R hp,heat_eq,he]

/-- Continuous initial clock on the exact v=2t root word. -/
theorem initial_clock (F : Frame p q L E) (R : Reads p Y E) (μ : Measure E)
    {t : ℝ} (ht : t∈Set.Icc (0:ℝ) (1/2)) (xy : E×Y) :
    heat μ (Real.sqrt (1-t^2)) (xy.1+t • initialB F R (2*t) xy) =
      ColdStartV13.HeatEquation.density μ (rem (one t (.initial (2*t)) : Word p Y E))
        (read F R (one t (.initial (2*t)) : Word p Y E) xy) := by
  have h : 0≤1-t^2 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  rw [one_rem,one_read,heat_eq,Real.sq_sqrt h]
  rfl
end
end ColdStartV13.VisitStackScheduledReference
#print axioms ColdStartV13.VisitStackScheduledReference.ancestral
#print axioms ColdStartV13.VisitStackScheduledReference.local_grid
#print axioms ColdStartV13.VisitStackScheduledReference.local_clock
#print axioms ColdStartV13.VisitStackScheduledReference.initial_clock
