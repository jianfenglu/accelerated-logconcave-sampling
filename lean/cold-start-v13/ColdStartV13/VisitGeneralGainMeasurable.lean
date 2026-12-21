import ColdStartV13.VisitGeneralGainClock

namespace ColdStartV13.VisitGeneralGainMeasurable
open Set Real MeasureTheory
open ColdStartV13.VisitGeneralGainClock
noncomputable section

def gainClamp (gain : ℝ→ℝ) (a v : ℝ) (p : ℝ) : ℝ := gain (max a (min v p))

theorem gainClamp_eq {gain : ℝ→ℝ} {a v : ℝ} {p : ℝ} (hp : p∈Icc a v) :
    gainClamp gain a v p = gain p := by
  unfold gainClamp
  rw [min_eq_right hp.2,max_eq_right hp.1]

theorem window_gainClamp {gain speed : ℝ→ℝ} {a v m : ℝ}
    (w : Window gain speed a v m) : Window (gainClamp gain a v) speed a v m := by
  refine ⟨w.start,w.gap,w.rate,fun p hp=>?_,fun p hp=>?_,w.lower⟩
  · rw [gainClamp_eq hp]
    exact w.positive p hp
  · refine (w.derivative p hp).congr ?_ ?_
    · intro q hq
      rw [gainClamp_eq hq]
    · rw [gainClamp_eq hp]

theorem time_gainClamp {gain speed : ℝ→ℝ} {a v m : ℝ}
    (w : Window gain speed a v m) : Continuous (time (gainClamp gain a v) v) := by
  let b := fun q : ℝ => max a (min v q)
  have hb : Continuous b := (continuous_const.max (continuous_const.min continuous_id))
  have h : a≤v := by linarith [w.gap]
  have hbm : MapsTo b univ (Icc a v) :=
    fun q _=>⟨le_max_left _ _,max_le h (min_le_left _ _)⟩
  have hf : ContinuousOn (fun q => log (gain q)) (Icc a v) :=
    fun q hq => (w.derivative q hq).continuousWithinAt
  have hL : Continuous (fun q => log (gainClamp gain a v q)) :=
    continuousOn_univ.mp (hf.comp hb.continuousOn hbm)
  exact continuous_const.sub hL

theorem time_gainClamp_eq {gain speed : ℝ→ℝ} {a v m : ℝ}
    (w : Window gain speed a v m) {p : ℝ} (hp : p∈Icc a v) :
    time (gainClamp gain a v) v p=time gain v p := by
  unfold time
  rw [gainClamp_eq hp,gainClamp_eq ⟨by linarith [w.gap],le_rfl⟩]

#print axioms window_gainClamp
#print axioms time_gainClamp
end
end ColdStartV13.VisitGeneralGainMeasurable
