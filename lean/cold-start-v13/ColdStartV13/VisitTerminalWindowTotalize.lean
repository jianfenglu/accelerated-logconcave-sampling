import ColdStartV13.VisitTerminalNativeWindowFields
namespace ColdStartV13.VisitTerminalWindowTotalize
open Set Real MeasureTheory
open ColdStartV13.VisitGeneralGainClock ColdStartV13.VisitGeneralGainMatrix
noncomputable section

/-- Totalize a precision only off of its full legal window. In particular,
no part of the upper window and no part of the noisy lower row is trimmed. -/
def clip (a v p:ℝ):ℝ:=max a (min v p)
def gain (g:ℝ→ℝ)(a v p:ℝ):ℝ:=g (clip a v p)

theorem clip_mem {a v:ℝ}(h:a≤v)(p:ℝ):clip a v p∈Icc a v:=
  ⟨le_max_left ..,max_le h (min_le_left ..)⟩

theorem clip_eq {a v p:ℝ}(h:p∈Icc a v):clip a v p=p:=by
  unfold clip
  rw [min_eq_right h.2,max_eq_right h.1]

theorem same_gain (g:ℝ→ℝ){a v p:ℝ}(h:p∈Icc a v):gain g a v p=g p:=by
  rw [gain,clip_eq h]

theorem same_time (g:ℝ→ℝ){a v p:ℝ}(h:p∈Icc a v):
    time (gain g a v) v p=time g v p:=by
  rw [time,time,same_gain g (show v∈Icc a v from ⟨h.1.trans h.2,le_rfl⟩),same_gain g h]

theorem chart {g s:ℝ→ℝ}{a v m η:ℝ}(w:Chart g s a v m η):
    Chart (gain g a v) s a v m η:=by
  refine ⟨⟨w.start,w.gap,w.rate,?_,?_,w.lower⟩,?_,w.positiveNoise,?_⟩
  · intro p hp
    rw [same_gain g hp]
    exact w.positive p hp
  · intro p hp
    exact (w.derivative p hp).congr
      (fun q hq=>congrArg log (same_gain g hq)) (congrArg log (same_gain g hp))
  · exact w.measurable.comp (by unfold clip;fun_prop)
  · intro p hp
    rw [same_gain g hp]
    exact w.noise p hp

theorem all_time {g s:ℝ→ℝ}{a v m η:ℝ}(w:Chart g s a v m η)(p:ℝ):
    exp (-time (gain g a v) v p)*gain g a v v = g (clip a v p):=by
  have hav:a≤v:=by linarith [w.gap]
  have hv:v∈Icc a v:=⟨hav,le_rfl⟩
  have hp:clip a v p∈Icc a v:=clip_mem hav p
  have ha:0<gain g a v p:=w.positive _ hp
  have hb:0<gain g a v v:=by rw [same_gain g hv]; exact w.positive _ hv
  change exp (-time (gain g a v) v p)*gain g a v v = gain g a v p
  rw [time,neg_sub,exp_sub,exp_log ha,exp_log hb,div_mul_cancel₀ _ hb.ne']

theorem all_legal {g s:ℝ→ℝ}{a v m η:ℝ}(w:Chart g s a v m η)(p:ℝ):
    0<gain g a v p ∧ (gain g a v p)^2<1:=by
  have h:=clip_mem (a:=a) (v:=v) (by linarith [w.gap]) p
  change 0<g (clip a v p) ∧ (g (clip a v p))^2<1
  exact ⟨w.positive _ h,by linarith [(w.bounds h).1]⟩
end
end ColdStartV13.VisitTerminalWindowTotalize
#print axioms ColdStartV13.VisitTerminalWindowTotalize.chart
#print axioms ColdStartV13.VisitTerminalWindowTotalize.all_time
