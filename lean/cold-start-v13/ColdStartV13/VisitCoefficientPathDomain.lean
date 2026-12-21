import ColdStartV13.VisitCoefficientPhysicalPath
import Mathlib.Topology.MetricSpace.Thickening
/-! Both literal interpolation families extend across both endpoints of
the parameter interval, while preserving the full coefficient norm. -/
namespace ColdStartV13.VisitCoefficientPathDomain
open Real Set MeasureTheory Filter Finset Metric
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.ClockScheduledRetainedColumn
open scoped Topology
noncomputable section
variable {n p H : ℕ}

def Regular (β : ℝ) (S : Set ℝ) (e h : ℝ→Fin n→ℝ) : Prop :=
  ∃ J : Set ℝ,IsCompact J ∧ (∀ t∈S,J∈𝓝 t) ∧
    (∀ s∈J,∀ i,HasDerivAt (fun r=>e r i) (h s i) s) ∧
    (∀ i,ContinuousOn (fun s=>h s i) J) ∧ ∀ s∈J,mass (e s)=β^2

theorem complete (β : ℝ) (S : Set ℝ) (hS : IsCompact S)
    (a : ℝ→Fin n→ℝ) (b : Fin n→ℝ) (hd : ∀ t i,HasDerivAt (fun s=>a s i) (b i) t)
    (hm : ∀ t∈S,mass (a t)<β^2) :
    Regular β S (fun t=>full β (a t)) (fun t=>tangent β (a t) b) := by
  have ha (i : Fin n) : Continuous (fun t=>a t i) := continuous_iff_continuousAt.mpr (fun t=>(hd t i).continuousAt)
  have hm' : Continuous (fun t=>mass (a t)) := continuous_finsetSum _ (fun i _=>(ha i).pow 2)
  let O := {t | mass (a t)<β^2}
  have ho : IsOpen O := isOpen_lt hm' continuous_const
  obtain ⟨δ,hδ,hOK⟩ := hS.exists_cthickening_subset_open ho hm
  let J := cthickening δ S
  have hc : IsCompact J := hS.cthickening
  have ht : ∀ t∈S,J∈𝓝 t := mem_nhdsSet_iff_forall.mp (cthickening_mem_nhdsSet _ hδ)
  have hOK' (t : ℝ) (h : t∈J) : mass (a t)<β^2 := hOK h
  refine ⟨J,hc,ht,fun s hs => tangent_deriv _ (hd s) (hOK' s hs),?_,
    fun s hs=>fixed_norm β _ (hOK' s hs).le⟩
  intro i
  induction i using Fin.lastCases with
  | cast i => simpa only [tangent,Fin.lastCases_castSucc] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ=>b i) J)
  | last =>
    simp only [tangent,Fin.lastCases_last]
    have hdot : Continuous (fun t=>dot (a t) b) := continuous_finsetSum _ (fun i _=>(ha i).mul_const _)
    exact hdot.neg.continuousOn.div (Real.continuous_sqrt.comp (continuous_const.sub hm')).continuousOn
      (fun t ht=>(Real.sqrt_pos.mpr (sub_pos.mpr (hOK' t ht))).ne')

theorem local_box (hp : 1≤p) (ζ : Reduction p H) (j : Fin (size p H)) {s β : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hb : 1/2≤β^2) :
    Regular β (Icc (0:ℝ) 1) (fun t=>full β (localRetained ζ j s t))
      (fun t=>tangent β (localRetained ζ j s t) (localDirection ζ j s)) := by
  apply complete _ _ isCompact_Icc
  · intro t i
    unfold localRetained localDirection
    split_ifs
    · simpa only [one_mul] using (hasDerivAt_id' t).mul_const (retained p H ζ s i)
    · exact hasDerivAt_const _ _
  · intro t ht
    have hh := local_mass hp ζ j s t ht
    nlinarith [hs.1,hs.2,mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]

theorem initial_box (hp : 1≤p) (ζ : Reduction p H) {s β : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hb : 1/2≤β^2) :
    Regular β (Icc (0:ℝ) s) (fun t=>full β (retained p H ζ t))
      (fun t=>tangent β (retained p H ζ t) (bare p H ζ)) := by
  apply complete _ _ isCompact_Icc
  · intro t i
    simpa only [retained,one_mul] using (hasDerivAt_id' t).mul_const (bare p H ζ i)
  · intro t ht
    have hh := retained_mass hp ζ t
    have ht16 := ht.2.trans hs.2
    nlinarith [ht.1,ht16,mul_nonneg ht.1 (sub_nonneg.mpr ht16)]
end
end ColdStartV13.VisitCoefficientPathDomain
#print axioms ColdStartV13.VisitCoefficientPathDomain.local_box
#print axioms ColdStartV13.VisitCoefficientPathDomain.initial_box
