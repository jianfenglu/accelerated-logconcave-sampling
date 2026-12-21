import ColdStartV13.PrefixLaws
import ColdStartV13.TriangularCoordinates
import ColdStartV13.ConditionalQuantileHomeomorph

/-! # A genuine multidimensional triangular rearrangement by Fin recursion -/
namespace ColdStartV13.KnotheRearrangement

open MeasureTheory ProbabilityTheory Function Set
open ColdStartV13.PrefixCoordinates ColdStartV13.PrefixLaws
open ColdStartV13.GaussianFiberTails ColdStartV13.TriangularCoordinates
open ColdStartV13.ConditionalQuantileHomeomorph
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem probability_eq_zero_dim {a b : Measure (Vec 0)}
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] : a = b := by
  ext s hs
  by_cases h : s.Nonempty
  · obtain ⟨x,hx⟩ := h
    have hS : s = univ := Set.eq_univ_of_forall fun y => by
      have he : y = x := funext fun i => Fin.elim0 i
      rwa [he]
    rw [hS,measure_univ,measure_univ]
  · rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty,measure_empty]

theorem triangular_rearrangement {n : ℕ} {p q : Vec n → ℝ}
    (hp : GaussianJetBound p) (hq : GaussianJetBound q)
    (hIp : Integrable p volume) (hIq : Integrable q volume)
    (hMp : ∫ x, p x ∂volume = 1) (hMq : ∫ x, q x ∂volume = 1) :
    ∃ P : Vec n ≃ₜ Vec n, ContDiff ℝ 1 (P : Vec n → Vec n) ∧
      ContDiff ℝ 1 (P.symm : Vec n → Vec n) ∧
      (law p).map P = law q ∧ PositiveTriangle P := by
  induction n with
  | zero =>
    let : IsProbabilityMeasure (law p) := law_probability hIp (fun x => (hp.2.1 x).le) hMp
    let : IsProbabilityMeasure (law q) := law_probability hIq (fun x => (hq.2.1 x).le) hMq
    refine ⟨Homeomorph.refl _,contDiff_id,contDiff_id,?_,?_⟩
    · change (law p).map id = law q
      rw [Measure.map_id]
      exact probability_eq_zero_dim
    · exact ⟨fun _ i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨hpP,hpI,hpM,hpF,hpFm,hpC,hpLaw⟩ := prefix_law_step hp hIp
    obtain ⟨hqP,hqI,hqM,hqF,hqFm,hqC,hqLaw⟩ := prefix_law_step hq hIq
    have hMP := hpM.trans hMp
    have hMQ := hqM.trans hMq
    let : IsProbabilityMeasure (law (prefixDensity p)) :=
      law_probability hpI (fun x => (hpP.2.1 x).le) hMP
    let : IsProbabilityMeasure (law (prefixDensity q)) :=
      law_probability hqI (fun x => (hqP.2.1 x).le) hMQ
    obtain ⟨P,hP,hPi,hMap,hTri⟩ := ih hpP hqP hpI hqI hMP hMQ
    obtain ⟨F,hF,hFi,hFmap,hPre,hPos⟩ :=
      extend_homeomorph hpF hqF hpFm hqFm hpC hqC P hP hPi hMap
    let L := splitHomeo n
    let S := (L.trans F).trans L.symm
    have hL : ContDiff ℝ 1 (L : Vec (n+1) → Vec n × ℝ) :=
      (splitLast n).toContinuousLinearEquiv.contDiff
    have hLi : ContDiff ℝ 1 (L.symm : (Vec n × ℝ) → Vec (n+1)) :=
      (splitLast n).symm.toContinuousLinearEquiv.contDiff
    have hS : ContDiff ℝ 1 (S : Vec (n+1) → Vec (n+1)) := hLi.comp (hF.comp hL)
    have hSi : ContDiff ℝ 1 (S.symm : Vec (n+1) → Vec (n+1)) := hLi.comp (hFi.comp hL)
    have hSm : (law p).map S = law q := by
      have h : (S : Vec (n+1) → Vec (n+1)) = L.symm ∘ F ∘ L := rfl
      rw [h,← Measure.map_map L.symm.continuous.measurable (F.continuous.comp L.continuous).measurable,
        ← Measure.map_map F.continuous.measurable L.continuous.measurable]
      change (((law p).map (splitHomeo n)).map F).map L.symm = _
      rw [hpLaw,hFmap,← hqLaw]
      change ((law q).map L).map L.symm = _
      rw [Measure.map_map L.symm.continuous.measurable L.continuous.measurable]
      rw [show ((L.symm : Vec n × ℝ → Vec (n+1)) ∘ L) = id from funext L.symm_apply_apply,
        Measure.map_id]
    have hPr (x : Vec (n+1)) : Fin.init (S x) = P (Fin.init x) := by
      change Fin.init (@Fin.snoc n (fun _ => ℝ) (F (L x)).1 (F (L x)).2) = _
      rw [Fin.init_snoc,hPre]
      rfl
    have hLa (x : Vec (n+1)) :
        S x (Fin.last n) = (F (Fin.init x,x (Fin.last n))).2 := by
      change @Fin.snoc n (fun _ => ℝ) (F (L x)).1 (F (L x)).2 (Fin.last n) = _
      rw [Fin.snoc_last]
      rfl
    exact ⟨S,hS,hSi,hSm,positive_triangle_lift hTri hF hPos hPr hLa⟩

end
end ColdStartV13.KnotheRearrangement
