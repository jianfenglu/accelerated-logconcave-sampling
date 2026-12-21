import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Finite replay of an actual infinite product innovation tape. The
prefix and next draw are proved independent from their disjoint
coordinates; no fresh-noise hypothesis is imposed on the replay. -/
namespace ColdStartV13.InfiniteTapeReplay

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section

variable {H X Y : Type*} [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace Y]

def replay (T : ℕ → H×(X×Y) → X) : ℕ → H×(X×(ℕ→Y)) → X
  | 0,z => z.2.1
  | n+1,z => T n (z.1,replay T n z,z.2.2 n)

theorem replay_measurable (T : ℕ → H×(X×Y) → X)
    (hT : ∀ n, Measurable (T n)) (n : ℕ) : Measurable (replay T n) := by
  induction n with
  | zero => exact measurable_fst.comp measurable_snd
  | succ n ih =>
    exact (hT n).comp (measurable_fst.prodMk (ih.prodMk
      ((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd))))

omit [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace Y] in
theorem replay_congr_tape (T : ℕ → H×(X×Y) → X) (h : H) (x : X)
    (ν ν' : ℕ→Y) (n : ℕ) (hc : ∀ i<n, ν i = ν' i) :
    replay T n (h,x,ν) = replay T n (h,x,ν') := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [replay]
    rw [ih (fun i hi => hc i (by omega)),hc n (by omega)]

theorem restrict_next_law (q : ℕ → Measure Y) [∀ i, IsProbabilityMeasure (q i)] (n : ℕ) :
    (Measure.infinitePi q).map (fun z : ℕ→Y => ((Finset.range n).restrict z,z n)) =
      (Measure.pi fun i : Finset.range n => q i).prod (q n) := by
  let s := Finset.range n
  let t := ({n}:Finset ℕ)
  let j : t := ⟨n,by simp [t]⟩
  have hd : Disjoint s t := Finset.disjoint_singleton_right.mpr Finset.notMem_range_self
  have him : iIndepFun (fun i (z : ℕ→Y) => z i) (Measure.infinitePi q) :=
    iIndepFun_infinitePi (X:=fun _ => id) (fun _ => measurable_id)
  have hI := iIndepFun.indepFun_finset s t hd him (fun i => measurable_pi_apply i)
  have hI' : IndepFun s.restrict (fun z : ℕ→Y => z n) (Measure.infinitePi q) :=
    hI.comp measurable_id (measurable_pi_apply j)
  rw [hI'.map_prod_eq_prod_map_map (Finset.measurable_restrict s).aemeasurable
    (measurable_pi_apply n).aemeasurable,Measure.infinitePi_map_restrict,Measure.infinitePi_map_eval]

open Classical in
def fillPrefix (n : ℕ) (y₀ : Y) (a : Finset.range n → Y) (i : ℕ) : Y :=
  if hi : i<n then a ⟨i,Finset.mem_range.mpr hi⟩ else y₀

theorem fillPrefix_measurable (n : ℕ) (y₀ : Y) : Measurable (fillPrefix n y₀) := by
  apply Measurable.of_eval
  intro i
  unfold fillPrefix
  split
  · exact measurable_pi_apply _
  · exact measurable_const

omit [MeasurableSpace Y] in
theorem fillPrefix_check (n : ℕ) (y₀ : Y) (ω : ℕ→Y) (i : ℕ) (hi : i<n) :
    fillPrefix n y₀ ((Finset.range n).restrict ω) i = ω i := by
  unfold fillPrefix
  rw [dite_eq_left hi]
  rfl

theorem replay_next_law (q : ℕ → Measure Y) [∀ i, IsProbabilityMeasure (q i)]
    (π : Measure X) [IsProbabilityMeasure π] (T : ℕ → H×(X×Y) → X)
    (hT : ∀ n, Measurable (T n)) (h : H) (n : ℕ) (y₀ : Y) :
    (π.prod (Measure.infinitePi q)).map
      (fun z : X×(ℕ→Y) => (replay T n (h,z),z.2 n)) =
      ((π.prod (Measure.infinitePi q)).map (fun z => replay T n (h,z))).prod (q n) := by
  let ν := Measure.infinitePi q
  let S := Finset.range n
  let η : Measure (S→Y) := Measure.pi fun i : S => q i
  let lift : (X×(S→Y)) → X := fun z => replay T n (h,z.1,fillPrefix n y₀ z.2)
  let res : (ℕ→Y) → (S→Y) := S.restrict
  let splitter : (ℕ→Y) → ((S→Y)×Y) := fun ω => (res ω,ω n)
  have hres : Measurable res := Finset.measurable_restrict _
  have hsplit : Measurable splitter := hres.prodMk (measurable_pi_apply n)
  have hlift : Measurable lift :=
    (replay_measurable T hT n).comp (measurable_const.prodMk
      (measurable_fst.prodMk ((fillPrefix_measurable n y₀).comp measurable_snd)))
  have hl (z : X×(ℕ→Y)) : lift (z.1,res z.2) = replay T n (h,z) :=
    replay_congr_tape T h z.1 _ _ n (fillPrefix_check n y₀ z.2)
  have hP : (π.prod ν).map (Prod.map id res) = π.prod η := by
    rw [← Measure.map_prod_map π ν measurable_id hres, Measure.map_id]
    exact congrArg (π.prod) (Measure.infinitePi_map_restrict (μ:=q))
  have hM : (π.prod ν).map (Prod.map id splitter) = π.prod (η.prod (q n)) := by
    rw [← Measure.map_prod_map π ν measurable_id hsplit, Measure.map_id]
    exact congrArg (π.prod) (restrict_next_law q n)
  have hh : (π.prod η).map lift = (π.prod ν).map (fun z => replay T n (h,z)) := by
    rw [← hP, Measure.map_map hlift (measurable_id.prodMap hres)]
    congr 1
    exact funext hl
  let A := (MeasurableEquiv.prodAssoc : (X×(S→Y))×Y ≃ᵐ X×((S→Y)×Y))
  have ha : (((π.prod η).prod (q n)).map A) = π.prod (η.prod (q n)) :=
    Measure.prodAssoc_prod
  rw [← hh]
  have hmap := Measure.map_prod_map (π.prod η) (q n) hlift (measurable_id (α:=Y))
  rw [Measure.map_id, show Prod.map lift id = (Prod.map lift id ∘ A.symm) ∘ A by
    funext z; simp] at hmap
  rw [← Measure.map_map ((hlift.prodMap measurable_id).comp A.symm.measurable) A.measurable,ha,
    ← hM,Measure.map_map ((hlift.prodMap measurable_id).comp A.symm.measurable)
      (measurable_id.prodMap hsplit)] at hmap
  rw [hmap]
  congr 1
  funext z
  exact Prod.ext (hl z).symm rfl

def replayLaw (q : ℕ → Measure Y) (π : Measure X)
    (T : ℕ → H×(X×Y) → X) (h : H) (n : ℕ) : Measure X :=
  (π.prod (Measure.infinitePi q)).map (fun z => replay T n (h,z))

omit [MeasurableSpace H] in
theorem replayLaw_zero (q : ℕ → Measure Y) [∀ i, IsProbabilityMeasure (q i)]
    (π : Measure X) (T : ℕ → H×(X×Y) → X) (h : H) :
    replayLaw q π T h 0 = π := by
  change (π.prod (Measure.infinitePi q)).map Prod.fst = π
  rw [Measure.map_fst_prod,measure_univ,one_smul]

theorem replayLaw_succ (q : ℕ → Measure Y) [∀ i, IsProbabilityMeasure (q i)]
    (π : Measure X) [IsProbabilityMeasure π] (T : ℕ → H×(X×Y) → X)
    (hT : ∀ n, Measurable (T n)) (h : H) (n : ℕ) (y₀ : Y) :
    replayLaw q π T h (n+1) =
      ((replayLaw q π T h n).prod (q n)).map (fun z => T n (h,z)) := by
  unfold replayLaw
  have hA : Measurable (fun z : X×Y => T n (h,z)) :=
    (hT n).comp (measurable_const.prodMk measurable_id)
  have hB : Measurable (fun z : X×(ℕ→Y) => (replay T n (h,z),z.2 n)) :=
    ((replay_measurable T hT n).comp (measurable_const.prodMk measurable_id)).prodMk
      ((measurable_pi_apply n).comp measurable_snd)
  rw [← replay_next_law q π T hT h n y₀,Measure.map_map hA hB]
  rfl

end
end ColdStartV13.InfiniteTapeReplay
