import ColdStartV13.ScheduledComparisonLaw

/-! Joint continuity of the actual comparison impulse in the retained
scalar length and the Gaussian coordinates. The length, not the two
Gaussian scalars used to draw it, is the only retained datum. -/
namespace ColdStartV13.ComparisonLengthContinuous
open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableRead
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonMomentStep
open ColdStartV13.ComparisonImpulseGrowth ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitRankOneGaussian
open scoped BigOperators

noncomputable section

def lengthWeights (p H : ℕ) (s : ℝ) : List ℝ :=
  projectionDirection s ((physicalWeights p H).map Prod.snd)

theorem lengthWeights_count (p H : ℕ) (s : ℝ) :
    (lengthWeights p H s).length = actualCount p H := by
  simp [lengthWeights,projectionDirection,actualCount]

def directionAtLength (p H : ℕ) (s : ℝ) (j : Fin (actualCount p H)) : ℝ :=
  (lengthWeights p H s).get (j.cast (lengthWeights_count p H s).symm)

theorem directionAtLength_actual (p H : ℕ) (g₁ g₂ : ℝ) :
    directionAtLength p H (sampleLength (1/16) g₁ g₂) = actualDirection p H g₁ g₂ := rfl

theorem projectionDirection_continuous (ws : List ℝ) (i : ℕ) :
    Continuous (fun s : ℝ => ((projectionDirection s ws)[i]?).getD 0) := by
  cases i with
  | zero => simpa only [projectionDirection,List.cons_append,List.getElem?_cons_zero,Option.getD_some] using
      (continuous_id' (X:=ℝ))
  | succ i =>
    simp only [projectionDirection,List.cons_append,List.getElem?_cons_succ,List.getElem?_append,List.length_map]
    by_cases hi : i<ws.length
    · simp only [ite_eq_left hi,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]
      exact continuous_id.mul continuous_const
    · simp only [ite_eq_right hi]
      cases h : i-ws.length with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.getD_some]
        fun_prop
      | succ j =>
        simp only [List.getElem?_cons_succ,List.getElem?_nil,Option.getD_none]
        exact continuous_const

theorem directionAtLength_continuous (p H : ℕ) (j : Fin (actualCount p H)) :
    Continuous (fun s => directionAtLength p H s j) := by
  convert projectionDirection_continuous ((physicalWeights p H).map Prod.snd) j.val using 1
  funext s
  have h : j.val < (lengthWeights p H s).length := by rw [lengthWeights_count]; exact j.isLt
  change (lengthWeights p H s).get _ = ((lengthWeights p H s)[j.val]?).getD 0
  rw [List.getElem?_eq_getElem h]
  rfl

variable {p H d : ℕ}

def projectedAt (s : ℝ) (z : Input p H d) : Input p H d :=
  (z.1,(replaceProjection (lift (directionAtLength p H s)) z.1.2 z.2.1,z.2.2))

private theorem changing_projection_continuous :
    Continuous (fun z : ℝ×Input p H d =>
      replaceProjection (lift (directionAtLength p H z.1)) z.2.1.2 z.2.2.1) := by
  let e := fun z : ℝ×Input p H d => directionAtLength p H z.1
  let p0 := fun z : ℝ×Input p H d => z.2.1.2
  let y := fun z : ℝ×Input p H d => z.2.2.1
  have h_e (i : Fin (actualCount p H)) : Continuous (fun z => e z i) :=
    (directionAtLength_continuous p H i).comp continuous_fst
  have h_p0 (i : Fin d) : Continuous (fun z => p0 z i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp
      (continuous_snd.comp (continuous_fst.comp continuous_snd))
  have h_y (i : Fin (actualCount p H)×Fin d) : Continuous (fun z => y z i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (actualCount p H)×Fin d => ℝ) i).comp
      (continuous_fst.comp (continuous_snd.comp continuous_snd))
  let U := fun (z : ℝ×Input p H d) (i : Fin (actualCount p H)×Fin d) =>
    y z i + e z i.1 * (p0 z i.2 - ∑ j, e z j * y z (j,i.2))
  have he : (fun z : ℝ×Input p H d => replaceProjection (lift (e z)) (p0 z) (y z)) =
      (fun z => toLp 2 (U z)) := by
    funext z
    ext i
    change (replaceProjection (lift (e z)) (p0 z) (y z)) i = U z i
    rw [replaceProjection]
    change y z i + (lift (e z) (p0 z-(lift (e z)).adjoint (y z))) i = U z i
    rw [lift_apply]
    change y z i + e z i.1 * (p0 z i.2 - (lift (e z)).adjoint (y z) i.2) = U z i
    rw [adjoint_apply_coord]
  change Continuous (fun z : ℝ×Input p H d => replaceProjection (lift (e z)) (p0 z) (y z))
  rw [he]
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (actualCount p H)×Fin d => ℝ)).comp
  apply continuous_pi
  intro i
  exact (h_y i).add ((h_e i.1).mul ((h_p0 i.2).sub
    (continuous_finsetSum _ (fun j _ => (h_e j).mul (h_y (j,i.2))))))

theorem projectedAt_continuous :
    Continuous (fun z : ℝ×Input p H d => projectedAt z.1 z.2) :=
  (continuous_fst.comp continuous_snd).prodMk
    (changing_projection_continuous.prodMk (continuous_snd.comp (continuous_snd.comp continuous_snd)))

variable {q L : ℝ}

def rawRead (F : Frame p q L (Space d)) (n : ℕ) (z : Input p (n+1) d) : Space d :=
  readForce F n z.1.1 (readBlock (rootSlot p (n+1)) z.2.1)
    (fun j => comparisonW j z) (fun j => readBlock (pickSlot (n+1) j) z.2.1)

theorem rawRead_lipschitz (F : Frame p q L (Space d)) (n : ℕ) :
    ∃ C : NNReal, LipschitzWith C (rawRead F n) := by
  let A := ArraySpace (actualCount p (n+1)) d
  let E := Space d
  have hl := (projection_lipschitz (E:=E×E) (A×A)).1
  have hr := (projection_lipschitz (E:=E×E) (A×A)).2
  have hx := (projection_lipschitz (E:=E) E).1.comp hl
  have harray := (projection_lipschitz (E:=A) A).1.comp hr
  have hz := (readBlock (rootSlot p (n+1))).lipschitzWith.comp harray
  have hg (j : List (ColdStartV13.VisitController.Edge p)) :=
    (readBlock (pickSlot (n+1) j)).lipschitzWith.comp harray
  obtain ⟨C,h⟩ := impulse_lipschitz F n (-1) hx
    (LipschitzWith.const (0:E)) hz (fun j => comparisonW_lipschitz j) (fun j => ⟨_,hg j⟩)
  refine ⟨C,?_⟩
  have hh : LipschitzWith C (fun d' : Input p (n+1) d =>
      impulse F n (-1) d'.1.1 0 (readBlock (rootSlot p (n+1)) d'.2.1)
        (fun j => comparisonW j d') (fun j => readBlock (pickSlot (n+1) j) d'.2.1)) := h
  have he : (fun d' : Input p (n+1) d => impulse F n (-1) d'.1.1 0
    (readBlock (rootSlot p (n+1)) d'.2.1) (fun j => comparisonW j d')
      (fun j => readBlock (pickSlot (n+1) j) d'.2.1)) = rawRead F n := by
    funext z
    simp [impulse,rawRead]
  rwa [← he]

def impulseAtLength (F : Frame p q L (Space d)) (n : ℕ) (s : ℝ) (z : Input p (n+1) d) : Space d :=
  z.1.2 - (s/2) • rawRead F n (projectedAt s z)

theorem impulseAtLength_actual (F : Frame p q L (Space d)) (n : ℕ)
    (g₁ g₂ : ℝ) (z : Input p (n+1) d) :
    impulseAtLength F n (sampleLength (1/16) g₁ g₂) z = frozenImpulse F n g₁ g₂ z := by
  unfold impulseAtLength frozenImpulse rawRead projectedAt impulse comparisonZ comparisonG comparisonW
  rw [directionAtLength_actual,show sampleLength (1/16) g₁ g₂ / 2 =
    (1/2)*sampleLength (1/16) g₁ g₂ by ring]

theorem impulseAtLength_continuous (F : Frame p q L (Space d)) (n : ℕ) :
    Continuous (fun z : ℝ×Input p (n+1) d => impulseAtLength F n z.1 z.2) := by
  obtain ⟨_,h⟩ := rawRead_lipschitz F n
  exact (continuous_snd.comp (continuous_fst.comp continuous_snd)).sub
    ((continuous_fst.div_const 2).smul (h.continuous.comp projectedAt_continuous))

end
end ColdStartV13.ComparisonLengthContinuous
