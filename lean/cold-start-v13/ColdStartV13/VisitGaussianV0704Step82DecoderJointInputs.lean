import ColdStartV13.VisitGaussianV0704Step76DecoderUnmix
import ColdStartV13.VisitGaussianV0704Step31HistoryProduct
import ColdStartV13.VisitGaussianV0704Step26PhysicalInputMoments

namespace ColdStartV13.VisitGaussianV0704Step82DecoderJointInputs
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitGaussianSupply
open ColdStartV13.ComparisonPhysicalDraws (readBlock rootSlot)
open ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitGaussianV0704Step09Chronology (A rootDraw)
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step26PhysicalInputMoments
open ColdStartV13.VisitGaussianV0704Step29AncestorRequests (Slot)
open ColdStartV13.VisitGaussianV0704Step31HistoryProduct (entry)
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "γ" => stdGaussian E
local notation "Ω" => E×Realization d
local notation "μ" => Measure.prod γ (baseMeasure d)

theorem indexed_measurable (p t m : ℕ) :
    Measurable (indexedArray (d:=d) p t m) := by
  have hR : Measurable (fun (w : Realization d) (a : Fin m×Fin d)=>
      ((VisitGaussianSupply.source w).step p t).base a.1.val a.2) :=
    measurable_pi_iff.mpr (fun _=>measurable_pi_apply _)
  have hA : Measurable (toLp 2 : (Fin m×Fin d→ℝ)→ArraySpace m d) := by fun_prop
  exact hA.comp hR

theorem joint_cache_measurable (C : Data d) (t : ℕ) (g₁ g₂ : ℝ) :
    Measurable (fun w : Ω=>CArray C w.1 t g₁ g₂ w.2) := by
  let J := lift (d:=d) (actualDirection C.p (C.k/2) g₁ g₂)
  let F := fun w : Ω=>(w.1,indexedArray C.p t (actualCount C.p (C.k/2)) w.2)
  let G := fun q : E×A C=>replaceProjection J q.1 q.2
  have hF : Measurable F :=
    measurable_fst.prodMk ((indexed_measurable C.p t _).comp measurable_snd)
  have hG : Measurable G := by unfold G replaceProjection;fun_prop
  change Measurable (G ∘ F)
  exact hG.comp hF

/-- Joint Borel in both the projected momentum and the original
realization. No family of conditional a.e. versions is selected. -/
theorem history_joint (C : Data d) (t : ℕ) (g₁ g₂ : ℝ) (past : List (Slot C.p)) :
    Measurable (fun w : Ω=>entry C w.1 t g₁ g₂ past w.2) := by
  have ha := joint_cache_measurable C t g₁ g₂
  have hPast : Measurable (fun (w : Realization d) (i : Fin past.length)=>
      (toLp 2 (((VisitGaussianSupply.source w).step C.p t).fresh
        (past.get i).1 (past.get i).2) : E)) := by
    apply measurable_pi_iff.mpr
    intro i
    have hF : Measurable (fun (w : Realization d) (c : Fin d)=>
        ((VisitGaussianSupply.source w).step C.p t).fresh (past.get i).1 (past.get i).2 c) :=
      measurable_pi_iff.mpr (fun _=>measurable_pi_apply _)
    have hL : Measurable (toLp 2 : (Fin d→ℝ)→E) := by fun_prop
    exact hL.comp hF
  exact ha.prodMk (hPast.comp measurable_snd)

/-- Unmixing gives the genuine standard raw cache before any of its
entries are exposed to the decoder. Its labelled root has the
exact original standard law on the same product realization. -/
theorem joint_cache (C : Data d) (t : ℕ) (g₁ g₂ : ℝ) :
    HasLaw (fun w : Ω=>CArray C w.1 t g₁ g₂ w.2) (stdGaussian (A C)) μ := by
  have h := indexedArray_standard (d:=d) C.p t (actualCount C.p (C.k/2))
  have p : MeasurePreserving (indexedArray (d:=d) C.p t (actualCount C.p (C.k/2)))
      (baseMeasure d) (stdGaussian (A C)) := ⟨indexed_measurable C.p t _,h.map_eq⟩
  exact ((VisitGaussianV0704Step76DecoderUnmix.actual_array C t g₁ g₂).comp
    ((MeasurePreserving.id γ).prod p)).hasLaw

theorem root_standard (C : Data d) (t : ℕ) (g₁ g₂ : ℝ) :
    HasLaw (fun w : Ω=>CRoot C w.1 t g₁ g₂ w.2) γ μ := by
  let p : MeasurePreserving (readBlock (rootSlot C.p (C.k/2)) : A C→E)
      (stdGaussian (A C)) γ :=
    ⟨(readBlock _).continuous.measurable,
     VisitGaussianV0704Step25PhysicalRowEnergy.raw_law _⟩
  exact p.hasLaw.comp (joint_cache C t g₁ g₂)

end
end ColdStartV13.VisitGaussianV0704Step82DecoderJointInputs
#print axioms ColdStartV13.VisitGaussianV0704Step82DecoderJointInputs.history_joint
#print axioms ColdStartV13.VisitGaussianV0704Step82DecoderJointInputs.root_standard
