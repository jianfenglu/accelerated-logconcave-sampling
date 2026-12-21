import ColdStartV13.VisitGaussianV0704Step29AncestorRequests
import ColdStartV13.VisitGaussianV0704ConditionedTape
import ColdStartV13.VisitGaussianV0704Step31RawHistory
import ColdStartV13.VisitGaussianOffTreeTapePull

open private ColdStartV13.VisitGaussianOffTreeTapePull.noncached
  from ColdStartV13.VisitGaussianOffTreeTapePull

namespace ColdStartV13.VisitGaussianV0704Step31HistoryProduct
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeCompareSupport
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step29AncestorRequests
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitGaussianV0704Step09Chronology (A)
open ColdStartV13.VisitCacheController
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "γ" => stdGaussian E
local notation "FSlot" => ColdStartV13.VisitGaussianOffTreeFiniteReplay.Slot

def historyLaw (C : Data d) (P : E) (g₁ g₂ : ℝ) (past : List (Slot C.p)) :
    Measure (A C×(Fin past.length→E)) :=
  (((stdGaussian (A C)).map (replaceProjection (lift (actualDirection C.p (C.k/2) g₁ g₂)) P)).prod
    (Measure.pi fun _ : Fin past.length=>γ))

def entry (C : Data d) (P : E) (t : ℕ) (g₁ g₂ : ℝ) (past : List (Slot C.p))
    (w : Realization d) : A C×(Fin past.length→E) :=
  (CArray C P t g₁ g₂ w,
    fun j=>toLp 2 (((VisitGaussianSupply.source w).step C.p t).fresh
      (past.get j).1 (past.get j).2))


theorem entry_measurable (C : Data d) (P : E) (t : ℕ) (g₁ g₂ : ℝ)
    (past : List (Slot C.p)) : Measurable (entry C P t g₁ g₂ past) := by
  have hCache := array_measurable C P t g₁ g₂
  have hPast : Measurable (fun (w : Realization d) (i : Fin past.length)=>
      (toLp 2 (((VisitGaussianSupply.source w).step C.p t).fresh
        (past.get i).1 (past.get i).2) : E)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (by fun_prop : Measurable (toLp 2 : Vec d→E)).comp
      (measurable_pi_iff.mpr (fun _=>measurable_pi_apply _))
  exact hCache.prodMk hPast

private theorem each_project (C : Data d) (P : E) (t : ℕ) (g₁ g₂ : ℝ)
    (k : ℕ) (cfg : Config C.p d) (w : Realization d) (i : FSlot C k cfg) :
    ColdStartV13.VisitGaussianOffTreeFiniteReplay.project C k cfg (CNoise C P t g₁ g₂ w) i =
      toLp 2 (((VisitGaussianSupply.source w).step C.p t).fresh
        ((nativeSupport C k cfg).get i).1 ((nativeSupport C k cfg).get i).2) := by
  let a := (nativeSupport C k cfg).get i
  have ha : a∈nativeSupport C k cfg := List.get_mem _ _
  unfold nativeSupport at ha
  have h := ColdStartV13.VisitGaussianOffTreeTapePull.noncached _ a ha
  change toLp 2 (CNoise C P t g₁ g₂ w a.1 a.2)=_
  exact congrArg (toLp 2 : Vec d→E) (private_coordinates C P t g₁ g₂ w a.1 a.2 h)

set_option maxHeartbeats 350000 in
/-- The *one* original physical realization supplies the unchanged
conditioned cache, all actual ancestor coordinates, and this exact
current private subtree. Ownership is proved inductively from the native
labels; no mathematical independence of stored tables is postulated. -/
theorem actual (C : Data d) (P : E) (t : ℕ) (g₁ g₂ : ℝ)
    {b k : ℕ} {cfg : Config C.p d} (R : Ready C b k cfg)
    (past : List (Slot C.p)) (H : Ownership C k cfg past) :
    HasLaw (fun w=>(entry C P t g₁ g₂ past w,
      ColdStartV13.VisitGaussianOffTreeFiniteReplay.project C k cfg (CNoise C P t g₁ g₂ w)))
      ((historyLaw C P g₁ g₂ past).prod (Measure.pi fun _ : FSlot C k cfg=>γ))
      (baseMeasure d) := by
  have h := VisitGaussianV0704Step31RawHistory.actual C P t g₁ g₂ R past H
  have hEntry : entry C P t g₁ g₂ past = VisitGaussianV0704Step31RawHistory.entry C P t g₁ g₂ past := rfl
  have he (w : Realization d) :
      (entry C P t g₁ g₂ past w,
        ColdStartV13.VisitGaussianOffTreeFiniteReplay.project C k cfg (CNoise C P t g₁ g₂ w)) =
      (VisitGaussianV0704Step31RawHistory.entry C P t g₁ g₂ past w,
        VisitGaussianV0704Step31RawHistory.current C k t cfg w) :=
    Prod.ext (congrFun hEntry w) (funext (each_project C P t g₁ g₂ k cfg w))
  rw [funext he]
  exact h
end
end ColdStartV13.VisitGaussianV0704Step31HistoryProduct
#print axioms ColdStartV13.VisitGaussianV0704Step31HistoryProduct.entry_measurable
#print axioms ColdStartV13.VisitGaussianV0704Step31HistoryProduct.actual
