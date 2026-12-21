import ColdStartV13.VisitReplaySupport

/-! Restrict the recursive comparison replay to its exact finite source
cylinder, with a Borel state-dependent replay map. -/
namespace ColdStartV13.VisitConditionalReplay

open ColdStartV13.VisitAddressedComparison ColdStartV13.VisitReplaySupport
open ColdStartV13.VisitComparisonReplay ColdStartV13.VisitRecursiveGaussian
open ColdStartV13.VisitNormalizedProgram ColdStartV13.VisitDistinctReferences
open ColdStartV13.VisitProductionComparison ColdStartV13.VisitAdaptiveIndependence
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitController
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitStorageBridge
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitSubtreeTape ColdStartV13.VisitGaussianFreshness
open MeasureTheory ProbabilityTheory

noncomputable section

abbrev Raw {p : ℕ} (req : List (Request p)) (d : ℕ) := (Fin req.length × Fin d) → ℝ

def requestSlot {p : ℕ} (req : List (Request p)) {key : Request p} (hk : key ∈ req) :
    Fin req.length := Classical.choose (List.mem_iff_get.mp hk)

theorem requestSlot_get {p : ℕ} (req : List (Request p)) {key : Request p} (hk : key ∈ req) :
    req.get (requestSlot req hk) = key := Classical.choose_spec (List.mem_iff_get.mp hk)

def padded {p d : ℕ} (req : List (Request p)) (u : Raw req d) : ReplayTape p d := by
  classical
  exact fun
    | .inl key => if hk : key ∈ req then WithLp.toLp 2 (fun i => u (requestSlot req hk,i)) else 0
    | .inr _ => 0

theorem padded_measurable {p d : ℕ} (req : List (Request p)) :
    Measurable (padded (d:=d) req) := by
  classical
  apply Measurable.of_eval
  rintro (key|key)
  · by_cases hk : key ∈ req
    · have hm : Measurable (WithLp.toLp 2 : Vec d → Space d) := by fun_prop
      simp only [padded,dite_eq_left hk]
      exact hm.comp (Measurable.of_eval (fun i => measurable_pi_apply (requestSlot req hk,i)))
    · simpa only [padded,dite_eq_right hk] using
        (measurable_const : Measurable (fun _ : Raw req d => (0 : Space d)))
  · exact measurable_const

def rawAddress {p d : ℕ} (req : List (Request p)) (tag : Request p → VectorTag p)
    (i : Fin req.length × Fin d) : Address d :=
  .inr (⟨p,tag (req.get i.1)⟩,i.2)

theorem rawAddress_injective {p d : ℕ} {req : List (Request p)} (hh : req.Nodup)
    {tag : Request p → VectorTag p} (ht : Function.Injective tag) :
    Function.Injective (rawAddress (d:=d) req tag) := by
  intro i j he
  have h := Sum.inr.inj he
  have hj := eq_of_heq ((Sigma.mk.inj_iff (β:=fun u => VectorTag u)).mp (congrArg Prod.fst h)).2
  exact Prod.ext (hh.injective_get (ht hj)) (congrArg (fun a : VectorAddress × Fin d => a.2) h)

theorem padded_agrees {p d : ℕ} (req : List (Request p)) (tag : Request p → VectorTag p)
    (ω : Realization d) {t : Request p} (ht : t ∈ req) :
    padded req (fun i => ω (rawAddress req tag i)) (.inl t) =
      productionRead tag ω (.inl t) := by
  classical
  simp only [padded,dite_eq_left ht,rawAddress,requestSlot_get,productionRead]
  rfl

variable {A K s d : ℕ}

abbrev auxiliaryTape (A K s : ℕ) (k : ℕ) (cfg : Config (s*A) d) :=
  subtreeTape (Precision.q A K) (Precision.bits A K s) (k+1) cfg

theorem auxTape_nodup (k : ℕ) {n : ℕ} {cfg : Config (s*A) d}
    (live : Live A K s d n cfg) : (auxiliaryTape A K s k cfg).Nodup := by
  rw [auxiliaryTape,← partition_flatten]
  exact partition_nodup _ _ _ _ (liveDistinct live).1 (liveDistinct live).2

def rawReplay (M : ComparisonModel A K s d) (hA : 90≤A) (hK : 16≤K)
    (hdy : K=2^s) (hcut : A^2≤K) (k n : ℕ) {cfg : Config (s*A) d}
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2)
    (h : History (s*A) d) (u : Raw (auxiliaryTape A K s k cfg) d) : Space d :=
  replayNormalized M hA hK hdy hcut (k+1) n cfg live hDepth h (padded _ u)

theorem rawReplay_measurable (M : ComparisonModel A K s d) (hA : 90≤A) (hK : 16≤K)
    (hdy : K=2^s) (hcut : A^2≤K) (k n : ℕ) {cfg : Config (s*A) d}
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2) :
    Measurable (Function.uncurry (rawReplay M hA hK hdy hcut k n live hDepth)) := by
  have hc := addressed_tape_law M hA hK hdy hcut (k+1) n cfg live hDepth
  exact (compile M hA hK hdy hcut (k+1) n cfg live hDepth).runMeasurable.comp
    (measurable_fst.prodMk (hc.measurable.comp ((padded_measurable _).comp measurable_snd)))

end
end ColdStartV13.VisitConditionalReplay
