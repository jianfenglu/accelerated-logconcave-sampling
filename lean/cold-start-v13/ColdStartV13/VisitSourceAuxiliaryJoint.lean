import ColdStartV13.VisitAddressedAdaptive
import ColdStartV13.VisitRawReplay

/-! The addressed conditional law specialized to recursive auxiliary
comparison on the actual production addresses. -/
namespace ColdStartV13.VisitSourceAuxiliaryJoint

open ColdStartV13.VisitAddressedAdaptive ColdStartV13.VisitConditionalReplay
open ColdStartV13.VisitReplaySupport ColdStartV13.VisitComparisonReplay
open ColdStartV13.VisitRecursiveGaussian ColdStartV13.VisitProductionComparison
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitController
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitStorageBridge ColdStartV13.VisitSubtreeTape
open MeasureTheory ProbabilityTheory

noncomputable section

variable {A K s d : ℕ}

theorem source_raw_read_eq (M : ComparisonModel A K s d) (hA : 90≤A) (hK : 16≤K)
    (hdy : K=2^s) (hcut : A^2≤K) (k n : ℕ) {cfg : Config (s*A) d}
    (live : Live A K s d n cfg) (hDepth : n+(k+1)+1=K/2) (ht : cfg.task=.auxiliary)
    (tag : Request (s*A) → VectorTag (s*A)) (h : History (s*A) d) (ω : Realization d) :
    rawReplay M hA hK hdy hcut k n live hDepth h
        (fun i => ω (rawAddress (auxiliaryTape A K s k cfg) tag i)) =
      replayNormalized M hA hK hdy hcut (k+1) n cfg live hDepth h (productionRead tag ω) := by
  let L := auxiliaryTape A K s k cfg
  let read : Raw L d := fun i => ω (rawAddress L tag i)
  change replayNormalized M hA hK hdy hcut (k+1) n cfg live hDepth h (padded L read) = _
  exact replay_only_subtree M hA hK hdy hcut k n cfg live hDepth ht h
    (padded L read) (productionRead tag ω) (fun t hj => padded_agrees L tag ω hj)

attribute [local irreducible] rawReplay replayNormalized productionRead

theorem source_auxiliary_array_joint (M : ComparisonModel A K s d) (hA : 90≤A) (hK : 16≤K)
    (hdy : K=2^s) (hcut : A^2≤K) (k n : ℕ) {I J H : Type} [Fintype I] [Fintype J] [MeasurableSpace H]
    (cfg : J → Config (s*A) d) (live : ∀ j, Live A K s d n (cfg j))
    (hDepth : n+(k+1)+1=K/2) (ht : ∀ j, (cfg j).task=.auxiliary)
    (past : I → Address d) (state : (I → ℝ) → H) (hstate : Measurable state)
    (entry : J → H → History (s*A) d) (hentry : ∀ j, Measurable (entry j))
    (tag : Request (s*A) → VectorTag (s*A)) (htag : Function.Injective tag)
    (hAddr : Function.Injective (Sigma.uncurry (fun j =>
      rawAddress (d:=d) (auxiliaryTape A K s k (cfg j)) tag)))
    (hFresh : ∀ i j v, past i ≠ rawAddress (auxiliaryTape A K s k (cfg j)) tag v) :
    let enter := fun ω : Realization d => state (fun i => ω (past i))
    (baseMeasure d).map (fun ω => (enter ω, fun j =>
      replayNormalized M hA hK hdy hcut (k+1) n (cfg j) (live j) hDepth (entry j (enter ω))
        (productionRead tag ω))) =
      ((baseMeasure d).map enter).prod (Measure.pi (fun _ : J => stdGaussian (Space d))) := by
  intro enter
  let L : J → List (Request (s*A)) := fun j => auxiliaryTape A K s k (cfg j)
  let a := fun j => rawAddress (d:=d) (L j) tag
  let F (j : J) (h : H) (u : Raw (L j) d) : Space d :=
    rawReplay M hA hK hdy hcut k n (live j) hDepth (entry j h) u
  have hF (j : J) : Measurable (Function.uncurry (F j)) := by
    let Φ : History (s*A) d × Raw (L j) d → Space d :=
      Function.uncurry (rawReplay M hA hK hdy hcut k n (live j) hDepth)
    let changeState : H×Raw (L j) d → History (s*A) d × Raw (L j) d :=
      fun x => (entry j x.1,x.2)
    have hm : Measurable Φ := rawReplay_measurable M hA hK hdy hcut k n (live j) hDepth
    have hc : Measurable changeState := ((hentry j).comp measurable_fst).prodMk measurable_snd
    change Measurable (Φ ∘ changeState)
    exact hm.comp hc
  have hF_eq (j : J) (h : H) (ω : Realization d) :
      F j h (fun v => ω (a j v)) =
        replayNormalized M hA hK hdy hcut (k+1) n (cfg j) (live j) hDepth
          (entry j h) (productionRead tag ω) :=
    source_raw_read_eq M hA hK hdy hcut k n (live j) hDepth (ht j) tag (entry j h) ω
  have hFull (j : J) (h : H) :
      HasLaw (fun ω : Realization d => F j h (fun v => ω (a j v)))
        (stdGaussian (Space d)) (baseMeasure d) := by
    have hProd := production_replay_standard M hA hK hdy hcut k n (cfg j)
      (live j) hDepth (entry j h) htag
    exact (funext (hF_eq j h)).symm ▸ hProd
  have hJ := scalar_address_array_joint past a hAddr (fun i j => hFresh i j.1 j.2)
    state hstate (fun _ => stdGaussian (Space d)) F hF hFull
  have hEq :
      (fun ω : Realization d => (enter ω, fun j =>
        replayNormalized M hA hK hdy hcut (k+1) n (cfg j) (live j) hDepth
          (entry j (enter ω)) (productionRead tag ω))) =
      (fun ω : Realization d => (enter ω, fun j => F j (enter ω) (fun v => ω (a j v)))) := by
    funext ω
    exact Prod.ext rfl (funext (fun j => (hF_eq j (enter ω) ω).symm))
  exact (congrArg (Measure.map · (baseMeasure d)) hEq).trans hJ

end
end ColdStartV13.VisitSourceAuxiliaryJoint
