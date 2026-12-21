import ColdStartV13.VisitGaussianV0704Step64StoreEnvelope
import ColdStartV13.VisitGaussianNativeComparisonStep

namespace ColdStartV13.VisitGaussianV0704Step65ReadCreatorForces
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeSolve
open ColdStartV13.VisitGaussianOffTreeCompareRoot ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeHistoryState (Family)
open ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.ComparisonTableTree (rootRadius)
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step20WeightedIndex
open ColdStartV13.VisitGaussianV0704Step62ActualSavedForce (used using_real_row)
open ColdStartV13.VisitGaussianV0704Step64StoreEnvelope (cmp Qmax finite_and_max)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitRMS (rms)
open MeasureTheory WithLp
open scoped NNReal
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "μ" => baseMeasure d

/-- Every force in the literal initial numerical table is accounted
for in the finite store at any of its actual physical root visits. -/
theorem root (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B)
    (g : Vec d→Vec d) {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    (hmode₀ : ∀ y,C.U 0≤C.U y) (X P : E) (t : ℕ) (g₁ g₂ : ℝ)
    (j : I C B) (i : Clock C.p)
    (h : ∀w,cmp C B g X P t g₁ g₂ j w=initial C .physical X (CRoot C P t g₁ g₂ w) i) :
    ∀ l,let Q := fun w=>C.frame.force (rootRadius C.p l) (C.frame.rootSolve X (CRoot C P t g₁ g₂ w) l)
      MemLp Q 2 μ ∧ rms μ Q≤Qmax C B g X P t g₁ g₂ := by
  intro l Q
  let ad : Addr C.p := (0,.inl l)
  have e : Q=fun w=>used (cmp C B g X P t g₁ g₂ j w) ad := by
    funext w
    let Z:=CRoot C P t g₁ g₂ w
    have hAd : (initial C .physical X Z i).cfg.scope.getRow ad=some (initialStored (ofLp X) (ofLp Z) l) := rfl
    exact ((congrArg (fun s=>used s ad) (h w)).trans (using_real_row hAd)).symm
  rw [e]
  exact finite_and_max C B bank g hg hmode₀ X P t g₁ g₂ j ad

/-- All grid forces, not only the single chosen output coordinate,
are literal new saved entries in the native output state. The scope
length is fixed by the original current layout, independently of W/G. -/
theorem output (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B)
    (g : Vec d→Vec d) {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    (hmode₀ : ∀ y,C.U 0≤C.U y) (X P : E) (t : ℕ) (g₁ g₂ : ℝ)
    (j : I C B) (i : Clock C.p) {b k : ℕ} {cfg : Config C.p d}
    {s : Realization d→State C.p d} (F : Family C b (k+1) cfg s) (V : Realization d→Step d)
    (hV : ∀w,(V w).W=normalizedW C (s w) (V w).S)
    (h : ∀w,cmp C B g X P t g₁ g₂ j w=advance C (s w) (valid C (F.live w)) (V w) i) :
    ∀ l,let Q := fun w=>forceFit C (valid C (F.live w)) (center (s w)) ((V w).W,(V w).G) l
      MemLp Q 2 μ ∧ rms μ Q≤Qmax C B g X P t g₁ g₂ := by
  intro l Q
  let ad : Addr C.p := (cfg.scope.length,.inr l)
  have e : Q=fun w=>used (cmp C B g X P t g₁ g₂ j w) ad := by
    funext w
    have hLen : (s w).cfg.scope.length=cfg.scope.length := by
      simpa only [Function.comp_apply,layout,scopeLabels,List.length_map] using
        congrArg (List.length ∘ Layout.scope) (F.layout w)
    rw [h w]
    let q := fun l=>forceFit C (valid C (F.live w)) (center (s w))
      (normalizedW C (s w) (V w).S,(V w).G) l
    let T := gridRows C.q C.L (s w).cfg (ofLp (V w).S) (ofLp (V w).G)
    let st := VisitGaussianOffTreeCompareVisit.output (s w) T q i
    change Q w=used st ad
    have ha : st.cfg.scope.getRow ad=some (T l) := by
      change ((s w).cfg.scope++[Sum.elim (fun _=>none) (fun x=>some (T x))] : Scope C.p d).getRow
        (cfg.scope.length,Sum.inr l)=_
      rw [←hLen,Scope.getRow_append_index]
      rfl
    rw [using_real_row ha]
    change Q w=appendForces (s w) q (cfg.scope.length,Sum.inr l)
    simp only [Q,q,hV w,appendForces,hLen,ite_true,Sum.elim_inr]
  rw [e]
  exact finite_and_max C B bank g hg hmode₀ X P t g₁ g₂ j ad

end
end ColdStartV13.VisitGaussianV0704Step65ReadCreatorForces
#print axioms ColdStartV13.VisitGaussianV0704Step65ReadCreatorForces.root
#print axioms ColdStartV13.VisitGaussianV0704Step65ReadCreatorForces.output
