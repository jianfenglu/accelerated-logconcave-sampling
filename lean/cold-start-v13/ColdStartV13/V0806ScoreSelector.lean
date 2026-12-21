import ColdStartV13.V0806BookScore
import ColdStartV13.V0806SignedPathOmega
import ColdStartV13.V0806SignedLocalField
import ColdStartV13.VisitFreshInitialLogPrices

namespace ColdStartV13.V0806ScoreSelector
open Set MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitController
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots rows_nodup atNode)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitStackScaleConjugacy (Radii scaled)
open ColdStartV13.VisitFreshLiteralPair (correction)
open ColdStartV13.V0806BookSchedule (tags clock)
open ColdStartV13.V0806BookOutputRows (rows)
open ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GaussianConvolution (smoothedPotential)
open ColdStartV13.VisitStackFullSourceLaw (fitted)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open ColdStartV13.VisitStackAuxiliaryBPActualRootView (rootView)
open ColdStartV13.VisitTerminalActualUpperLaw (pack)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.GaussianObservationTwo (noiseScale)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitCoefficientLocalPiolaChart (times)
open ColdStartV13.VisitShift (endpoint)
open ColdStartV13.V0806BookScore (factor observedScore)
open scoped BigOperators ENNReal ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "Sₐ" C:max => State d (M (Data.p C) h)

/-- The program and scale used for the score are not existential
surrogates: its preceding radii are the physical chronology, its final
row has the two prescribed signed gains, and its chart is the named map. -/
def Pinned (C : Data d) (depth : ℕ) (i : Clock C.p) (l : List (Clock C.p)) (u : UBox)
    (R : Radii (l.length+1)) (P : Program X (l.length+1))
    (e : Tape X (l.length+1)≃Tape X (l.length+1)) : Prop :=
  let r := radius C.q i l
  let g := time C.p (C.q^2) u.2.1
  let s := tilt (C.q^2) C.L u.2.2
  let μ := gibbs (scaledPotential C.U C.a)
  (∀x,e x=chart P x) ∧
  (∃(R₀ : Radii l.length) (P₀ : Program X l.length) (f : X×B→B) (hr : 0<r),
    VisitActualStackFullWitness.LiteralChronology (depth:=depth) C.frame i l R₀ P₀ ∧
    R=R₀.append r hr ∧ P=Program.block P₀ (r*g) (r*s) f) ∧
  ∃j,VisitStackActualReferenceProduct.Book μ R P (r*noiseScale g s) e j

/-- Predetermined charts for every true output ancestor, and the prescribed
signed final row. The only objects chosen after observing the source are
functions of the input, not a fresh selector for each precision/length. -/
theorem actual (C : Data d) (height : C.H=h+1) (i j : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : l.length+1≤h) (u : UBox) :
    let w := atNode i hi l (by omega)
    let r := radius C.q i l
    let S := fullSlots i hi (j::l) hl
    let hs := rows_nodup i hi (j::l) hl
    let g := time C.p (C.q^2) u.2.1
    let s := tilt (C.q^2) C.L u.2.2
    let ρ := r*noiseScale g s
    let μ := gibbs (scaledPotential C.U C.a)
    let t := (clock i).val/2
    ∃(R : Radii (l.length+1)) (P : Program X (l.length+1)) (e : Tape X (l.length+1)≃Tape X (l.length+1))
      (cl : C.ClockChoice) (θ₀ : X→X≃ᵐX) (θ : N C.p h→X→B≃ᵐB) (θ₁ : X→B≃ᵐB),
      let E := fitted S hs e
      (∀a b (z : Input C.p (h+1) d),e (rawTrace a b i z l,actualW w.val z,actualG a b w.val z)=
        (obsTrace C.frame C.p1 a b i z l (Nat.le_of_succ_le hl),actualLocalReadout C.frame a b w.val u z)) ∧
      Pinned C h i l u R P e ∧ V0806SignedPathOmega.PathBounds C height E ∧
      V0806SignedChronologicalStack.Geometry C height i j hi l hl R E ∧ ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧ VisitCoefficientInitialNativeLag.Matches C t θ₀ ∧
      (∀ v : N C.p h,let hv := radius_bounds C.frame.q_pos C.frame.q_ceil v.val.2.1 (rayPath v.val)
        VisitCoefficientLocalNativeLag.Matches C hv.1 hv.2 true (cl (root C v) (branch C height v)) (θ v)) ∧
      (let hr := radius_bounds C.frame.q_pos C.frame.q_ceil w.val.2.1 (rayPath w.val)
        ∀x z,θ₁ x z=z+correction C.frame hr.1 hr.2 u x z) ∧
      ∀(a b : ℝ) (k : Joint X→ℝ) (c : Fin (M C.p h)→ℝ), ContDiff ℝ 2 k → (∀x,0<k x) →
      ∀Γ : Measure (State d (M C.p h)),let f := rel (smoothedPotential μ 1) k c
      observedScore μ R P ρ S hs e k c (Γ.map E)≤factor (l.length+1)*
        (∫⁻z,(ENNReal.ofReal (‖rootView C t E θ₀ f (pack z)‖^2)+
          ∑v∈rows i hi l (Nat.le_of_succ_le hl),V0806SignedLocalObserved.cost C v a b (endpoint (C.q^2)) 0 E (θ v) f z)+
          V0806SignedLocalObserved.cost C w a b g s E θ₁ f z ∂Γ.map E) := by
  classical
  intro w r S hs g s ρ μ t
  have hA : 90≤C.A := by have := C.hA; omega
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode))
  obtain ⟨R₀,P₀,e,hTag,hFib,hWeight,heD,heI,hE,hRead,_,hFirst,hPrice⟩ :=
    V0806SignedChronologicalStack.actual C height i j hi l hl u
  obtain ⟨R,P,F,hr,hRad,hf,hLit,hPar,he,hw,hB⟩ :=
    V0806BookThermal.book C.p1 i l u μ R₀ P₀ hTag hFib hWeight e hE
  obtain ⟨e',hr',hBounds'⟩ := V0806SignedPathOmega.actual C height i j hi l hl u
  have hChart : e'=e := V0806BookPhysicalRead.unique_chart i j hi l hl 0 0 _ e' e (hr' 0 0) (hRead 0 0)
  have hBounds : V0806SignedPathOmega.PathBounds C height (fitted S hs e) := hChart ▸ hBounds'
  have hGeometry : V0806SignedChronologicalStack.Geometry C height i j hi l hl (R.append r hr) (fitted S hs e) := by
    rw [←hRad]
    exact ⟨hFirst,hPrice⟩
  obtain ⟨cl,hcl⟩ := V0806BookSchedule.schedule C height i hi l (Nat.le_of_succ_le hl)
  have ht : t∈Icc (0:ℝ) (1/2) := ⟨by dsimp [t]; linarith [(clock i).2.1],
    by dsimp [t]; linarith [(clock i).2.2]⟩
  have htime : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  obtain ⟨θ₀,h₀,_,_,_,_⟩ := VisitFreshInitialLogPrices.actual_initial_prices hA C.k16 rfl C.cut C.hk
    C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) htime
  have choose (v : N C.p h) (u : UBox) :
      let hv := radius_bounds C.frame.q_pos C.frame.q_ceil v.val.2.1 (rayPath v.val)
      ∃θ : X→B≃ᵐB,∀x z,θ x z=z+correction C.frame hv.1 hv.2 u x z := by
    intro hv
    obtain ⟨θ,hθ,_,_⟩ := VisitFreshActualPairChart.actual_pair_chart hA C.k16 rfl C.cut
      C.hk hv.1 hv.2 C.hU C.hsc C.hlip C.x₀ C.hmode u
    exact ⟨θ,hθ⟩
  let θ := fun v : N C.p h=>(choose v (times true (cl (root C v) (branch C height v)))).choose
  have hh (v : N C.p h) := (choose v (times true (cl (root C v) (branch C height v)))).choose_spec
  obtain ⟨θ₁,h₁⟩ := choose w u
  obtain ⟨hCD,hCI⟩ := VisitTraceExtension.parallelChart_jets S.pack S.fill
    (VisitNativeTraceRead.pack_fill S hs) e heD heI
  refine ⟨R.append r hr,Program.block P (r*g) (r*s) F,e,cl,θ₀,θ,θ₁,hRead,⟨he,⟨R,P,F,hr,hLit,rfl,rfl⟩,hB⟩,hBounds,hGeometry,hCD,hCI,h₀,hh,h₁,?_⟩
  intro a b k c hD hpos Γ f
  apply V0806BookScore.at_source C i j hi l hl a b u θ₀ h₀ θ θ₁ R P F hf hLit e k c hD hpos Γ h₁
  · intro k hk v hv x z
    calc
      θ v x z=z+correction C.frame hv.1 hv.2 (times true (cl (root C v) (branch C height v))) x z := hh v x z
      _ = _ := by rw [show cl (root C v) (branch C height v)=clock k.2 from hcl k hk,
        V0806BookSchedule.clock_eq C.p1 k.2]
  · exact hPar a b
  · exact hRead a b
  · exact he
  · exact hw
  · exact hB

#print axioms actual
end
end ColdStartV13.V0806ScoreSelector
