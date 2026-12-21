import ColdStartV13.V0806ObservedPhysicalScores
import ColdStartV13.V0806BookOutputRows
import ColdStartV13.VisitStackAuxiliaryBPZeroPairRatio
import ColdStartV13.V0806BookThermal
import ColdStartV13.V0806ObservedMarkIntegral
import ColdStartV13.VisitStackAuxiliaryBPActualLocalContinuityBundle

namespace ColdStartV13.V0806BookScore
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitController
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots rows_nodup atNode)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitActualStackFullWitness (LiteralChronology)
open ColdStartV13.VisitShift (endpoint)
open ColdStartV13.VisitStackScaleConjugacy (Radii scaled)
open ColdStartV13.VisitFreshLiteralPair (correction)
open ColdStartV13.VisitCoefficientInitialNativeLag (Matches)
open ColdStartV13.V0806BookSchedule (tags clock)
open ColdStartV13.V0806BookOutputRows (rows)
open ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitStackActualReferenceProduct (Book)
open ColdStartV13.VisitStackFullSourceLaw (rawLog fitted scaledScore)
open ColdStartV13.VisitStackFullLagPrice (undo)
open ColdStartV13.VisitNativeTraceRead (Slots pack_fill)
open ColdStartV13.VisitTraceExtension (read_replace)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos)
open ColdStartV13.VisitStackConditionalReference (heat)
open ColdStartV13.GaussianConvolution (smoothedPotential smoothedPotential_contDiff)
open ColdStartV13.VisitStackAuxiliaryBPActualRootView (rootView)
open ColdStartV13.VisitTerminalActualUpperLaw (pack)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.GaussianObservationTwo (noiseScale)
open ColdStartV13.VisitMeanForceLeafDirection (leafCenter)
open ColdStartV13.VisitStackProgramRoutes (unpack)
open scoped ENNReal BigOperators ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "Sₐ" C:max => State d (M (Data.p C) h)

theorem source_log {n : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (k : Joint X→ℝ) (c : Fin n→ℝ) :
    rawLog μ (raw k c)=rel (smoothedPotential μ 1) k c := by
  funext x
  have hν : heat μ 1 x.1=Real.exp (-smoothedPotential μ 1 x.1) :=
    VisitStackAuxiliaryBPZeroPairRatio.heat_reference μ zero_lt_one x.1
  change Real.log (raw k c x)-Real.log (heat μ 1 x.1*stdDensity x.2)=_
  rw [hν,Real.log_mul (Real.exp_pos _).ne' (stdDensity_pos x.2).ne',Real.log_exp]
  unfold rel
  ring

def factor (n : ℕ) := ENNReal.ofReal ((3*(n:ℝ)+2)*(2*(2+2*(n:ℝ)))^2)

def observedScore {n m : ℕ} (μ : Measure X) (R : Radii n) (P : Program X n) (ρ : ℝ)
    (r : Slots m n) (hr : r.rows.Nodup) (e : Tape X n≃Tape X n)
    (k : Joint X→ℝ) (b : Fin m→ℝ) (ν : Measure (State d m)) :=
  ∫⁻w,ENNReal.ofReal (‖scaledScore μ R P ρ r hr e (raw k b) w‖^2) ∂ν.map (undo r R).symm

/-- The terminal scalar bound is exactly the original pair of physical squared scores, under the original observed law. -/
theorem physical {n m : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (R : Radii n) (P : Program X n) (ρ : ℝ)
    (r : Slots m n) (hr : r.rows.Nodup) (e : Tape X n≃Tape X n)
    (hBook : ∃j,Book μ R P ρ e j) (hρ : 0<ρ) (hI : Measurable (fitted r hr e).symm)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hpos : ∀y,0<k y) (b : Fin m→ℝ) (Γ : Measure (State d m)) :
    observedScore μ R P ρ r hr e k b Γ=
      ∫⁻y,V0806ObservedPhysicalScores.cost μ R P ρ r hr e (raw k b) y ∂Γ := by
  obtain ⟨j,hj⟩ := hBook
  have hC : ContDiff ℝ 2 (rawLog μ (raw k b)) := by
    rw [source_log μ k b]
    exact VisitStackAuxiliaryBPActualLocalContinuous.raw (smoothedPotential μ 1)
      (smoothedPotential_contDiff μ zero_lt_one) k hk hpos b
  exact V0806ObservedPhysicalScores.actual μ R P ρ r hr e j hj hρ hI (raw k b) (raw_jets k hk hpos b).2 hC Γ

/-- The entire fixed-precision position/weighted-array log-score of
the original signed observation is paid by its true physical rows on
that very probability distribution. Γ need not be a product law. -/
theorem at_source (C : Data d) (i j : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : l.length+1≤h) (a b : ℝ) (u : UBox)
    (θ₀ : X→X≃ᵐX) (h₀ : Matches C ((clock i).val/2) θ₀)
    (θ : N C.p h→X→B≃ᵐB) (θ₁ : X→B≃ᵐB)
    (R : Radii l.length) (P : Program X l.length) (F : X×B→B)
    (hP : KnownFibres P) (hTag : LiteralChronology (depth:=h) C.frame i l R P)
    (e : Tape X (l.length+1)≃Tape X (l.length+1)) (k : Joint X→ℝ) (c : Fin (M C.p h)→ℝ)
    (hk : ContDiff ℝ 2 k) (hpos : ∀x,0<k x) (Γ : Measure (Sₐ C)) :
    let w := atNode i hi l (by omega)
    let r := radius C.q i l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i l
    let S := fullSlots i hi (j::l) hl
    let hs := rows_nodup i hi (j::l) hl
    let E := fitted S hs e
    let g := time C.p (C.q^2) u.2.1
    let s := tilt (C.q^2) C.L u.2.2
    let ρ := r*noiseScale g s
    let P₁ := Program.block P (r*g) (r*s) F
    let R₁ := R.append r hr.1
    let μ := gibbs (scaledPotential C.U C.a)
    let f := rel (smoothedPotential μ 1) k c
    (∀x z,θ₁ x z=z+correction C.frame (radius_bounds C.frame.q_pos C.frame.q_ceil
      w.val.2.1 (rayPath w.val)).1 (radius_bounds C.frame.q_pos C.frame.q_ceil w.val.2.1 (rayPath w.val)).2 u x z) →
    (∀k∈tags i hi l (Nat.le_of_succ_le hl),let v := k.1
      let hv := radius_bounds C.frame.q_pos C.frame.q_ceil v.val.2.1 (rayPath v.val)
      ∀x z,θ v x z=z+correction C.frame hv.1 hv.2 (boxNode (outIndex k.2)) x z) →
    (∀z : Input C.p (h+1) d,leafCenter P z.1.1 (unpack (rawTrace a b i z l))=rawCenter C.frame a b i l z) →
    (∀z : Input C.p (h+1) d,e (rawTrace a b i z l,actualW w.val z,actualG a b w.val z)=
      (obsTrace C.frame C.p1 a b i z l (Nat.le_of_succ_le hl),actualLocalReadout C.frame a b w.val u z)) →
    (∀v,e v=chart P₁ v) → weightsOk (scaled R₁ P₁) → (∃j,Book μ R₁ P₁ ρ e j) →
    observedScore μ R₁ P₁ ρ S hs e k c (Γ.map E)≤factor (l.length+1)*
      (∫⁻z,(ENNReal.ofReal (‖rootView C ((clock i).val/2) E θ₀ f (pack z)‖^2)+
      ∑v∈rows i hi l (Nat.le_of_succ_le hl),V0806SignedLocalObserved.cost C v a b (endpoint (C.q^2)) 0 E (θ v) f z)+
        V0806SignedLocalObserved.cost C w a b g s E θ₁ f z ∂Γ.map E) := by
  intro w r hr S hs E g s ρ P₁ R₁ μ f h₁ hθ hPar hRead he hW hB
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode))
  obtain ⟨j₀,hJ⟩ := hB
  have hraw : rawLog μ (raw k c)=f := source_log μ k c
  have hρ : 0<ρ := (V0806PhysicalHeatSplit.signed C.frame.q_pos C.frame.q_ceil C.frame.L_floor C.p1 i l u.2.1 u.2.2).2.1
  have hC : ContDiff ℝ 2 (rawLog μ (raw k c)) := by
    rw [hraw]
    exact VisitStackAuxiliaryBPActualLocalContinuous.raw (smoothedPotential μ 1)
      (smoothedPotential_contDiff μ zero_lt_one) k hk hpos c
  obtain ⟨m,hm,hM,hInt⟩ := VisitStackFullSourceLaw.actual hJ hρ hW S hs Γ (raw k c) (raw_jets k hk hpos c).2 hC
  refine hInt.trans (le_of_eq (congrArg (factor (l.length+1)*·) ?_))
  apply V0806ObservedMarkIntegral.actual (Γ.map E) E (undo S R₁).toEquiv (undo S R₁).symm.continuous.measurable
    m (fun j=>((continuous_apply j).comp hm).measurable)
  intro y
  have hD := V0806NativeMarkedTape.direct (hM y) he
  have hpt : S.pack (E y)=e (S.pack y) := read_replace _ _ (pack_fill S hs) e y
  rw [hpt,e.symm_apply_apply,hraw] at hD
  exact V0806BookOutputRows.terminal C i j hi l hl a b u E f θ₀ h₀ θ θ₁ R P F hP hTag h₁ hθ hPar
    (fun z=>(he _).symm.trans (hRead z)) y _ hD

#print axioms source_log
#print axioms at_source
end
end ColdStartV13.V0806BookScore

#assert_standard_axioms ColdStartV13.V0806BookScore.physical
