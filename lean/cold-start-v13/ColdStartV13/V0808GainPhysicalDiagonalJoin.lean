import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitNativeChronologicalBridge
import ColdStartV13.VisitNativeRetainedAffine

/-! The Book radius and the full physical-table radius coincide where
the chosen fitted chart writes. Its actual lag and W correction both
vanish on every other output row; hence both original diagonal uses
agree without asking the unused physical radii to equal one. -/
namespace ColdStartV13.V0808GainPhysicalDiagonalJoin
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitNativeTraceRead (Slots atom pack_atom_zero)
open ColdStartV13.VisitNativeTraceReinsertion (chart chart_off)
open ColdStartV13.VisitSpareTranslation (chart_atom)
open ColdStartV13.VisitNativeChronologicalBridge
  (label rows_label relativeRadius assignedRadius assignedRadius_pos assignedRadius_at)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitPhysicalDiagonalMark (scale scale_coord undo_coord)
open ColdStartV13.VisitStackScaledPath (center Program)
open ColdStartV13.VisitAngularZeroSpare (score_spare correction_spare)
open ColdStartV13.VisitActualAngularMixed (Z correction)
open ColdStartV13.VisitNativeArrayBilinear (G)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open scoped ContDiff
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m
local notation "T" => ColdStartV13.VisitTriangularTrace.Tape X n

theorem killed (s : Slots m n) (P : Program X n) (D : A→L[ℝ]X)
    (hD : ∀y : S,center P (s.pack y)=y.1+D y.2)
    (i : Fin m) (hi : i∉s.rows) (v : X) : D (atom i v).2=0 := by
  have hn := hD ((atom i v) : S)
  have h0 := hD (0:S)
  rw [pack_atom_zero s i hi] at hn
  simp only [map_zero, Prod.fst_zero, Prod.snd_zero, zero_add] at h0
  change center P 0=0+D (atom i v).2 at hn
  rw [zero_add] at hn
  exact hn.symm.trans h0

private theorem coordinate (a : A) {i : Fin m} (hi : readBlock i a=0) (d₀ : Fin d) :
    a (i,d₀)=0 :=
  congrArg (fun v : X=>v d₀) hi

/-- Exact two directions of the physical scale. The W forward factor
and the h inverse factor use the same choice of actual E. -/
theorem actual (π : Measure X) [IsProbabilityMeasure π] {ρ : ℝ} (hρ : 0<ρ)
    (s : Slots m n) (hs : s.rows.Nodup) (R : Radii n) (P : Program X n) (e : T≃T)
    (D : A→L[ℝ]X) (hD : ∀y : S,center P (s.pack y)=y.1+D y.2)
    (pr : Fin m→ℝ) (hPr : ∀i,pr i≠0) (hRadius : ∀i,pr (label s i)=relativeRadius R i)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z)
    (b v : Fin m→ℝ) (y : S) :
    let E := chart s hs e
    ContDiff ℝ 3 E → ContDiff ℝ 3 E.symm →
    let h := G (fun x=>Real.log (obs E (raw k b) x/ref π ρ D x)) y-lift b (Z k b E y)
    let w := correction k b v E y
    let L := scale (d:=d) (assignedRadius s R) (fun i=>(assignedRadius_pos s R i).ne')
    let Φ := scale (d:=d) pr hPr
    Φ.symm h=L.symm h ∧ Φ w=L w := by
  intro E hE hI h w L Φ
  have hEd := hE.differentiable (by norm_num)
  have hOffH (i : Fin m) (hi : i∉s.rows) : readBlock i h=0 :=
    score_spare π hρ D k hk hkP b E hE hI i (killed s P D hD i hi)
      (fun z=>(chart_off s hs e i hi z).1) (chart_atom s hs e i hi) y
  have hOffW (i : Fin m) (hi : i∉s.rows) : readBlock i w=0 :=
    correction_spare E hEd i (fun z=>(chart_off s hs e i hi z).1) k b v y
  have hOn (i : Fin m) (hi : i∈s.rows) : pr i=assignedRadius s R i := by
    obtain ⟨j,hj⟩ := rows_label s i hi
    rw [←hj,hRadius,assignedRadius_at s hs R]
  constructor
  · ext ij
    obtain ⟨i,l⟩ := ij
    change (pr i)⁻¹*h (i,l)=(assignedRadius s R i)⁻¹*h (i,l)
    by_cases hi : i∈s.rows
    · rw [hOn i hi]
    · rw [coordinate h (hOffH i hi) l,mul_zero,mul_zero]
  · ext ij
    obtain ⟨i,l⟩ := ij
    change pr i*w (i,l)=assignedRadius s R i*w (i,l)
    by_cases hi : i∈s.rows
    · rw [hOn i hi]
    · rw [coordinate w (hOffW i hi) l,mul_zero,mul_zero]

end
end ColdStartV13.V0808GainPhysicalDiagonalJoin

#assert_standard_axioms ColdStartV13.V0808GainPhysicalDiagonalJoin.killed
#assert_standard_axioms ColdStartV13.V0808GainPhysicalDiagonalJoin.actual
#print axioms ColdStartV13.V0808GainPhysicalDiagonalJoin.killed
#print axioms ColdStartV13.V0808GainPhysicalDiagonalJoin.actual
