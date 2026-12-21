import ColdStartV13.V0808MixedT4NativeLowerSections
import ColdStartV13.V0808MixedT4PhysicalLower

/-! Original unaveraged lower blocks on the literal retained-by-precision
tape. The event is transferred using the verified physical section;
no Borel hypothesis for a parameter-indexed derivative is needed. -/
namespace ColdStartV13.V0808MixedT4NativeQ
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitPositionClockMarker (momentumBlock)
open ColdStartV13.VisitMatrixCoordinates (toOperator)
open ColdStartV13.VisitMomentumForm (qCoordinates)
open ColdStartV13.VisitMomentumRegression (physicalMomentumPotential)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced_mass)
open ColdStartV13.VisitReducedInitialRow (paddedCoeff_mass)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideHaar (restore)
open ColdStartV13.V0808InitialCanonicalUpperContinuous (row)
open ColdStartV13.V0808MixedT4PhysicalLower (loLog K retained spareDensity point_block)
open ColdStartV13.V0808MixedT4NativeLowerSections (lower physical pinned_factor lower_read on_original_sections)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X

def w (D : Inputs d) (E : D.Ambient≃D.Ambient) (t : ℝ) (r : D.Erased) (p : ℝ) : S→X :=
  momScore (loLog D t (f D E p) r)

theorem retained_mass_bounds (D : Inputs d) :
    0≤D.retainedMass ∧ D.retainedMass≤1/128 := by
  refine ⟨Finset.sum_nonneg (fun _ _=>sq_nonneg _),?_⟩
  exact (reduced_mass _ D.reduction (fun j=>(D.reduction_bounds j).1)
      (fun j=>(D.reduction_bounds j).2)).trans
      (paddedCoeff_mass D.C.p D.H D.nw D.C.p1 D.g₁ D.g₂)

theorem raw_block_tape (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (ha : 10≤a)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (rv : D.Factor E v) :
    ∀ᵐ r ∂retained D E,∀ᵐ p ∂(volume : Measure ℝ).restrict (Icc a (a+1)),∀ o,
      momentumBlock (w D E t r.2 p) (r.1,o) =
        toOperator (qCoordinates (physicalMomentumPotential ((K D rv) r) D.retainedMass p) o) := by
  let ρ := (volume : Measure ℝ).restrict (Icc a (a+1))
  obtain ⟨hc,hc'⟩ := retained_mass_bounds D
  obtain ⟨_,_,_,_,_,_,_,_,_,hE,hEi⟩ := V0808InitialPositionSelectedChart.actual D.C ht D.root E he
  have hSections := on_original_sections D hξ hpaths ht ha E he hE hEi rv hc hc'
  filter_upwards [hSections] with r hR
  have hIn : ∀ᵐ p ∂ρ,p∈Icc a (a+1) := ae_restrict_mem measurableSet_Icc
  filter_upwards [hR,hIn] with p hP hp
  have hp0 := ha.trans hp.1
  obtain ⟨rp,hf⟩ := pinned_factor D hξ hpaths ht hp0 E he hE hEi
  have hExact (o : X) : rp.fullDensity (restore D.spare (r.2,(r.1,o))) /
        row D.spare r.2 rp.fullDensity r.1=spareDensity D (K D rv) p r o :=
    (lower_read D rp hf r o).symm.trans (hP o)
  intro o
  unfold w
  rw [←hf]
  exact point_block D rp rv hp0 hc hc' ht r hExact o

end
end ColdStartV13.V0808MixedT4NativeQ
#assert_standard_axioms ColdStartV13.V0808MixedT4NativeQ.retained_mass_bounds
#assert_standard_axioms ColdStartV13.V0808MixedT4NativeQ.raw_block_tape
