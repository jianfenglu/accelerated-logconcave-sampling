import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainNativeTangents
import ColdStartV13.VisitAmbientGainPDE
import ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw

/-! The auxiliary leg uses the same kept raw input and the same chart at every
parameter. In particular, restricting to the physical row embedding preserves
the dot product with the tangent exactly, not merely a bound on its norm. -/
namespace ColdStartV13.V0808AuxUniformNativeGeometry
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitCoefficientPhysicalPath (retained tangent mass dot)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select coeff_support)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed take)
open ColdStartV13.V0808UniformGainColumn (scaledReduction uniformRetained uniformDirection)
open ColdStartV13.V0808GainNativeTangents (compactPath db)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitChartDivergence (push div)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open scoped ContDiff BigOperators ENNReal
noncomputable section
variable {grid h d : ℕ}
local notation "X" => Space d
local notation "S" => State d (M grid h)
local notation "I" => select (p:=grid) (h:=h)

private theorem gain_sq {p : ℝ} (hp : 10≤p) : (1:ℝ)/2≤(precisionGain p)^2 := by
  unfold precisionGain
  rw [Real.sq_sqrt (by positivity)]
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

theorem perpendicular (hg : 1≤grid) (ζ : Reduction grid (h+1)) {s p : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (u : Icc (0:ℝ) 1) :
    let β := precisionGain p
    let a := uniformRetained ζ s
    let v := tangent β (a u) (uniformDirection ζ s)
    ∑ i, compactPath p a u i * db p v i=0 := by
  intro β a v
  let m := VisitCoefficientPhysicalPath.full β (a u)
  obtain ⟨hLit,_,_,hperp,_⟩ := V0808UniformGainColumn.actual hg ζ hs (gain_sq hp) u
  have hz (i) (hi : i∉Finset.univ.map I) : m i=0 := by
    change VisitCoefficientPhysicalPath.full β (uniformRetained ζ s u) i=0
    rw [hLit]
    exact coeff_support (scaledReduction ζ u) s β i hi
  have hsum : (∑ i,m (I i)*v (I i))=dot m v := by
    calc
      _=∑ j ∈ Finset.univ.map I,m j*v j := (Finset.sum_map _ _ _).symm
      _=dot m v := Finset.sum_subset (Finset.subset_univ _) (fun i _ hi=>by rw [hz i hi,zero_mul])
  have hperp' : dot m v=0 := hperp
  change (∑ i, (m (I i)/β)*(v (I i)/β))=0
  simp only [div_mul_div_comm,←Finset.sum_div,hsum,hperp',zero_div]

/-- On a fixed original raw realization the observed logarithmic density
has the actual pushed transport derivative. The chart is unchanged in u;
its logarithmic Jacobian is not dropped. The same chart and column describe
the literal retained raw marginal, not just a copy at the same dimension. -/
theorem actual (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hg : 1≤grid)
    (ζ : Reduction grid (h+1)) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (hp : 10≤p) (u : Icc (0:ℝ) 1)
    (E : S≃S) (hE : ContDiff ℝ 2 E) (hI : ContDiff ℝ 2 E.symm)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ z,0<k z) :
    let β := precisionGain p
    let a := uniformRetained ζ s
    let v := tangent β (a u) (uniformDirection ζ s)
    let c := compactPath p a
    let dc := db p v
    let b := push E (VisitAmbientGainPDE.full k (c u) dc)
    let f := fun r=>obs E (raw k (c r))
    c u=column (scaledReduction ζ u) s p ∧
    (∀ x : X,∀ z : ArraySpace (Total grid (h+1)+1) d,
      let y := E (take (grid:=grid) (h:=h) rfl (x,z))
      HasDerivAt (fun r=>Real.log (f r y))
        (-div b y-fderiv ℝ (Real.log ∘ f u) y (b y)) (u:ℝ)) ∧
    ∀ (G : S→ℝ≥0∞), Measurable G →
      (∫⁻ y,G y ∂observed Λ (scaledReduction ζ u) s p rfl E)=
        ∫⁻ x,∫⁻ y,G (E (x,y)) ∂(sourceRetainedJoint (Λ.condKernel x) (lift (c u)) β).fst ∂Λ.fst := by
  intro β a v c dc b f
  obtain ⟨_,hcol,hder⟩ := V0808GainNativeTangents.auxiliary hg ζ hs hp u
  refine ⟨hcol,?_,?_⟩
  · intro x z y
    exact VisitAmbientGainPDE.observed_gain_strong k hk hkP c dc u hder
      (perpendicular hg ζ hs hp u) E hE hI y
  · intro G hG
    have hc : c u=column (scaledReduction ζ u) s p := hcol
    rw [hc]
    exact VisitStackAuxiliaryFixedLengthObservedLaw.compact_integral Λ hg
      (scaledReduction ζ u) hs hp rfl E hE.continuous.measurable G hG

#print axioms perpendicular
#assert_standard_axioms ColdStartV13.V0808AuxUniformNativeGeometry.perpendicular
#print axioms actual
#assert_standard_axioms ColdStartV13.V0808AuxUniformNativeGeometry.actual
end
end ColdStartV13.V0808AuxUniformNativeGeometry
