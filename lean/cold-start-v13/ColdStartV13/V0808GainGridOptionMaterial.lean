import ColdStartV13.V0808GainGridBareOption
import ColdStartV13.VisitStackAuxiliaryMaterialBill

/-! The original Option coefficient phase uses only the
same cube bill once. The none column of the checked source material sum
is exactly the native relative rank-one z, not an independently drawn noise. -/
namespace ColdStartV13.V0808GainGridOptionMaterial
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientScheduledMaterial
open ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientJointFramePrice (column)
open ColdStartV13.VisitCoefficientQuietDirections (chart)
open ColdStartV13.VisitCoefficientConcreteMatrices (cube cube_nonneg)
open ColdStartV13.VisitCoefficientBlockExtraction (localP)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.VisitCoefficientFinitePricing (Priced)
open ColdStartV13.VisitTerminalSourceTable (rowCost)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.V0808GainGridWideMark (pairTimes pairG₁ pairG₂ pair_disk)
open ColdStartV13.VisitCoefficientSourceAddresses (grid)
open ColdStartV13.V0808GainGridBsrcAlign (Bsrc)
open ColdStartV13.V0808GainGridBareMotion (bareP)
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshLocalRows
open ColdStartV13.VisitScheduledPhysicalScore (physicalN)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.VisitStackAuxiliaryWeightedN (fittedRows)
open ColdStartV13.ComparisonTableTree
open scoped ENNReal BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "N" => Fin (Module.finrank ℝ X)

def phaseC (C : Data d) (s p : ℝ) : ℝ≥0∞ :=
  3*(ENNReal.ofReal (bareP C*C.a*(2*s)^2)+
    ENNReal.ofReal (VisitCoefficientScaledPricing.scale (12*priceC C.q) C.a p (2*s)))

/-- Same original genuine none/signed-grid material bound, on the exact attenuated
conditional array, with only the true scheduled cube charged. -/
theorem phase_price (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (x : X) (i : Root C.p) (a : Prefix C.p C.H)
    (ζ : Reduction C.p C.H) (τ : Icc (0:ℝ) 1) (μ : Measure X) [IsProbabilityMeasure μ]
    {s p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16)) (hp : 10≤p) (node : Option (Cube C.p)) (v₀ : Times) :
    let j := nodeSlot C i a
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let β := gain p
    let e := full β (localRetained ζ j s τ)
    let h := tangent β (localRetained ζ j s τ) (localDirection ζ j s)
    let T := chart C.frame r x i.val l j
    let P := localP (d:=d) j
    let F := physicalN none r (fittedRows C.frame hr.1 hr.2 0 (pairWeights C.p r C.q C.L (pairTimes v₀ node)))
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    ∀ (θ : X→B≃ᵐB) (_ : ∀ x b,θ x b=b+correction C.frame hr.1 hr.2 (pairTimes v₀ node) x b),
    let B₀ := Bsrc C x r (V0808GainGridWideMark.pairG₁ C.q node)
      (V0808GainGridWideMark.pairG₂ C.q C.L node) i.val l j θ
    Priced law (fun y=>∑ k,(material μ β e h B₀ T P F k y)^2)
      (phaseC C s p*∑ k,rowCost C t u μ x (atReduction ζ j τ) s p (grid C i a k)) := by
  intro j l r hr β e h T P F law θ hθ B₀
  let c := bareP C*C.a*(2*s)^2
  let rows := ∑ k,rowCost C t u μ x (atReduction ζ j τ) s p (grid C i a k)
  let H := fun y=>∑ k : Option N,cube C hr.1 hr.2 (T y) (column μ β (normalizedRead β e y) k)
  have hc : 0≤c := mul_nonneg (mul_nonneg (sq_nonneg _) C.pars.1.le) (sq_nonneg _)
  have hi : (∫⁻ y,ENNReal.ofReal (H y) ∂law)=rows :=
    (VisitCoefficientActiveBudget.local_step C ht u μ x i a ζ τ ⟨hs.1.le,hs.2⟩ hp).2.2.2.2.1
  have hpnt := V0808GainGridBareOption.actual C x i a ζ τ μ hs hp node v₀ θ hθ
  have bare : (∫⁻ y,ENNReal.ofReal (∑ k,(motion μ β e h B₀ k y)^2) ∂law)≤ENNReal.ofReal c*rows := calc
    _ ≤ ∫⁻ y,ENNReal.ofReal (c*H y) ∂law := by
      apply lintegral_mono
      intro y
      apply ENNReal.ofReal_le_ofReal
      have hZ : cube C hr.1 hr.2 (T y) (z μ β (normalizedRead β e y))≤H y := by
        change cube C hr.1 hr.2 (T y) (column μ β (normalizedRead β e y) none) ≤
          ∑ k : Option N,cube C hr.1 hr.2 (T y) (column μ β (normalizedRead β e y) k)
        exact Finset.single_le_sum (fun k _=>cube_nonneg C hr.1 hr.2 (T y)
          (column μ β (normalizedRead β e y) k)) (Finset.mem_univ (none : Option N))
      exact (hpnt y).trans (mul_le_mul_of_nonneg_left hZ hc)
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul hc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hi]
  have hg := V0808GainGridWideMark.pair_disk C node
  have hB : ∀ k,ContDiff ℝ 1 (B₀ k) :=
    V0808GainGridBareMotion.source C x hr.1 hr.2 hg i.val l j (pairTimes v₀ node) θ hθ
  have Hmat := VisitStackAuxiliaryMaterialBill.score C ht u μ x i a ζ τ hs hp (pairTimes v₀ node) B₀ hB
  apply Hmat.mono
  change 3*((∫⁻ y,ENNReal.ofReal (∑ k,(motion μ β e h B₀ k y)^2) ∂law)+_ *rows) ≤ phaseC C s p*rows
  exact (mul_le_mul_right (add_le_add bare le_rfl) _).trans_eq (by dsimp only [phaseC,c]; ring)

end
end ColdStartV13.V0808GainGridOptionMaterial
