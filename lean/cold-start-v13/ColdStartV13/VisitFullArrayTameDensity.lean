import ColdStartV13.VisitActualRawGaussianBounds
import ColdStartV13.VisitTameChartDensity
import ColdStartV13.VisitStackActualNativePrice
namespace ColdStartV13.VisitFullArrayTameDensity
open Set MeasureTheory ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTraceExtension
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitArrayConditioning ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.VisitStackPriceCalculus ColdStartV13.VisitTameChartDensity
open ColdStartV13.VisitFiniteGaussianProjection ColdStartV13.VisitActualRawGaussianBounds
open scoped NNReal BigOperators
noncomputable section
set_option maxHeartbeats 1000000

open ColdStartV13.VisitActualNativeAncestralChart ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitActualMixedGainTape ColdStartV13.RelativeDeBruijn

private theorem observed_priced_density {d n m : ℕ} (h : n=m) (μ : Measure (State d n))
    (hμ : ∃ f, μ = densityLaw (vol d n) f ∧ ContDiff ℝ 2 f ∧ TameRatio f 1)
    (C : State d m ≃ State d m) (hC : ContDiff ℝ 3 C) (hI : ContDiff ℝ 3 C.symm)
    (hP : Priced C) (hPI : Priced C.symm) :
    ∃ f : State d m → ℝ, reindex h μ = densityLaw (vol d m) f ∧ TameRatio f 1 ∧
      let g := fun y => |(fderiv ℝ C.symm y).det| * f (C.symm y)
      (reindex h μ).map C = densityLaw (vol d m) g ∧ ContDiff ℝ 2 g ∧ TameRatio g 1 := by
  subst m
  obtain ⟨f,hf,hCf,hTf⟩ := hμ
  let : (vol d n).IsAddHaarMeasure := by unfold vol; infer_instance
  refine ⟨f,hf,hTf,?_⟩
  rw [show reindex rfl μ = densityLaw (vol d n) f from hf]
  exact tame_density_after_priced_chart (vol d n) C hC hI hP hPI f hCf hTf

/-- The literal continuous endpoint A' chart, including the earlier
actual path observations and unchanged original spare, gives the true
transported law. Its global Gaussian density bounds and derivative ratio
are derived from the real refreshed array and the same chart. -/
theorem actual_full_endpoint_tame_density {d A K s : ℕ} {κ : ℝ}
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s) (hCut : A^2 ≤ K)
    {U : Space d → ℝ} (hk : 1 ≤ κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀ ≤ U x) (depth nw : ℕ)
    (i : Clock (s*A)) (hi : i ∈ rootIndices (s*A)) (j : Clock (s*A)) (l : List (Clock (s*A)))
    (hn : l.length+1 ≤ nw) (hd : l.length+1 ≤ depth) (u : UBox) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    let w := rayAt i l (Nat.le_of_succ_le hd)
    let r := slots depth nw i (j::l) hn
    let M := dim (s*A) depth nw
    ∃ C : (Space d × ArraySpace M d) ≃ (Space d × ArraySpace M d),
      ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧
      (Priced C ∧ Priced C.symm) ∧
      (∀ k, k ∉ r.rows → ∀ y, peek k (C y) = peek k y ∧ peek k (C.symm y) = peek k y) ∧
      (∀ y, peek (Fin.last (physicalCount (s*A) depth+nw)) (C y) =
        peek (Fin.last (physicalCount (s*A) depth+nw)) y) ∧
      (∀ g₁ g₂ (z : Input (s*A) (depth+1) d) y,
        C (write r y (rawTrace g₁ g₂ i z l,actualW w z,actualG g₁ g₂ w z)) =
          write r y (obsTrace F hp g₁ g₂ i z l (Nat.le_of_succ_le hd),actualLocalReadout F g₁ g₂ w u z)) ∧
      ∀ {ξ : ℝ} (_ : 0 < ξ) (history : ℕ → ℝ×ℝ) (jstep time : ℕ) (g₁ g₂ : ℝ)
        (paths : Fin nw → List (Edge (s*A))) (_ : Function.Injective paths)
        (ζ : Fin (paddedRows (s*A) (depth+1) nw g₁ g₂).length → ℝ)
        (_ : ∀ k, 0 ≤ ζ k) (_ : ∀ k, ζ k ≤ 1) {p : ℝ} (_ : 10 ≤ p),
        let hN := congrArg (· + 1) (paddedRows_length (s*A) (depth+1) nw g₁ g₂)
        let μ := reindex hN (rawLaw F depth ξ history jstep (depth+1) nw time g₁ g₂ paths ζ p)
        ∃ f : State d M → ℝ, μ = densityLaw (vol d M) f ∧ TameRatio f 1 ∧
          let g := fun y => |(fderiv ℝ C.symm y).det| * f (C.symm y)
          μ.map C = densityLaw (vol d M) g ∧ ContDiff ℝ 2 g ∧ TameRatio g 1 := by
  intro F hp w r M
  obtain ⟨C,hC,hI,hLipC,ho,hsp,hr⟩ := actual_native_endpoint_chart_price hA hK hdy hCut hk hSC hU hLip x₀ hmode depth nw i hi j l hn hd u
  refine ⟨C,hC,hI,hLipC,ho,hsp,hr,?_⟩
  intro ξ hξ hist jstep time g₁ g₂ paths hpaths ζ hζ₀ hζ₁ p he hN μ
  obtain ⟨f,hF,hDif,hpos,⟨D,hD,hR⟩,A₀,a₀,B₀,b₀,hA₀,ha₀,hB₀,hb₀,hU,hL⟩ :=
    actual_native_raw_gaussian_bounds F depth hξ hist jstep (depth+1) nw time hp g₁ g₂ paths hpaths
      ζ hζ₀ hζ₁ he
  have hT : TameRatio f 1 := ⟨hDif.of_le (by norm_num),A₀,B₀,a₀,b₀,D,
    hA₀,hB₀,ha₀,hb₀,hD.le,hU,hL,fun y => by simpa only [pow_one] using hR y⟩
  exact observed_priced_density hN _ ⟨f,hF,hDif,hT⟩ C hC hI hLipC.1 hLipC.2
end
end ColdStartV13.VisitFullArrayTameDensity
#print axioms ColdStartV13.VisitFullArrayTameDensity.actual_full_endpoint_tame_density
