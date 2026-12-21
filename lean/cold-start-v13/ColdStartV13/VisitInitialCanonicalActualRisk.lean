import ColdStartV13.VisitInitialCanonicalTail
import ColdStartV13.VisitInitialActualNeumannRisk

namespace ColdStartV13.VisitInitialCanonicalActualRisk
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitInitialPhysicalPrefix
open ColdStartV13.VisitInitialPhysicalCotangent ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitChartDivergence
open ColdStartV13.VisitInitialActualTestedExpectation ColdStartV13.VisitInitialActualNeumannRisk
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualNativeMomentumEnergy ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds ColdStartV13.GibbsCurvature ColdStartV13.GainActualForwardClock
open ColdStartV13.VisitInitialCanonicalTail ColdStartV13.Precision
open scoped RealInnerProductSpace BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 600000
variable {d : ℕ}
local notation "X" => Space d

/-- On the actual B_t diffeomorphism the canonical ring inverse is
literally the derivative of its inverse at B_t(x,z); this does not
change sampling coordinates or choose a new chart. -/
theorem canonical_eq_rootK {m : ℕ} {q L : ℝ} (F : Frame m q L X) (t : ℝ)
    (D : X→X≃X) (hB : ∀x z,D x z=B F t x z)
    (hD : ∀ x,Differentiable ℝ (D x)) (hI : ∀x,Differentiable ℝ (D x).symm)
    (x z : X) :
    canonicalRootK (fderiv ℝ (B F t x) z-1) (fderiv ℝ (fun y=>B F t y z) x)=
      rootK F t D x z := by
  let J := fderiv ℝ (D x).symm ((D x) z)
  have he : 1+(fderiv ℝ (B F t x) z-1)=fderiv ℝ (D x) z := by
    rw [funext (hB x)]
    abel
  obtain ⟨hR,hL⟩ := pointwise_inverse (D x) (hD x) (hI x) z
  have hR' : (1+(fderiv ℝ (B F t x) z-1))*J=1 := by rw [he]; exact hR
  have hL' : J*(1+(fderiv ℝ (B F t x) z-1))=1 := by rw [he]; exact hL
  exact rootK_eq _ _ J hR' hL'

/-- The already strict true raw quantitative remainder, with its
inverse expressed canonically (useful for compact time integration).
No extra smoothness, moment or support premise. -/
theorem actual {A K s : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K) (hDim : d≤(2:ℕ)^(Precision.bits A K s))
    {U : X→ℝ} {κ : ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀x,U x₀≤U x) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge (s*A))) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows (s*A) H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {p : ℝ} (hp : 10≤p) (hpMax : p≤100*(Precision.bits A K s:ℝ)+10)
    (t : ℝ) (ht : t∈Icc (0:ℝ) (1/2)) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let n := (paddedRows (s*A) H nw g₁ g₂).length
    let R := lift (d:=d) (basis (0 : Fin (n+1)))
    let Λ := phaseLaw F depth ξ history (jstep+1)
    let b := observedColumn (spareCompletion (reduced (paddedCoeff (s*A) H nw g₁ g₂) ζ))
      (Fin.last n) (precisionGain p)
    let μ := rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
    (∫⁻ y : State d (n+1),ENNReal.ofReal |contraction (sourceQ Λ p (rawRead b y))
      (canonicalRootK (fderiv ℝ (B F t y.1) (R.adjoint y.2)-1)
        (fderiv ℝ (fun x=>B F t x (R.adjoint y.2)) y.1)-
      neumannPrefix (fderiv ℝ (B F t y.1) (R.adjoint y.2)-1)
        (fderiv ℝ (fun x=>B F t x (R.adjoint y.2)) y.1) (Precision.bits A K s))| ∂μ)
      ≤ENNReal.ofReal ((ε₀ A K)^4) := by
  intro F n R Λ b μ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  have hm := (scheduled_row_inputs hA hK hdy hCut).1
  obtain ⟨D₀,hD₀,hRisk⟩ := VisitInitialActualNeumannRisk.actual hA hK hdy hCut hDim
    hk hSC hU hLip x₀ hmode depth hξ history jstep H nw time g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp hpMax t ht
  have hT : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨D₁,hD₁,_,hDS,hDI⟩ := actual_initial_momentum_diffeomorphism_three (depth:=depth)
    hA hK hdy hCut hk hSC hU hLip x₀ hmode (2*t) hT
  have hB (x z : X) : D₁ x z=B F t x z :=
    (hD₁ x z).trans (initial_is_b F hm t x z)
  have hDex : D₀=D₁ := funext (fun x=>Equiv.ext (fun z=>(hD₀ x z).trans (hB x z).symm))
  have hdf (x : X) : Differentiable ℝ (D₁ x) :=
    (hDS.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  have hdi (x : X) : Differentiable ℝ (D₁ x).symm :=
    (hDI.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  have h := canonical_eq_rootK F t D₁ hB hdf hdi
  simpa only [h,←hDex,actualTail,contraction] using hRisk

#print axioms canonical_eq_rootK
#print axioms actual
end
end ColdStartV13.VisitInitialCanonicalActualRisk
