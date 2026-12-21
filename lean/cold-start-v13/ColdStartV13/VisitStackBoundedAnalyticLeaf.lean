import ColdStartV13.VisitStackBoundedTriangular
import ColdStartV13.VisitStackBoundedInverseEnvelope

namespace ColdStartV13.VisitStackBoundedAnalyticLeaf

open ContinuousLinearMap
open ColdStartV13.VisitStackAnalyticNearIdentity ColdStartV13.VisitStackFiniteJetEnvelope
open ColdStartV13.VisitStackBoundedInverseEnvelope ColdStartV13.VisitStackBoundedJetLinear
open ColdStartV13.VisitTriangularTrace
open scoped ContDiff
noncomputable section

variable {X B : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [CompleteSpace X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [CompleteSpace B]

/-- The local actual fibre and its inverse carry uniform finite jets
as joint functions of position and raw/observed noise, not merely
on each chart with the position frozen. -/
theorem analytic_leaf (Δ : X×B→B) (hA : ContDiff ℝ ω Δ)
    (hsmall : ∀ z,‖fderiv ℝ Δ z‖≤1/2)
    {k : ℕ} (hB : Bounded Δ k) :
    ∃ e : X→B≃B, (∀ z : X×B,e z.1 z.2=z.2+Δ z) ∧
      ContDiff ℝ ω (fun z : X×B=>e z.1 z.2) ∧
      ContDiff ℝ ω (fun z : X×B=>(e z.1).symm z.2) ∧
      Bounded (fun z : X×B=>e z.1 z.2) k ∧
      Bounded (fun z : X×B=>(e z.1).symm z.2) k := by
  obtain ⟨e,he,hF,hI⟩ := analytic_fibre Δ hA hsmall
  let L : X×B→L[ℝ]B := ContinuousLinearMap.snd ℝ X B
  have hFB : Bounded (fun z : X×B=>e z.1 z.2) k := by
    rw [show (fun z : X×B=>e z.1 z.2)=L+Δ from funext he]
    exact add L.contDiff hA (linear L k) hB
  let P : X×B→X×B := fun z => (0,Δ z)
  have hP : ContDiff ℝ ω P := contDiff_const.prodMk hA
  let Q := extend (Equiv.refl X) (id : X→X) e
  have hEq (z : X×B) : Q z = z+P z := by
    exact Prod.ext (add_zero z.1).symm (he z)
  have hQI : ContDiff ℝ ω Q.symm := contDiff_fst.prodMk hI
  have hPB : Bounded P k := by
    exact pair (0 : X×B→L[ℝ]X).contDiff hA (linear 0 k) hB
  have hPS (z : X×B) : ‖fderiv ℝ P z‖≤1/2 := by
    have hh := ((hasFDerivAt_const (𝕜:=ℝ) (0:X) z).prodMk
      (((hA.differentiable (by simp)) z).hasFDerivAt)).fderiv
    change fderiv ℝ P z=_ at hh
    rw [hh,ContinuousLinearMap.opNorm_prod,Prod.norm_def,norm_zero]
    exact max_le (by norm_num) (hsmall z)
  have hBQI := analytic_inverse_bounded P hP Q hEq hQI hPS hPB
  have hIB : Bounded (fun z : X×B=>(e z.1).symm z.2) k :=
    comp L Q.symm L.contDiff hQI (linear L k) hBQI
  exact ⟨e,he,hF,hI,hFB,hIB⟩

#print axioms analytic_leaf
end
end ColdStartV13.VisitStackBoundedAnalyticLeaf
