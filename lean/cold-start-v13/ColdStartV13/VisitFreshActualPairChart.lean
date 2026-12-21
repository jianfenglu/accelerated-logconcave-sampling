import ColdStartV13.VisitFreshFibreEquiv
namespace ColdStartV13.VisitFreshActualPairChart
open Set MeasureTheory Real
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshChartPrices
open ColdStartV13.VisitFreshActualPairJets ColdStartV13.VisitFreshFibreEquiv
open ColdStartV13.VisitLocalAugmentedReadoutJets ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds ColdStartV13.GaussianSobolev
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.ScheduledComparisonLaw
open scoped ContDiff NNReal
noncomputable section
variable {r : ℝ}
theorem actual_pair_chart {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x) (u : Times) :
    let q := Precision.q B K
    let a := Precision.a B K
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let C := 14680064*q⁻¹^9*a
    ∃ θ : V (Fin d) → ((V (Fin d) × V (Fin d)) ≃ᵐ (V (Fin d) × V (Fin d))),
      (∀ x A, θ x A=A+correction F hr hr1 u x A) ∧
      (∀ x,LipschitzWith 2 (θ x) ∧ LipschitzWith 2 (θ x).symm) ∧
      let ψ := fun z : Triple (Fin d)=>θ z.1 z.2
      let D := fun z : Triple (Fin d)=>fderiv ℝ (θ z.1) z.2
      ContDiff ℝ ω ψ ∧ ∀ z,
        ‖fderiv ℝ ψ z‖≤3/2 ∧ 0<(D z).det ∧ ‖Ring.inverse (D z)‖≤2 ∧
        ‖fderiv ℝ (fderiv ℝ ψ) z‖≤18*C*r⁻¹ ∧ ‖iteratedFDeriv ℝ 3 ψ z‖≤162*C*(r⁻¹)^2 := by
  intro q a F C
  let c := fun z : Triple (Fin d) => correction F hr hr1 u z.1 z.2
  let ψ := fun z : Triple (Fin d) => z.2+c z
  have h (z : Triple (Fin d)) := actual_pair_prices hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode u z
  have hc : ContDiff ℝ ω c := by
    have he : c = ψ-Prod.snd := by funext v;change c v=v.2+c v-v.2;abel
    rw [he]
    exact (h 0).1.sub contDiff_snd
  obtain ⟨θ,he,hl⟩ := fibre_measurable_equiv c (hc.differentiable (by simp)) (fun z=>(h z).2.1)
  refine ⟨θ,he,hl,?_⟩
  intro ψ' D
  have heq : ψ'=ψ := funext fun z=>he z.1 z.2
  rw [heq]
  refine ⟨(h 0).1,fun z=>?_⟩
  have hD : D z = fderiv ℝ (fun v=>ψ (z.1,v)) z.2 :=
    congrArg (fun f=>fderiv ℝ f z.2) (funext (he z.1))
  rw [hD]
  exact (h z).2.2
#print axioms actual_pair_chart
end
end ColdStartV13.VisitFreshActualPairChart