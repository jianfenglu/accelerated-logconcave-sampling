import ColdStartV13.VisitFreshSignedEndpoint
namespace ColdStartV13.VisitFreshLocalResidual
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.VisitLocalAugmentedReadoutJets ColdStartV13.VisitFreshFittedClock
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGrid ColdStartV13.GainSkewScalar ColdStartV13.VisitFreshSignedEndpoint
open scoped ContDiff NNReal
noncomputable section
variable {r : ℝ}
theorem actual {B K s d : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x) (x : V (Fin d)) :
    let E := V (Fin d)
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let q := Precision.q B K
    let a := Precision.a B K
    let gain := VisitShift.endpoint (q^2)
    let c := (1/2:ℝ)
    let μ := gibbs (scaledPotential U a)
    let Γ := (stdGaussian E).prod (stdGaussian E)
    ∃ S : E×E→ℝ→E, ∃ φ : E≃E, (∀ w,φ w=S (x,w) gain) ∧
      (∀ v,S v 0=v.2 ∧ ∀ t∈Icc 0 gain,HasDerivWithinAt (S v)
        (-r • axisForce μ (scaledPotential U a) r v.1 t (S v t)) (Icc 0 gain) t) ∧
      let M := fun w=>-((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b=>S (b,w) gain) x))
      let Q := fun w=>axisForce μ (scaledPotential U a) r x gain (φ w)
      let V := fun z : E×E=>c • (M z.1 z.2,meanForce μ (scaledPotential U a) r x-Q z.1)
      ∃ Ψ : ℝ→(E×E)→E×E, (∀ z,Ψ 0 z=z) ∧ ∀ u∈Icc (0:ℝ) 1,
        Γ.map (Ψ u)=Γ ∧ (∀ z, HasDerivAt (fun t=>Ψ t z) (V (Ψ u z)) u) ∧
        let Cfit := clock false true F hr hr1 x u
        let Cref := fun z=>φ ((Ψ u z).1)
        let dG := fun z=>deriv (fun v=>clock true true F hr hr1 x v z) u
        let dGref := fun z=>c • (meanForce μ (scaledPotential U a) r x-Q ((Ψ u z).1))
        let Rloc := fun z=>c • (meanForce μ (scaledPotential U a) r x-axisForce μ (scaledPotential U a) r x gain (Cfit z))-dG z
        MemLp Rloc 2 Γ ∧
        (∫ z,‖Rloc z‖^2 ∂Γ)≤2*(c*a)^2*(∫ z,‖Cfit z-Cref z‖^2 ∂Γ)+2*(∫ z,‖dG z-dGref z‖^2 ∂Γ) := by
  intro E F q a gain c μ Γ
  obtain ⟨S,φ,hφ,hS,Ψ,h0,hP⟩ := VisitFreshSignedEndpoint.actual hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode x
  refine ⟨S,φ,hφ,hS,?_⟩
  intro M Q V
  refine ⟨Ψ,h0,fun u hu=>⟨(hP u hu).1,(hP u hu).2.1,?_⟩⟩
  intro Cfit Cref dG dGref Rloc
  have hC := (hP u hu).2.2 false true
  have hG := (hP u hu).2.2 true true
  have hCfit : MemLp (fun z=>Cfit z-Cref z) 2 Γ := hC.2.1
  have hdGref : MemLp (fun z=>dG z-dGref z) 2 Γ := by
    let p₂ := ContinuousLinearMap.snd ℝ E E
    have he : (fun z=>fderiv ℝ (VisitFreshSignedEndpoint.read φ true true) (Ψ u z) (V (Ψ u z)))=dGref := by
      funext z
      change fderiv ℝ (⇑p₂ : E×E→E) (Ψ u z) (V (Ψ u z))=_
      rw [p₂.fderiv];rfl
    have hh := hG.2.2.1
    change MemLp (fun z=>dG z-fderiv ℝ (VisitFreshSignedEndpoint.read φ true true) (Ψ u z) (V (Ψ u z))) 2 Γ at hh
    simpa only [←he] using hh
  have hq := (scheduled_row_inputs hB hK hdy hCut).2.1
  have hgain := local_clock_gain (sq_pos_of_pos hq) F.q_ceil
  have hc := rows hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode false true x hu
  have hd := rows hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode true true x hu
  exact VisitFreshPhysicalVelocity.local_residual hk (Precision.a_pos (by omega)) hr hr1 hU hsc hLip x₀ hmode hgain.1.le hgain.2.1
    (by norm_num [c] : 0≤c) x Cfit Cref dG hc.1.continuous.measurable hd.2.1.continuous.measurable hCfit hdGref
#print axioms actual
end
end ColdStartV13.VisitFreshLocalResidual
