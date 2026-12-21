import ColdStartV13.VisitTerminalPhysicalScoreJetPredecessors

namespace ColdStartV13.VisitTerminalBetaNativeWindowLogGauge
open Real MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitTerminalActualCompactGain (chart safeStd)
open ColdStartV13.VisitComplementDensity (pairDensity)
open ColdStartV13.VisitTerminalRowLikelihood (w var)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.HeatEquation (prefactor)
noncomputable section

variable {X K : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
  [MeasurableSpace K] [BorelSpace K]

/-- Before the normalization at the actual retained N, the same original
physical row has exactly the same momentum log derivative. The change
is the actual N mass and row normalizer, constant in the observed o.
This uses the literal Gaussian weight of the strict native window. -/
theorem actual (g : X×K→ℝ) {j : ℕ} (ht : TameRatio g j)
    (hg : ∀z,0<g z) (C : X×K→L[ℝ]X) (R : K→X×X) (y : X)
    {s β χ p h M : ℝ} (hM : 0<M) (hv : 0<var β χ p h)
    (hs : (safeStd s)^2=var β χ p h)
    (hc : ∀k,s • C (y,k)=β • ((R k).1+h • (R k).2)) :
    let T := (chart C s).symm
    let m := fun o : X=>∫k : K,pairDensity g (T ((y,o),k))
    let F := fun o : X=>prefactor X (var β χ p h) *
      (∫k : K,(M*g (y,k))*w β χ p h (R k) o)
    let c := prefactor X (var β χ p h)*M/prefactor X 1
    0<c ∧ (∀o,F o=c*m o) ∧
      ∀o,0<m o→log (F o)=log (m o)+log c := by
  intro T m F c
  have hA : 0<prefactor X 1 := by unfold prefactor; positivity
  have hB : 0<prefactor X (var β χ p h) := by unfold prefactor; positivity
  have hc₀ : 0<c := div_pos (mul_pos hB hM) hA
  have hEq (o : X) : F o=c*m o := by
    have hMass := (VisitTerminalPhysicalWindowMass.actual g ht hg C R y hv hs hc).2.2.1 o
    change m o=prefactor X 1*(∫k : K,g (y,k)*(w β χ p h (R k) o*1)) at hMass
    rw [hMass]
    simp only [mul_one]
    have hInt :(∫k : K,(M*g (y,k))*w β χ p h (R k) o)=
        M*(∫k : K,g (y,k)*w β χ p h (R k) o) := by
      simp only [mul_assoc,integral_const_mul]
    dsimp only [F,c]
    rw [hInt]
    field_simp [hA.ne']
  refine ⟨hc₀,hEq,?_⟩
  intro o hm
  rw [hEq,log_mul hc₀.ne' hm.ne',add_comm]

end
end ColdStartV13.VisitTerminalBetaNativeWindowLogGauge
#print axioms ColdStartV13.VisitTerminalBetaNativeWindowLogGauge.actual
