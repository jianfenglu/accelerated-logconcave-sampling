import ColdStartV13.VisitTerminalBetaNativeWindowLogGauge

namespace ColdStartV13.VisitTerminalBetaNativeObservedWindowMatch
open Real MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitTerminalActualCompactGain (chart safeStd)
open ColdStartV13.VisitComplementDensity (pairDensity)
open ColdStartV13.VisitTerminalRowLikelihood (w var residual)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.HeatEquation (prefactor)
noncomputable section

variable {X K : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
  [MeasurableSpace K] [BorelSpace K]

/-- Compare the exact full observed Haar density at fixed physical Y,N
against the native fixed-N row used in the true momentum score. The only
remaining log difference is a positive normalization independent of O. -/
theorem actual (g : (X×X)×K→ℝ) (D : (X×X)×K→L[ℝ]X)
    (C : X×K→L[ℝ]X) (R : K→X×X) (y N : X)
    {a s β χ p h M : ℝ} (ha : 0<a) (hM : 0<M)
    (hv : 0<var β χ p h) (hs : (safeStd s)^2=var β χ p h)
    (hC : ∀k,s • C (y,k)=β • ((R k).1+h • (R k).2))
    (hD : ∀k,D ((y,N),k)=β • ((R k).1+h • (R k).2))
    {j : ℕ} (ht : TameRatio (fun z : X×K=>g ((z.1,N),z.2)/M) j)
    (hg : ∀z : X×K,0<g ((z.1,N),z.2)/M) :
    let T := (chart C s).symm
    let m := fun o : X=>∫k : K,pairDensity (fun z : X×K=>g ((z.1,N),z.2)/M) (T ((y,o),k))
    let F := fun o : X=>a*(∫k : K,g ((y,N),k)*
      exp (-‖o-D ((y,N),k)‖^2/(2*var β χ p h)))
    let c := (a/prefactor X (var β χ p h))*
      (prefactor X (var β χ p h)*M/prefactor X 1)
    0<c ∧ (∀o,F o=c*m o) ∧ ∀o,0<m o→log (F o)=log (m o)+log c := by
  intro T m F c
  let gN := fun z : X×K=>g ((z.1,N),z.2)/M
  let U := fun o : X=>prefactor X (var β χ p h)*(∫k : K,(M*gN (y,k))*w β χ p h (R k) o)
  let d := prefactor X (var β χ p h)*M/prefactor X 1
  have hP : 0<prefactor X (var β χ p h) := by unfold prefactor; positivity
  obtain ⟨hd,hU,_⟩:=VisitTerminalBetaNativeWindowLogGauge.actual gN ht hg C R y hM hv hs hC
  have hI (o : X) : (∫k : K,(M*gN (y,k))*w β χ p h (R k) o)=
      ∫k : K,g ((y,N),k)*exp (-‖o-D ((y,N),k)‖^2/(2*var β χ p h)) := by
    apply integral_congr_ae
    apply ae_of_all
    intro k
    have hm : M*gN (y,k)=g ((y,N),k) := by
      dsimp only [gN]
      rw [mul_comm,div_mul_cancel₀ _ hM.ne']
    dsimp only
    rw [hm,hD,w,VisitTerminalRowLikelihood.residual,norm_sub_rev]
  have hq : 0<c := mul_pos (div_pos ha hP) hd
  have hF (o : X) : F o=c*m o := calc
    F o=(a/prefactor X (var β χ p h))*U o := by
      dsimp only [F,U]
      rw [hI,←mul_assoc,div_mul_cancel₀ _ hP.ne']
    _=c*m o := by
      have he : U o=d*m o := hU o
      rw [he]
      exact (mul_assoc _ _ _).symm
  refine ⟨hq,hF,?_⟩
  intro o hm
  rw [hF,log_mul hq.ne' hm.ne',add_comm]

end
end ColdStartV13.VisitTerminalBetaNativeObservedWindowMatch
#print axioms ColdStartV13.VisitTerminalBetaNativeObservedWindowMatch.actual
