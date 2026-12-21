import ColdStartV13.VisitTerminalObservedExplicitMark
import ColdStartV13.VisitTerminalOriginalSideOrder
namespace ColdStartV13.VisitTerminalGlobalBayesSplit
open MeasureTheory ProbabilityTheory Real ContinuousLinearMap
open ColdStartV13.VisitTerminalObservedImpulseEnvelope (shear)
open ColdStartV13.VisitComplementDensity (pairDensity)
noncomputable section
set_option maxHeartbeats 650000
variable {X K V:Type*}
 [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]
 [NormedAddCommGroup V][NormedSpace ℝ V]
local notation "S" => X×X

/-- The posterior quotient on the original full tagged observation equals
the copied N-first native frame quotient pointwise. The fixed side mass
cancels; the original fresh Gaussian, nuisance coordinate, and mark are
not replaced. Applies to the true momentum mark, spatial score or any
other marked old source function on this same bank. -/
theorem actual (g:S×K→ℝ)(F:S×K→V)
    (C₀:S×K→L[ℝ]X)(C:X×K→L[ℝ]X)(hC:∀y n k,C₀ ((y,n),k)=C (y,k))
    {σ m:ℝ}(hs:0<σ)(hm:0<m)(y n o:X):
    let T₀:=(shear C₀ σ hs.ne').symm
    let T:=(shear C σ hs.ne').symm
    let gₙ:=fun z:X×K=>g ((z.1,n),z.2)/m
    let Fₙ:=fun z:X×K=>F ((z.1,n),z.2)
    let m₀:=∫k:K,pairDensity g (T₀ (((y,n),o),k))
    let N₀:=∫k:K,pairDensity g (T₀ (((y,n),o),k)) • F (T₀ (((y,n),o),k)).1
    let m₁:=∫k:K,pairDensity gₙ (T ((y,o),k))
    let N₁:=∫k:K,pairDensity gₙ (T ((y,o),k)) • Fₙ (T ((y,o),k)).1
    m₁=m⁻¹*m₀ ∧ N₁=m⁻¹ • N₀ ∧ m₁⁻¹ • N₁=m₀⁻¹ • N₀:=by
  intro T₀ T gₙ Fₙ m₀ N₀ m₁ N₁
  have D(k:K):pairDensity gₙ (T ((y,o),k))=m⁻¹*pairDensity g (T₀ (((y,n),o),k)):=by
    change (g ((y,n),k)/m)*ColdStartV13.VisitComplementDensity.stdDensity (σ⁻¹ • (o-C (y,k)))=
      m⁻¹*(g ((y,n),k)*ColdStartV13.VisitComplementDensity.stdDensity (σ⁻¹ • (o-C₀ ((y,n),k))))
    rw [hC,div_eq_mul_inv]
    ring
  have D'(k:K):Fₙ (T ((y,o),k)).1=F (T₀ (((y,n),o),k)).1:=rfl
  have mE:m₁=m⁻¹*m₀:=by dsimp only [m₁,m₀];simp_rw [D,integral_const_mul]
  have nE:N₁=m⁻¹ • N₀:=by dsimp only [N₁,N₀];simp_rw [D,D',←smul_smul,integral_smul]
  refine ⟨mE,nE,?_⟩
  rw [mE,nE,smul_smul,show (m⁻¹*m₀)⁻¹*m⁻¹=m₀⁻¹ by
    rw [mul_inv_rev, mul_assoc,inv_inv, mul_inv_cancel₀ hm.ne',mul_one]]
end
end ColdStartV13.VisitTerminalGlobalBayesSplit
#print axioms ColdStartV13.VisitTerminalGlobalBayesSplit.actual
