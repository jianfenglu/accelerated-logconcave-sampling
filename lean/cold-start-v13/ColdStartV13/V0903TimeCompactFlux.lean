import ColdStartV13.ClockWeightedDivergence
import ColdStartV13.StandardAxiomAudit
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ColdStartV13.V0903TimeCompactFlux
open Set Filter MeasureTheory Real
open ClockWeightedDivergence (divergence divergence_basis)
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Test the strong continuity equation on the actual Haar space. Compact
testing requires no global bound on the derivative of its velocity: all
occurrences of that derivative are confined to the support of the test. -/
theorem compact (m : Measure E) [m.IsAddHaarMeasure] (p j : E→ℝ) (V : E→E)
    (hp : ContDiff ℝ 1 p) (hV : ContDiff ℝ 1 V) (pos : ∀x,0<p x)
    (eq : ∀x,j x=p x*(-divergence V x-fderiv ℝ (log ∘ p) x (V x)))
    (φ : E→ℝ) (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    (∫x,φ x*j x ∂m)=(∫x,p x*fderiv ℝ φ x (V x) ∂m) := by
  classical
  let W := fun x=>p x • V x
  have cw : ContDiff ℝ 1 W := hp.smul hV
  have dj (x) : j x= -divergence W x := by
    have dt := ((hp.differentiable_one x).hasFDerivAt.smul (hV.differentiable_one x).hasFDerivAt).fderiv
    change fderiv ℝ W x=_ at dt
    have lg : fderiv ℝ (log ∘ p) x (V x)=(p x)⁻¹*fderiv ℝ p x (V x) :=
      congrArg (fun T : E→L[ℝ]ℝ=>T (V x)) (((hp.differentiable_one x).hasFDerivAt.log (pos x).ne').fderiv)
    rw [eq,lg]
    simp only [divergence,dt]
    change _= -LinearMap.trace ℝ E (p x • (fderiv ℝ V x).toLinearMap + (fderiv ℝ p x).toLinearMap.smulRight (V x))
    rw [map_add,map_smul,LinearMap.trace_smulRight,smul_eq_mul]
    change p x*(-(LinearMap.trace ℝ E (fderiv ℝ V x).toLinearMap)-(p x)⁻¹*(fderiv ℝ p x) (V x))=
      -(p x*(LinearMap.trace ℝ E (fderiv ℝ V x).toLinearMap)+(fderiv ℝ p x) (V x))
    field_simp [(pos x).ne'];ring
  let b := Module.finBasis ℝ E
  let Wᵢ := fun i x => b.coord i (W x)
  let d := fun (f : E→ℝ) i x=>fderiv ℝ f x (b i)
  have cW (i) : ContDiff ℝ 1 (Wᵢ i) := (b.coord i).toContinuousLinearMap.contDiff.comp cw
  have cd (f : E→ℝ) (hf : ContDiff ℝ 1 f) (i) : Continuous (d f i) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ai (i) : Integrable (fun x=>φ x*d (Wᵢ i) i x) m :=
    (hφ.continuous.mul (cd _ (cW i) i)).integrable_of_hasCompactSupport hs.mul_right
  have bi (i) : Integrable (fun x=>d φ i x*Wᵢ i x) m :=
    ((cd _ hφ i).mul (cW i).continuous).integrable_of_hasCompactSupport ((hs.fderiv_apply ℝ (b i)).mul_right)
  have zz (i) : (∫x,φ x*d (Wᵢ i) i x ∂m) = -(∫x,d φ i x*Wᵢ i x ∂m) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (bi i) (ai i)
      ((hφ.continuous.mul (cW i).continuous).integrable_of_hasCompactSupport hs.mul_right)
      (fun x _=>hφ.differentiable_one x) (fun x _=>(cW i).differentiable_one x)
  have left (x) : φ x*j x= -(∑i,φ x*d (Wᵢ i) i x) := by
    rw [dj,divergence_basis cw.differentiable_one,←Finset.mul_sum,mul_neg]
  have right (x) : p x*fderiv ℝ φ x (V x) = ∑i,d φ i x*Wᵢ i x := by
    have e := congrArg (fderiv ℝ φ x) (b.sum_repr (W x))
    rw [map_sum] at e
    change _=∑i,fderiv ℝ φ x (b i)*b.repr (W x) i
    rw [←show fderiv ℝ φ x (W x)=p x*fderiv ℝ φ x (V x) by dsimp only [W];rw [map_smul,smul_eq_mul],←e]
    exact Finset.sum_congr rfl (fun i _=>by rw [map_smul,smul_eq_mul,mul_comm])
  simp_rw [left,right]
  rw [integral_neg,integral_finsetSum _ (fun i _=>ai i),integral_finsetSum _ (fun i _=>bi i)]
  simp only [zz,Finset.sum_neg_distrib,neg_neg]

end
end ColdStartV13.V0903TimeCompactFlux
#assert_standard_axioms ColdStartV13.V0903TimeCompactFlux.compact
