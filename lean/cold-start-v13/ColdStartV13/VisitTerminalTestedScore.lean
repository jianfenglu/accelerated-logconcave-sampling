import ColdStartV13.VisitNativeDensityIBP
import ColdStartV13.VisitTerminalWeightedRows
namespace ColdStartV13.VisitTerminalTestedScore
open MeasureTheory Set
open ColdStartV13.VisitNativeDensityIBP ColdStartV13.RelativeDeBruijn
noncomputable section
variable {A S : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
 [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup S] [NormedSpace ℝ S]
 [MeasurableSpace S] [BorelSpace S]
omit [BorelSpace A] [NormedAddCommGroup S] [NormedSpace ℝ S] [BorelSpace S] in
/-- Testing a conditional expectation against an arbitrary integrable observed multiplier. -/
theorem tested_cond (μ : Measure A) [IsFiniteMeasure μ] (T : A→S) (hT : Measurable T) (φ : S→ℝ)
    (hφ : Measurable φ) (Z : A→ℝ) (hZ : Integrable Z μ) (hφZ : Integrable (fun x=>φ (T x)*Z x) μ) :
    (∫x, φ (T x)*μ[Z | (inferInstance : MeasurableSpace S).comap T] x ∂μ)=∫x,φ (T x)*Z x ∂μ := by
  have hφ' : StronglyMeasurable[(inferInstance : MeasurableSpace S).comap T] (φ ∘ T) :=
    hφ.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  have h := condExp_smul_of_aestronglyMeasurable_left hφ'.aestronglyMeasurable hφZ hZ
  have hEq := integral_congr_ae h
  rw [integral_condExp hT.comap_le] at hEq
  exact hEq.symm
/-- Directional weak relative score under a physical linear read. Set base(x)=⟨Λx,w⟩,
Λu=w for the momentum score; for a moving row use Λu=0 and base(x)=dotΛ x.
The projected score/velocity is the *actual conditional mean*, not a hypothesis. -/
theorem projected (m : Measure A) [m.IsAddHaarMeasure] (p : A→ℝ)
    (hpos : ∀x,0<p x) (hp : Differentiable ℝ p) [IsFiniteMeasure (densityLaw m p)]
    (T : A→L[ℝ] S) (u : A) (φ : S→ℝ) (hφ : Differentiable ℝ φ) (base : A→ℝ) :
    let μ := densityLaw m p
    let L := fun x=>fderiv ℝ (Real.log ∘ p) x u
    let Z := fun x=>L x+base x
    Integrable Z μ → Integrable (φ ∘ T) μ →
    Integrable (fun x=>φ (T x)*L x) μ → Integrable (fun x=>φ (T x)*base x) μ →
    Integrable (fun x=>fderiv ℝ φ (T x) (T u)) μ →
    (∫x,fderiv ℝ φ (T x) (T u) ∂μ) =
      (∫x,φ (T x)*base x ∂μ)-(∫x,φ (T x)*μ[Z | (inferInstance : MeasurableSpace S).comap T] x ∂μ) := by
  intro μ L Z hZ hφI hL hB hd
  have hcomp (x:A) : fderiv ℝ (φ ∘ T) x u=fderiv ℝ φ (T x) (T u) := by
    rw [fderiv_comp x (hφ _) (T.differentiableAt),T.fderiv]; rfl
  have hZ' : Integrable (fun x=>φ (T x)*Z x) μ := by
    simpa only [Z,mul_add] using (show Integrable (fun x=>φ (T x)*L x+φ (T x)*base x) μ from hL.add hB)
  have hconst (x:A) : fderiv ℝ (fun _ : A=>(1:ℝ)) x u=0 := by
    rw [(hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).fderiv]; rfl
  have hIBP := density_coordinate_ibp m p (φ ∘ T) (fun _=>1) u hpos hp (hφ.comp T.differentiable)
    (differentiable_const _) (by simpa only [Function.comp_apply,mul_one,one_mul,mul_comm,L,μ] using hL)
    (by simpa only [mul_one] using hφI) (by simpa only [mul_one,hcomp] using hd)
    (by simp only [hconst,mul_zero]; exact integrable_const (μ:=densityLaw m p) (0:ℝ))
  have h₁ : (∫x,fderiv ℝ φ (T x) (T u) ∂μ) = -(∫x,φ (T x)*L x ∂μ) := by
    simpa only [hcomp,Function.comp_apply,hconst,sub_zero,
      mul_one,mul_neg,integral_neg,L,μ] using hIBP.symm
  rw [h₁,tested_cond μ T T.continuous.measurable φ hφ.continuous.measurable Z hZ hZ']
  simp only [Z,mul_add,integral_add hL hB]
  ring
end
end ColdStartV13.VisitTerminalTestedScore
#print axioms ColdStartV13.VisitTerminalTestedScore.projected
