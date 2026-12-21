import ColdStartV13.V0903NestedScore
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Ring

namespace ColdStartV13.V0903DiagonalSquared
open MeasureTheory InnerProductSpace
open scoped MeasureTheory
noncomputable section
variable {A E : Type*} [m : MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem product (P : Measure A) {f g : A→E} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun z=>inner ℝ (f z) (g z)) P :=
  (hf.norm.integrable_mul hg.norm).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all _ (fun _=>(Real.norm_eq_abs _).trans_le (abs_real_inner_le_norm _ _)))

/-- Compute the literal signed derivative defect on the original source.
Only the lower conditional means of F and Z have to agree; they need not
be identified pointwise and no unjustified projection identity for W is used. -/
theorem actual (P : Measure A) [IsProbabilityMeasure P] (n : MeasurableSpace A)
    (hn : n ≤ m) (F Z W : A→E) (hZ : MemLp Z 2 P) (hW : MemLp W 2 P)
    (mW : StronglyMeasurable[n] W) (hT : P[F|n]=ᵐ[P] P[Z|n]) {b : ℝ} (hb : 0<b) :
    (∫z,‖Z z‖^2 ∂P)-b⁻¹*(∫z,inner ℝ (W z) ((2:ℝ) • P[F|n] z-b⁻¹ • W z) ∂P)=
      ∫z,‖Z z-b⁻¹ • W z‖^2 ∂P := by
  let : MeasurableSpace A := m
  let C := P[Z|n]
  let r := b⁻¹
  let A₀ := fun z=>inner ℝ (W z) (Z z)
  let A₁ := fun z=>inner ℝ (W z) (C z)
  let N := fun z=>‖W z‖^2
  let U := fun z=>‖Z z‖^2
  have i0 : Integrable A₀ P := product P hW hZ
  have i1 : Integrable A₁ P := product P hW (ColdStartV13.OUProjection.memLp_condExp hn hZ)
  have inorm : Integrable N P := hW.integrable_norm_pow' (p:=2)
  have iu : Integrable U P := hZ.integrable_norm_pow' (p:=2)
  have he : (∫z,A₀ z ∂P)=∫z,A₁ z ∂P := by
    have e := condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ) mW.aestronglyMeasurable i0 (hZ.integrable (by norm_num))
    exact (integral_condExp hn).symm.trans (integral_congr_ae e)
  have hR : (∫z,inner ℝ (W z) ((2:ℝ) • P[F|n] z-r • W z) ∂P)=
      2*(∫z,A₁ z ∂P)-r*(∫z,N z ∂P) := by
    rw [←integral_const_mul,←integral_const_mul,←integral_sub (i1.const_mul 2) (inorm.const_mul r)]
    exact integral_congr_ae (hT.mono (fun z hz=>by
      change inner ℝ (W z) ((2:ℝ) • P[F|n] z-r • W z)=_
      rw [hz,inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]))
  have hex : (∫z,‖Z z-r • W z‖^2 ∂P)=
      ((∫z,U z ∂P)+r^2*(∫z,N z ∂P))-2*r*(∫z,A₀ z ∂P) := by
    have plus := integral_add iu (inorm.const_mul (r^2))
    have sub := integral_sub (iu.add (inorm.const_mul (r^2))) (i0.const_mul (2*r))
    change (∫ z,U z+r^2*N z-2*r*A₀ z ∂P)=(∫z,U z+r^2*N z ∂P)-(∫z,2*r*A₀ z ∂P) at sub
    rw [←integral_const_mul,←integral_const_mul,←plus,←sub]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    change ‖Z z-r • W z‖^2=U z+r^2*N z-2*r*A₀ z
    rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hb.le),mul_pow,real_inner_smul_right,real_inner_comm (W z) (Z z)]
    change _=‖Z z‖^2+r^2*‖W z‖^2-2*r*inner ℝ (W z) (Z z)
    ring
  change (∫z,U z ∂P)-r*_=_
  rw [hR,hex,he]; ring

end
end ColdStartV13.V0903DiagonalSquared
#print axioms ColdStartV13.V0903DiagonalSquared.actual
