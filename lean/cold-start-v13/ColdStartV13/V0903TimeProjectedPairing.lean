import ColdStartV13.KineticCurrentProjection
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0903TimeProjectedPairing
open MeasureTheory InnerProductSpace
open scoped MeasureTheory
noncomputable section
variable {Ω Y E : Type*} [m : MeasurableSpace Ω] [n : MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A test measurable at this receiver sees exactly its own normalized
momentum score, not an independently projected old mark. Used twice,
once at (Y,N,O) and once at (x,O), with the same physical old Z. -/
theorem observed (μ:Measure Ω) [IsProbabilityMeasure μ] (T:Ω→Y) (mt:Measurable T)
    (u w:Y→E) (mu:StronglyMeasurable u) (z:Ω→E) (uz:MemLp (u ∘ T) 2 μ) (mz:MemLp z 2 μ)
    (β:ℝ) (pos:0<β) (score:(w ∘ T)=ᵐ[μ] (β • μ[z | n.comap T])) :
    (∫x,inner ℝ (u (T x)) (z x) ∂μ)=
      (∫x,inner ℝ (u (T x)) (w (T x)) ∂μ)/β := by
  let m' := n.comap T
  let U := uz.toLp (u ∘ T)
  let Z := mz.toLp z
  let P : Lp E 2 μ := condExpL2 E ℝ mt.comap_le Z
  have um : StronglyMeasurable[m'] (u ∘ T) :=
    mu.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  have un : AEStronglyMeasurable[m'] U μ := um.aestronglyMeasurable.congr uz.coeFn_toLp.symm
  have ep : P=ᵐ[μ] μ[z|m'] := mz.condExpL2_ae_eq_condExp mt.comap_le
  have ip : inner ℝ P U=inner ℝ Z U := inner_condExpL2_eq_inner_fun mt.comap_le Z U un
  have lhs : (∫x,inner ℝ (u (T x)) (z x) ∂μ)=inner ℝ Z U := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [uz.coeFn_toLp,mz.coeFn_toLp] with x hu hz
    rw [hz,hu,Function.comp_apply,real_inner_comm]
  have rhs : (∫x,inner ℝ (u (T x)) (w (T x)) ∂μ)=β*inner ℝ P U := by
    rw [L2.inner_def,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [uz.coeFn_toLp,ep,score] with x hu hp hw
    change w (T x)=β • μ[z|m'] x at hw
    change inner ℝ (u (T x)) (w (T x))=β*inner ℝ (P x) (U x)
    rw [hu,hp,Function.comp_apply,hw,real_inner_smul_right,real_inner_comm]
  rw [lhs,rhs,ip]
  field_simp

end
end ColdStartV13.V0903TimeProjectedPairing
#assert_standard_axioms ColdStartV13.V0903TimeProjectedPairing.observed
