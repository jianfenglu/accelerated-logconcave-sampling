import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitAmbientGainPDE
import ColdStartV13.VisitSparePhysical

/-! Measurability of the actual padded Gaussian likelihood with a
varying finite precision. The adjoint is the original normalized
physical column, evaluated without a chosen conditional version. -/
namespace ColdStartV13.V0808NativeRawBorel
open MeasureTheory WithLp
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_contDiff pairDensity pairDensity_contDiff)
open ColdStartV13.VisitMovingGainScore (readL)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitSparePhysical (observedColumn scaledSpare spareGain precisionGain)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => State d n

theorem read (b : ℝ→Fin n→ℝ) (hb : ∀i,Measurable (fun p=>b p i)) :
    Measurable (fun z : ℝ×S=>readL (b z.1) z.2) := by
  let R := fun z : ℝ×S=>(lift (d:=d) (b z.1)).adjoint z.2.2
  have h (i : Fin d) : Measurable (fun z : ℝ×S=>∑ j,(b z.1 j)*z.2.2 (j,i)) := by
    apply Finset.measurable_sum
    intro j _
    have he : Measurable (fun z : ℝ×S=>z.2.2 (j,i)) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n×Fin d=>ℝ) (j,i)).measurable.comp
        (measurable_snd.comp measurable_snd)
    exact ((hb j).comp measurable_fst).mul he
  have hR : Measurable R := by
    have hm := (PiLp.continuous_toLp 2 (fun _ : Fin d=>ℝ)).measurable.comp (measurable_pi_iff.mpr h)
    have he : (fun z : ℝ×S=>WithLp.toLp 2 (fun i : Fin d=>∑j,(b z.1 j)*z.2.2 (j,i)))=R := by
      funext z
      ext i
      exact (adjoint_apply_coord (b z.1) z.2.2 i).symm
    exact he ▸ hm
  exact (WithLp.measurable_toLp 2 _).comp ((measurable_fst.comp measurable_snd).prodMk hR)

theorem actual (k : ℝ→Joint X→ℝ) (hk : Measurable (Function.uncurry k))
    (b : ℝ→Fin n→ℝ) (hb : ∀i,Measurable (fun p=>b p i)) :
    Measurable (fun z : ℝ×S=>raw (k z.1) (b z.1) z.2) :=
  ((pairDensity_contDiff stdDensity stdDensity_contDiff).continuous.measurable.comp
    (measurable_snd : Measurable (Prod.snd : ℝ×S→S))).mul
      (hk.comp (measurable_fst.prodMk (read b hb)))

theorem column (a : Fin n→ℝ) (j : Fin n) (i : Fin n) :
    Measurable (fun p : ℝ=>observedColumn a j (precisionGain (max 10 p)) i) := by
  by_cases hi : i=j
  · unfold observedColumn scaledSpare spareGain precisionGain
    simp only [ite_eq_left hi]
    fun_prop
  · unfold observedColumn scaledSpare precisionGain
    simp only [ite_eq_right hi]
    fun_prop

end
end ColdStartV13.V0808NativeRawBorel

#assert_standard_axioms ColdStartV13.V0808NativeRawBorel.read
#print axioms ColdStartV13.V0808NativeRawBorel.read
#assert_standard_axioms ColdStartV13.V0808NativeRawBorel.actual
#print axioms ColdStartV13.V0808NativeRawBorel.actual
#assert_standard_axioms ColdStartV13.V0808NativeRawBorel.column
#print axioms ColdStartV13.V0808NativeRawBorel.column
