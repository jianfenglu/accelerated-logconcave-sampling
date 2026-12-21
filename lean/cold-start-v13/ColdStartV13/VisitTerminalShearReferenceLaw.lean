import ColdStartV13.VisitTerminalDiscardedReferenceLSI
import ColdStartV13.VisitJointPhaseDensityPullback
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Probability.Kernel.Composition.WithDensity

namespace ColdStartV13.VisitTerminalShearReferenceLaw

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Real
open ColdStartV13.VisitJointPhaseDensityPullback ColdStartV13.GibbsCurvature
open scoped ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def shear (c : ℝ) : E×E ≃ᵐ E×E where
  toFun z := (z.1+c • z.2,z.2)
  invFun z := (z.1-c • z.2,z.2)
  left_inv z := Prod.ext (add_sub_cancel_right z.1 (c • z.2)) rfl
  right_inv z := Prod.ext (sub_add_cancel z.1 (c • z.2)) rfl
  measurable_toFun := (measurable_fst.add (measurable_const.smul measurable_snd)).prodMk measurable_snd
  measurable_invFun := (measurable_fst.sub (measurable_const.smul measurable_snd)).prodMk measurable_snd

theorem volume_shear (c : ℝ) :
    MeasurePreserving (shear c) ((volume : Measure E).prod volume) (volume.prod volume) := by
  let v := (volume : Measure E)
  have h : MeasurePreserving (fun z : E×E => (z.1,c • z.1+z.2)) (v.prod v) (v.prod v) :=
    (MeasurePreserving.id v).skew_product (by fun_prop)
      (Eventually.of_forall fun z => map_add_left_eq_self v (c • z))
  have hs := measurePreserving_swap (μ:=v) (ν:=v)
  have he : (shear c : E×E→E×E) =
      Prod.swap ∘ ((fun z : E×E => (z.1,c • z.1+z.2)) ∘ Prod.swap) := by
    funext z
    exact Prod.ext (add_comm _ _) rfl
  rw [he]
  exact hs.comp (h.comp hs)

def potential (V : E→ℝ) (c : ℝ) (x n : E) : ℝ := V (x-c • n)+(1/2)*‖n‖^2

/-- Isolate the true reference potential after the terminal position
shear. The scale factor is fixed by the original two marginal
normalizations, and not allowed to vary with the discarded n. -/
theorem shear_density (V : E→ℝ) (hV : Continuous V) (c : ℝ) {A B : ℝ}
    (hA : 0≤A) :
    Measure.map (shear c)
      (((volume : Measure E).withDensity (fun y => ENNReal.ofReal (A*exp (-V y)))).prod
        ((volume : Measure E).withDensity (fun n => ENNReal.ofReal (B*exp (-(1/2)*‖n‖^2))))) =
      ((volume : Measure E).prod volume).withDensity
        (fun z => ENNReal.ofReal ((A*B)*exp (-potential V c z.1 z.2))) := by
  let ν := (volume : Measure E).prod (volume : Measure E)
  let F : E×E→ℝ≥0∞ := fun z => ENNReal.ofReal ((A*B)*exp (-potential V c z.1 z.2))
  have hp : Continuous (fun z : E×E => potential V c z.1 z.2) := by unfold potential; fun_prop
  have hF : Measurable F := ENNReal.measurable_ofReal.comp ((hp.neg.rexp.const_mul _).measurable)
  change _ = ν.withDensity F
  have hP := map_density_pullback ν (shear c).measurable hF
  rw [(volume_shear c).map_eq] at hP
  rw [← hP]
  congr 1
  rw [prod_withDensity (by fun_prop) (by fun_prop)]
  apply withDensity_congr_ae
  filter_upwards with z
  change ENNReal.ofReal (A*exp (-V z.1))*ENNReal.ofReal (B*exp (-(1/2)*‖z.2‖^2)) =
    ENNReal.ofReal ((A*B)*exp (-(V ((z.1+c • z.2)-c • z.2)+(1/2)*‖z.2‖^2)))
  rw [← ENNReal.ofReal_mul (mul_nonneg hA (exp_pos _).le),add_sub_cancel_right]
  congr 1
  rw [neg_add,exp_add]
  ring

/-- The regular conditional reference at a retained x is precisely the
normalized shear potential. The factor inherited from the old two
marginals cancels, not the position-dependent partition. -/
theorem native_disintegration (V : E→ℝ) (hV : Continuous V) (c K : ℝ) (hK : 0≤K)
    (hi : ∀ x, Integrable (fun n=>exp (-potential V c x n)) volume) :
    let P := fun x=>partition (potential V c x)
    let f := fun x n=>ENNReal.ofReal (exp (-potential V c x n)/P x)
    let η := (Kernel.const E (volume : Measure E)).withDensity f
    IsMarkovKernel η ∧ (∀ x,η x=gibbs (potential V c x)) ∧
    ((volume : Measure E).prod volume).withDensity
      (fun z=>ENNReal.ofReal (K*exp (-potential V c z.1 z.2))) =
      ((volume : Measure E).withDensity (fun x=>ENNReal.ofReal (K*P x))) ⊗ₘ η := by
  intro P f η
  have hW : Continuous (Function.uncurry (potential V c)) := by
    unfold Function.uncurry potential
    fun_prop
  have hW₀ (x : E) : Continuous (potential V c x) := by
    unfold potential
    fun_prop
  have hP : Measurable P :=
    hW.neg.rexp.measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hf : Measurable (Function.uncurry f) :=
    ENNReal.measurable_ofReal.comp (hW.neg.rexp.measurable.div (hP.comp measurable_fst))
  have hEta (x : E) : η x=gibbs (potential V c x) := by
    dsimp only [η]
    rw [Kernel.withDensity_apply _ hf,Kernel.const_apply]
    rfl
  let hMark : IsMarkovKernel η := ⟨fun x=>by
    rw [hEta x]
    exact gibbs_probability (hi x)⟩
  let _ : IsMarkovKernel η := hMark
  have hM : Measurable (fun x=>ENNReal.ofReal (K*P x)) :=
    ENNReal.measurable_ofReal.comp (hP.const_mul _)
  refine ⟨hMark,hEta,?_⟩
  have hc := Measure.withDensity_compProd_withDensity
    (μ:=(volume : Measure E)) (κ:=Kernel.const E (volume : Measure E)) hM hf
  rw [Measure.compProd_const] at hc
  rw [hc]
  apply withDensity_congr_ae
  filter_upwards with z
  change ENNReal.ofReal (K*exp (-potential V c z.1 z.2)) =
    ENNReal.ofReal (K*P z.1)*ENNReal.ofReal (exp (-potential V c z.1 z.2)/P z.1)
  have hPpos : 0<P z.1 := partition_pos (hW₀ z.1) (hi z.1)
  rw [← ENNReal.ofReal_mul (mul_nonneg hK hPpos.le)]
  congr 1
  field_simp [hPpos.ne']

#print axioms shear_density
#print axioms native_disintegration
end
end ColdStartV13.VisitTerminalShearReferenceLaw
