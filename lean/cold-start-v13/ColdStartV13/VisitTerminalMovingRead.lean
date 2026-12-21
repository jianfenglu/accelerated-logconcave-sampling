import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.Analysis.InnerProductSpace.Basic

namespace ColdStartV13.VisitTerminalMovingRead

open ContinuousLinearMap MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

variable {G E F : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The two normalized physical read directions make Λ e time-constant.
Thus the leading z cancels *inside the actual push-forward velocity*,
not only in an integrated test. -/
theorem projected_velocity (Λ : ℝ→E→L[ℝ]F) (e : ℝ→G→L[ℝ]E) (B : ℝ→E) {s : ℝ}
    (dΛ : E→L[ℝ]F) (de : G→L[ℝ]E) (z : G) (R U : E)
    (hΛ : HasDerivAt Λ dΛ s) (he : HasDerivAt e de s)
    (hB : HasDerivAt B (de z+R) s) (hread : B s=e s z+U)
    (hConst : ∀ t,Λ t (e t z)=Λ s (e s z)) :
    HasDerivAt (fun t=>Λ t (B t)) (dΛ U+Λ s R) s := by
  have hz := he.clm_apply (hasDerivAt_const s z)
  rw [map_zero,add_zero] at hz
  have hbase := hΛ.clm_apply hz
  have hzero : dΛ (e s z)+Λ s (de z)=0 := by
    have eq : (fun t=>Λ t (e t z))=(fun _=>Λ s (e s z)) := funext hConst
    rw [eq] at hbase
    exact hbase.unique (hasDerivAt_const s (Λ s (e s z)))
  have hactual := hΛ.clm_apply hB
  convert hactual using 1
  rw [hread,map_add,map_add,show dΛ (e s z)+dΛ U+(Λ s (de z)+Λ s R)=
    (dΛ (e s z)+Λ s (de z))+(dΛ U+Λ s R) by abel,hzero,zero_add]

section Position
variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Recover the actual leading term c w₀/β in the position velocity
by conditioning once on the same native (Y,N,O₀) observation. -/
theorem position_velocity (hm : m₀≤m) {b : ℝ} (hb : b≠0) (c : ℝ)
    (z q e w : Lp H 2 μ)
    (hw : w=b • (condExpL2 H ℝ hm (z+e) : Lp H 2 μ)) :
    (condExpL2 H ℝ hm (c • (z+q)) : Lp H 2 μ) =
      (c/b) • w+(condExpL2 H ℝ hm (c • (q-e)) : Lp H 2 μ) := by
  let P : Lp H 2 μ→L[ℝ]Lp H 2 μ :=
    (Submodule.subtypeL _).comp (condExpL2 H ℝ hm)
  change P (c • (z+q))=(c/b) • w+P (c • (q-e))
  change w=b • P (z+e) at hw
  rw [hw,smul_smul,div_mul_cancel₀ _ hb,←map_smul,←map_add]
  congr 1
  rw [←smul_add]
  congr 1
  abel
end Position

#print axioms projected_velocity
#print axioms position_velocity
end
end ColdStartV13.VisitTerminalMovingRead
