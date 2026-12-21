import ColdStartV13.ImplicitRowVolterra
import ColdStartV13.V13GainCFirstCalculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Spatial derivatives of the same true force-path input

An evaluation at a frozen path parameter commutes with the first
two Fréchet derivatives of the true Banach-valued path. In path
time, continuity is proved by finite-dimensional CLM application,
not by false continuity of the unrestricted evaluation map.
-/
namespace ColdStartV13.V13GainCPathAnalytic

open Set ContinuousLinearMap
open ColdStartV13.ImplicitRowVolterra
open ColdStartV13.GaussianSobolev
open ColdStartV13.V13GainCFirstCalculus
open scoped ContDiff Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def evaluation (s : ℝ) : C(UnitInterval,F)→L[ℝ]F :=
  ContinuousMap.evalCLM ℝ (projIcc (0:ℝ) 1 zero_le_one s)

omit [FiniteDimensional ℝ E] in
theorem evaluation_fderiv (Y : E→C(UnitInterval,F)) (hY : Differentiable ℝ Y) (s : ℝ) (x : E) :
    fderiv ℝ (fun y=>extend (Y y) s) x=(evaluation s).comp (fderiv ℝ Y x) :=
  ((evaluation (F:=F) s).hasFDerivAt.comp x (hY x).hasFDerivAt).fderiv

omit [FiniteDimensional ℝ E] in
theorem evaluation_second (Y : E→C(UnitInterval,F)) (hY : ContDiff ℝ ω Y) (s : ℝ)
    (x v w : E) :
    fderiv ℝ (fderiv ℝ (fun y=>extend (Y y) s)) x v w =
      extend ((fderiv ℝ (fderiv ℝ Y) x v) w) s := by
  let L := compL ℝ E (C(UnitInterval,F)) F (evaluation s)
  have hD : Differentiable ℝ (fderiv ℝ Y) :=
    (hY.fderiv_right (m:=ω) (by simp)).differentiable (by simp)
  have hE : fderiv ℝ (fun y=>extend (Y y) s) = L ∘ fderiv ℝ Y := by
    funext y
    exact evaluation_fderiv Y (hY.differentiable (by simp)) s y
  rw [hE,(L.hasFDerivAt.comp x (hD x).hasFDerivAt).fderiv]
  rfl

theorem evaluation_first_continuous (Y : E→C(UnitInterval,F)) (hY : Differentiable ℝ Y) (x : E) :
    Continuous (fun s : ℝ=>fderiv ℝ (fun y=>extend (Y y) s) x) := by
  apply continuous_clm_apply.mpr
  intro v
  simp only [evaluation_fderiv Y hY,comp_apply]
  exact (extend ((fderiv ℝ Y x) v)).continuous

theorem evaluation_second_continuous (Y : E→C(UnitInterval,F)) (hY : ContDiff ℝ ω Y)
    (x : E) :
    Continuous (fun s : ℝ=>fderiv ℝ (fderiv ℝ (fun y=>extend (Y y) s)) x) := by
  apply continuous_clm_apply.mpr
  intro v
  apply continuous_clm_apply.mpr
  intro w
  simp only [evaluation_second Y hY]
  exact (extend ((fderiv ℝ (fderiv ℝ Y) x v) w)).continuous

end
end ColdStartV13.V13GainCPathAnalytic
