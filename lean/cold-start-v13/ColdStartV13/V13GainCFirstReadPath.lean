import ColdStartV13.V13GainCPathAnalytic
import ColdStartV13.ImplicitRowKernelBlocks
import ColdStartV13.RegSpacePathForces
import ColdStartV13.V13GainCPadding

/-!
# The C force Jacobian and its first external derivative are
continuous in path time for the same actual scheduled witness.

This uses a real path-space analytic posterior force; no
operator-norm continuity of an unrestricted evaluation family
and no separate row measurability hypothesis are needed.
-/
namespace ColdStartV13.V13GainCFirstReadPath

open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.RegSpacePathForces ColdStartV13.ImplicitRowVolterra
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowKernelBlocks
open ColdStartV13.V13GainCPadding ColdStartV13.V13GainCPathAnalytic
open scoped ContDiff

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def actualPaddedQ (F : V ι→ℝ) (w : C(UnitInterval,ℝ))
    (Y : X (ι:=ι)→C(UnitInterval,V ι)) (s : ℝ) (y : X (ι:=ι)) : X (ι:=ι) :=
  inj (posteriorForce F (extend w s) (extend (Y y) s))

/-- Positive-width actual continuum Q gives both time continuity
statements, after the source's exact padding. -/
theorem actualPaddedQ_path_regular (F : V ι→ℝ) {a : NNReal} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ univ F)
    (hL : LipschitzWith a (fderiv ℝ F)) (hZ : Integrable (fun z=>Real.exp (-F z)) volume)
    (w : C(UnitInterval,ℝ)) (hw : ∀ t,0<w t) {R : NNReal} (hR : 0<R)
    (hRw : ∀ t,2*(R:ℝ)≤w t)
    (Y : X (ι:=ι)→C(UnitInterval,V ι)) (hY : ContDiff ℝ ω Y) :
    (∀ s,ContDiff ℝ ω (actualPaddedQ F w Y s)) ∧
    (∀ y,Continuous (fun s : ℝ=>fderiv ℝ (actualPaddedQ F w Y s) y)) ∧
    (∀ y,Continuous (fun s : ℝ=>fderiv ℝ (fderiv ℝ (actualPaddedQ F w Y s)) y)) := by
  let Q := mapPath (inj (ι:=ι)) ∘ pathForce F hZ w hw ∘ Y
  have hP : ContDiff ℝ ω (pathForce F hZ w hw) :=
    contDiff_iff_contDiffAt.mpr (fun y=>(pathForce_analytic F ha hF hcv hL hZ w hw hR hRw y).contDiffAt)
  have hQ : ContDiff ℝ ω Q := (mapPath (inj (ι:=ι))).contDiff.comp (hP.comp hY)
  have he (s : ℝ) : (fun y=>extend (Q y) s) = actualPaddedQ F w Y s := rfl
  refine ⟨fun s=>?_,fun y=>?_,fun y=>?_⟩
  · rw [← he s]
    change ContDiff ℝ ω ((evaluation (F:=X (ι:=ι)) s) ∘ Q)
    exact (evaluation (F:=X (ι:=ι)) s).contDiff.comp hQ
  · simpa only [he] using evaluation_first_continuous Q (hQ.differentiable (by simp)) y
  · simpa only [he] using evaluation_second_continuous Q hQ y

end
end ColdStartV13.V13GainCFirstReadPath
