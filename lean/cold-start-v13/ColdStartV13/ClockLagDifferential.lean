import ColdStartV13.ClockJacobi
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Differential form of manuscript Eq. (lag). The row adjoint
is evaluated on an output direction without choosing an orthonormal
basis: its divergence is the trace on the corresponding input field.
The potential of the actual input gradient is base potential minus its
relative score; that score need only be specified at this point. -/
namespace ColdStartV13.ClockLagDifferential
open Filter
open ColdStartV13.ClockJacobi
open scoped ContDiff Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]

def rowDivergence (N : E→E→L[ℝ] E) (x w : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ (fun y => N y w) x).toLinearMap

/-- The directional value of the rowwise adjoint of the transpose
of N under the genuine local input log score (dV−p). -/
def weightedAdjointPair (dV p : E→L[ℝ]ℝ) (N : E→E→L[ℝ] E) (x w : E) : ℝ :=
  dV (N x w) - p (N x w) - rowDivergence N x w

def defect (Φ : E→E) (V W : E→ℝ) (x : E) : ℝ :=
  W (Φ x) - V x - Real.log (fderiv ℝ Φ x).det

theorem exact_lag_differential {Φ : E→E} {V W : E→ℝ} {x : E}
    (hC : ContDiffAt ℝ 2 Φ x)
    (hInv : (fderiv ℝ Φ x).IsInvertible)
    (hPos : 0<(fderiv ℝ Φ x).det)
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W (Φ x)) :
    ∀ (p : E→L[ℝ]ℝ) (v : E),
      let w := fderiv ℝ Φ x v
      let N := fun y => Ring.inverse (fderiv ℝ Φ y)-1
      fderiv ℝ (defect Φ V W) x v =
        fderiv ℝ W (Φ x) w - fderiv ℝ V x w -
          weightedAdjointPair (fderiv ℝ V x) p N x w + p (w-v) := by
  intro p v w N
  obtain ⟨U,hU⟩ := hInv
  let e : (E→L[ℝ] E)ˣ := ⟨U,U.symm,by ext; simp,by ext; simp⟩
  have he : (e : E→L[ℝ] E)=fderiv ℝ Φ x := hU
  have hv : U.symm w = v := by
    change U.symm (fderiv ℝ Φ x v) = v
    rw [← hU]
    exact U.symm_apply_apply v
  have hn : N x w = v-w := by
    change Ring.inverse (fderiv ℝ Φ x) w-w = v-w
    rw [← he,Ring.inverse_unit]
    exact congrArg (·-w) hv
  let H := fderiv ℝ (fderiv ℝ Φ) x
  have hh := hC.isSymmSndFDerivAt (show minSmoothness ℝ 2 ≤ (2:ℕ∞ω) by simp)
  have hDΦ : DifferentiableAt ℝ Φ x := hC.differentiableAt (by norm_num)
  have hD : HasFDerivAt (fderiv ℝ Φ) H x :=
    ((hC.fderiv_right (show (1:ℕ∞ω)+1 ≤ 2 by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hL := logDet_fderiv_apply hD U hU.symm hPos v
  let M := fun y => Ring.inverse (fderiv ℝ Φ y)
  let ev := ContinuousLinearMap.apply ℝ E w
  have hI := hasFDerivAt_ringInverse (𝕜:=ℝ) e
  rw [he] at hI
  have hM := hI.comp x hD
  have hDN :
      fderiv ℝ (fun y => N y w) x = -(U.symm : E→L[ℝ] E).comp (H v) := by
    have hd := ((ev.hasFDerivAt.comp x hM).sub (hasFDerivAt_const (x:=x) w)).fderiv
    change fderiv ℝ (ev ∘ Ring.inverse ∘ fderiv ℝ Φ - fun _ => w) x = _
    rw [hd]
    ext b
    simp only [sub_zero,ContinuousLinearMap.comp_apply,ev,ContinuousLinearMap.apply_apply,
      neg_apply,ContinuousLinearMap.mulLeftRight_apply]
    change -(U.symm ((H b) (U.symm w))) = -(U.symm ((H v) b))
    rw [hv,hh b v]
  have hdiv : rowDivergence N x w = -LinearMap.trace ℝ E
      (((U.symm : E→L[ℝ] E).comp (H v)).toLinearMap) := by
    rw [rowDivergence,hDN]
    exact map_neg _ _
  let Lg := fun z => Real.log (fderiv ℝ Φ z).det
  have hLogD : DifferentiableAt ℝ Lg x := by
    change DifferentiableAt ℝ (Real.log ∘ (fun A : E→L[ℝ] E => A.det) ∘ fderiv ℝ Φ) x
    exact (Real.differentiableAt_log hPos.ne').comp x ((det_differentiable _).comp x hD.differentiableAt)
  change fderiv ℝ ((W ∘ Φ) - V - Lg) x v = _
  rw [fderiv_sub ((hW.comp x hDΦ).sub hV) hLogD, fderiv_sub (hW.comp x hDΦ) hV, fderiv_comp x hW hDΦ]
  simp only [sub_apply,ContinuousLinearMap.comp_apply,← show w = fderiv ℝ Φ x v from rfl]
  change fderiv ℝ W (Φ x) w - fderiv ℝ V x v - fderiv ℝ (fun z => Real.log (fderiv ℝ Φ z).det) x v = _
  rw [hL,weightedAdjointPair,hn,hdiv]
  simp only [map_sub]
  ring

end
end ColdStartV13.ClockLagDifferential
