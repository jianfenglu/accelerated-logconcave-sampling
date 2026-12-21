import ColdStartV13.ImplicitRowVolterra
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Exact all-order derivative of the compact-path prefix read.
No differentiation under an unverified dominating integral is needed:
the prefix operator and each sample evaluation are bounded linear maps. -/

open Set MeasureTheory
open scoped ContDiff

namespace ColdStartV13.GainAxisIntegratedJets
open ColdStartV13.ImplicitRowVolterra

noncomputable section

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem iteratedFDeriv_prefixIntegral (Q : X→C(UnitInterval,E)) (hQ : ContDiff ℝ ω Q)
    (A : ℝ→ℝ) (hA : IntegrableOn A (Icc 0 1) volume)
    (t : UnitInterval) (n : ℕ) (x : X) (z : Fin n→X) :
    iteratedFDeriv ℝ n (fun y => ∫ s in Icc 0 (t:ℝ), A s • extend (Q y) s) x z =
      ∫ s in Icc 0 (t:ℝ), A s •
        iteratedFDeriv ℝ n (fun y => extend (Q y) s) x z := by
  let L := (ContinuousMap.evalCLM ℝ t).comp (prefixCLM A hA (E:=E))
  have hL : (fun y => ∫ s in Icc 0 (t:ℝ), A s • extend (Q y) s) = L ∘ Q := by
    funext y
    exact (prefixCLM_apply A hA (Q y) t).symm
  have hQn : ContDiff ℝ (n:WithTop ℕ∞) Q := hQ.of_le (by simp)
  rw [hL,L.iteratedFDeriv_comp_left (hQn.contDiffAt (x:=x)) le_rfl]
  have hE (s : ℝ) :
      iteratedFDeriv ℝ n (fun y => extend (Q y) s) x z =
        extend (iteratedFDeriv ℝ n Q x z) s := by
    let Ev : C(UnitInterval,E)→L[ℝ]E := ContinuousMap.evalCLM ℝ (projIcc (0:ℝ) 1 zero_le_one s)
    change iteratedFDeriv ℝ n (Ev ∘ Q) x z = _
    rw [Ev.iteratedFDeriv_comp_left (hQn.contDiffAt (x:=x)) le_rfl]
    rfl
  simp_rw [hE]
  exact prefixCLM_apply A hA (iteratedFDeriv ℝ n Q x z) t

/-- Rotation-free terminal scalar gain derivative. This directly
produces the second and third terminal-A derivatives used in DM
and in the tested clock energy. -/
theorem iteratedFDeriv_axis_end (Aend W : X→E) (Q : X→C(UnitInterval,E))
    (hQ : ContDiff ℝ ω Q) (r s : ℝ)
    (hEq : ∀ y, Aend y-W y=(-r*s) • ∫ u in Icc (0:ℝ) 1, extend (Q y) u)
    (n : ℕ) (x : X) (z : Fin n→X) :
    iteratedFDeriv ℝ n (fun y => Aend y-W y) x z =
      (-r*s) • ∫ u in Icc (0:ℝ) 1, iteratedFDeriv ℝ n (fun y => extend (Q y) u) x z := by
  let t : UnitInterval := ⟨1,by norm_num⟩
  have hA : IntegrableOn (fun _ : ℝ => -r*s) (Icc 0 1) volume := integrableOn_const (hs:=by simp [Real.volume_Icc])
  have hTerminal : (fun y => Aend y-W y) =
      fun y => ∫ u in Icc 0 (t:ℝ), (-r*s) • extend (Q y) u := by
    funext y
    rw [hEq,integral_smul]
  rw [hTerminal,iteratedFDeriv_prefixIntegral Q hQ _ hA t,integral_smul]

end
end ColdStartV13.GainAxisIntegratedJets
