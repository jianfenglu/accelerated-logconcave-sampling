import ColdStartV13.VisitArrayConditioning
import Mathlib.MeasureTheory.Constructions.Pi

/-! Exact physical row reassociation: freeze every input except the two
rows W,G of a selected node. Its retained readout is affine on G when
the W coefficient is zero, as in the manuscript. -/
namespace ColdStartV13.WarmBlockReassociate
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning WithLp
open scoped ENNReal ProbabilityTheory
noncomputable section

variable {m d : ℕ}
abbrev E (d : ℕ) := Space d

def splitRows (iG : Fin (m+2)) (iW : Fin (m+1)) :
    (Fin (m+2)→E d) ≃ᵐ (Fin m→E d)×(E d×E d) :=
  let eG := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+2) => E d) iG
  let eW := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => E d) iW
  eG.trans ((MeasurableEquiv.refl _).prodCongr eW) |>.trans MeasurableEquiv.prodAssoc.symm
    |>.trans MeasurableEquiv.prodComm |>.trans ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm)

theorem splitRows_applyW (a : Fin (m+2)→E d) (iG : Fin (m+2)) (iW : Fin (m+1)) :
    (splitRows iG iW a).2.1 = a (iG.succAbove iW) := rfl
theorem splitRows_applyG (a : Fin (m+2)→E d) (iG : Fin (m+2)) (iW : Fin (m+1)) :
    (splitRows iG iW a).2.2 = a iG := rfl
theorem splitRows_applyOther (a : Fin (m+2)→E d) (iG : Fin (m+2)) (iW : Fin (m+1)) (j : Fin m) :
    (splitRows iG iW a).1 j = a (iG.succAbove (iW.succAbove j)) := rfl

def prefixRead (k : Fin (m+2)→ℝ) (iG : Fin (m+2)) (iW : Fin (m+1)) (a : Fin m→E d) : E d :=
  ∑ j, k (iG.succAbove (iW.succAbove j)) • a j

theorem retained_read_split (k : Fin (m+2)→ℝ) (iG : Fin (m+2)) (iW : Fin (m+1))
    (a : Fin (m+2)→E d) (hW : k (iG.succAbove iW)=0) :
    (lift k).adjoint (toLp 2 (fun ij : Fin (m+2)×Fin d => a ij.1 ij.2)) =
      prefixRead k iG iW (splitRows iG iW a).1+(k iG) • (splitRows iG iW a).2.2 := by
  classical
  have he : (lift k).adjoint (toLp 2 (fun ij : Fin (m+2)×Fin d => a ij.1 ij.2)) = ∑ j, k j • a j := by
    ext l
    rw [adjoint_apply_coord]
    simp only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul]
  rw [he,Fin.sum_univ_succAbove _ iG,Fin.sum_univ_succAbove _ iW]
  simp only [hW,zero_smul,zero_add,prefixRead,splitRows_applyOther,splitRows_applyG]
  exact add_comm _ _

theorem splitRows_standard (iG : Fin (m+2)) (iW : Fin (m+1)) :
    MeasurePreserving (splitRows (d:=d) iG iW)
      (Measure.pi (fun _ : Fin (m+2) => stdGaussian (E d)))
      ((Measure.pi (fun _ : Fin m => stdGaussian (E d))).prod ((stdGaussian (E d)).prod (stdGaussian (E d)))) := by
  let γ := stdGaussian (E d)
  let ρ := Measure.pi (fun _ : Fin m => γ)
  let W := Measure.pi (fun _ : Fin (m+1) => γ)
  have hG := measurePreserving_piFinSuccAbove (fun _ : Fin (m+2) => γ) iG
  have hW := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => γ) iW
  have h₂ := (measurePreserving_prodAssoc γ γ ρ).symm MeasurableEquiv.prodAssoc
  have h₃ := Measure.measurePreserving_swap (μ:=γ.prod γ) (ν:=ρ)
  have h₄ := (MeasurePreserving.id ρ).prod (Measure.measurePreserving_swap (μ:=γ) (ν:=γ))
  exact h₄.comp (h₃.comp (h₂.comp (((MeasurePreserving.id γ).prod hW).comp hG)))

end
end ColdStartV13.WarmBlockReassociate
