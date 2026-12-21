import ColdStartV13.VisitStackMixedBlockJet
import ColdStartV13.VisitStackFlatRows
import ColdStartV13.VisitStackRowEnergyGlue

namespace ColdStartV13.VisitStackBlockEnergySplit
open ContinuousLinearMap Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitStackArrayRows ColdStartV13.VisitStackFlatRows
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackMixedCorrection ColdStartV13.VisitStackMixedBlockJet
open scoped ContDiff
noncomputable section
variable {d n : ℕ}
local notation "E" => V (Fin d)

theorem flatten_pair (v : Array E n) (w : E×E) :
    ‖(flatten (d:=d) (n:=n+1)) (v,w)‖^2 =
      ‖flatten (d:=d) v‖^2+‖w.1‖^2+‖w.2‖^2 := by
  let z : Array E (n+1) := (v,w)
  change ‖(flatten (d:=d)) z‖^2= _
  rw [flatten_energy (d:=d) z,flatten_energy (d:=d) v]
  change (∑ j : Idx n⊕Bool,‖read (n:=n+1) j z‖^2)=_
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  change (∑ i : Idx n,‖read i v‖^2)+(‖w.2‖^2+‖w.1‖^2)=_
  ring

/-- Global tested energy is the sum of actual first-derivative row
energies. Keeping the flattened Hilbert norm avoids the spurious
square of the ambient number of joint Gaussian directions. -/
theorem first_energy (R : Radii n) (P : Program E n) {r a b : ℝ} (hr : 0<r)
    {f : E×(E×E)→E×E} (hP : smooth 1 P) (hf : ContDiff ℝ 1 f)
    (z w : Reads E (n+1)) :
    ‖flatten (d:=d) (fderiv ℝ (primitive (R.append r hr) (.block P a b f)) z w)‖^2 =
      ‖flatten (d:=d) (fderiv ℝ (primitive R P) z.1 w.1)‖^2+
      ‖(fderiv ℝ (leaf r f) z.2 w.2).1‖^2+
      ‖(fderiv ℝ (leaf r f) z.2 w.2).2‖^2 := by
  rw [first_pair R P hr hP hf,flatten_pair]

set_option maxHeartbeats 650000 in
/-- Radius-weighted derivative energy splits by the exact physical
output radii while the tested vector uses the same original
chronological motion in each block. -/
theorem derivative_energy (R : Radii n) (P : Program E n) {r a b : ℝ} (hr : 0<r)
    {f : E×(E×E)→E×E} (hP : smooth 2 P) (hf : ContDiff ℝ 2 f)
    {X I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [Fintype I]
    (e : OrthonormalBasis I ℝ X) (ψ : X→Reads E (n+1)) (x : X)
    (hd : DifferentiableAt ℝ ψ x) (w : Reads E (n+1)) :
    let D := fderiv ℝ (fun y=>fderiv ℝ (primitive (R.append r hr) (.block P a b f)) (ψ y) w) x
    let D₀ := fderiv ℝ (fun y=>fderiv ℝ (primitive R P) (ψ y).1 w.1) x
    let D₁ := fderiv ℝ (fun y=>fderiv ℝ (leaf r f) (ψ y).2 w.2) x
    let L₁ := ContinuousLinearMap.fst ℝ E E
    let L₂ := ContinuousLinearMap.snd ℝ E E
    hsSq e ((flatten (d:=d)).comp ((forward (R.append r hr)).comp D)) =
      hsSq e ((flatten (d:=d)).comp ((forward R).comp D₀))+
      hsSq e (r • (L₁.comp D₁))+hsSq e (r • (L₂.comp D₁)) := by
  intro D D₀ D₁ L₁ L₂
  have hEq : D=D₀.prod D₁ := probed_pair R P hr hP hf ψ x hd w
  rw [hEq]
  unfold hsSq
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let y : Array E (n+1) := (forward R (D₀ (e j)),r • D₁ (e j))
  change ‖flatten (d:=d) y‖^2 =
    ‖flatten (d:=d) (forward R (D₀ (e j)))‖^2+‖r • (D₁ (e j)).1‖^2+‖r • (D₁ (e j)).2‖^2
  exact flatten_pair _ _

#print axioms first_energy
#print axioms derivative_energy
end
end ColdStartV13.VisitStackBlockEnergySplit
