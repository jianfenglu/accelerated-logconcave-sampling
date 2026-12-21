import ColdStartV13.VisitCoefficientLocalPiolaLift
import ColdStartV13.VisitStackAuxiliaryWeightedN
import ColdStartV13.VisitFreshActualPairChart

namespace ColdStartV13.VisitStackAuxiliaryNativePiola
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitFreshPiola ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.VisitScheduledPhysicalScore ColdStartV13.VisitScoreBlockCoordinates
open ColdStartV13.VisitCoefficientPairPiola ColdStartV13.VisitCoefficientLocalPiolaLift
open ColdStartV13.VisitCoefficientLocalZeroFibre
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshLocalRows
open ColdStartV13.VisitStackAuxiliaryWeightedN
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Option Bool×Fin d)
local notation "Y" => X×(X×X)

/-- Exact original arbitrary signed/cube counterpart of the clock
specific Piola readout. The same selected fitted chart determines both
the pair score and the inverse field, with no law comparison. -/
theorem tape (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (u : Times)
    (θ : X→(X×X)≃ᵐ(X×X)) (hθ : ∀ x z,θ x z=z+correction C.frame hr hr1 u x z)
    (k : Option Bool×Fin d) (x : X) (z : X×X) :
    let P := fittedRows C.frame hr hr1 0 (pairWeights C.p r C.q C.L u)
    let ψ := fun y : Y=>θ y.1 y.2
    VisitCoefficientPairPiola.tape (physicalN none r P) k r x z=
      (lift ψ (x,z) (direction r (basisDir k))).2-(direction r (basisDir k)).2 := by
  intro P ψ
  have hA : 90≤C.A := by have := C.hA; omega
  obtain ⟨θ',hθ',_,hdθ,hjet⟩ := VisitFreshActualPairChart.actual_pair_chart hA C.k16 rfl C.cut C.hk
    hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode u
  have ht : θ'=θ := by
    funext w
    apply MeasurableEquiv.ext
    funext a
    exact (hθ' w a).trans (hθ w a).symm
  subst θ'
  have hψ : Differentiable ℝ ψ := hdθ.differentiable (by simp)
  have hj (a : Y) : (jac ψ a).det≠0 := by
    rw [jac_eq_fibre ψ hψ a]
    exact (hjet a).2.1.ne'
  obtain ⟨e,he,hd,hd'⟩ := (physical_score hA C.k16 rfl C.cut C.hk hr hr1 C.hU C.hsc C.hlip
    C.x₀ C.hmode (0:X) u (0:W)).1
  have heP (w : W) : e w=w+P w := he w
  have hP : Differentiable ℝ P := by
    have hdiff : P=⇑e-id := by
      funext w
      change P w=e w-w
      rw [heP]
      abel
    rw [hdiff]
    exact (hd.differentiable (by simp)).sub differentiable_id
  have hs (a : Y) : scaled r a=threeBlock (r⁻¹ • a.1,a.2) := rfl
  have hfit (a : Y) :
      P (scaled r a)=includeBlock (some false) (correction C.frame hr hr1 u a.1 a.2).1+
        includeBlock (some true) (correction C.frame hr hr1 u a.1 a.2).2 := by
    simp only [P,fit_eq,hs,threeBlock_none,threeBlock_W,threeBlock_G,smul_smul,
      mul_inv_cancel₀ hr.ne',one_smul,zero_add]
  have hchart (a : Y) : e (scaled r a)=scaled r (a.1,ψ a) := by
    let b := correction C.frame hr hr1 u a.1 a.2
    have hb : ψ a=a.2+b := hθ a.1 a.2
    rw [heP,hfit,hb]
    change (includeBlock none (r⁻¹ • a.1)+includeBlock (some false) a.2.1+
        includeBlock (some true) a.2.2)+
      (includeBlock (some false) b.1+includeBlock (some true) b.2)=
      includeBlock none (r⁻¹ • a.1)+includeBlock (some false) (a.2.1+b.1)+
        includeBlock (some true) (a.2.2+b.2)
    rw [map_add,map_add]
    abel
  have hn := VisitCoefficientLocalPiolaLift.actual P hP e heP (hd.differentiable (by simp))
    (hd'.differentiable (by simp)) ψ hψ hj hr hchart (x,z) k
  show R d (VisitCoefficientZeroAdjoint.phi (physicalN none r P) k
    (VisitCoefficientLocalZeroFibre.Y0 r x z.1 z.2))=_
  rw [show VisitCoefficientLocalZeroFibre.Y0 r x z.1 z.2=scaled r (x,z) from by
    simp [VisitCoefficientLocalZeroFibre.Y0,VisitCoefficientLocalZeroFibre.slots,scaled,threeBlock,add_assoc]]
  exact hn
end
end ColdStartV13.VisitStackAuxiliaryNativePiola
#print axioms ColdStartV13.VisitStackAuxiliaryNativePiola.tape
