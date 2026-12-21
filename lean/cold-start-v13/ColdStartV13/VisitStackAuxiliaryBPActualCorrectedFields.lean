import ColdStartV13.VisitStackAuxiliaryBPObservedMarks
import ColdStartV13.VisitTerminalRoughBPFisher

namespace ColdStartV13.VisitStackAuxiliaryBPActualCorrectedFields
open ContinuousLinearMap InnerProductSpace MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalActualUpperLaw (Block unpack equiv)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitAmbientGainPDE (mid)
open ColdStartV13.VisitActualNativeMomentumEnergy (rawRead)
open ColdStartV13.VisitTerminalRoughBPFisher (decode)
open ColdStartV13.VisitTerminalRoughSelectedFisher (score)
open ColdStartV13.VisitStackAuxiliaryBPObservedMarks (U F0 U_continuous F0_continuous)
open scoped Gradient ContDiff RealInnerProductSpace
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (n+1) d
local notation "T" => State d (n+1)
local notation "B" => Block d n

def old (C : T≃T) (b : Fin (n+1)→ℝ) (k : Joint X→ℝ) (J₀ : X→ℝ) : B→X :=
  score k J₀ ∘ decode b C

def delta (C : T≃T) (b : Fin (n+1)→ℝ) (k : Joint X→ℝ)
    (g : T→ℝ) (J₀ J₁ : X→ℝ) : B→X :=
  U (g ∘ unpack) J₁-old C b k J₀

def err (g : T→ℝ) (J₁ : X→ℝ) (η : Fin n→ℝ) (R t : ℝ) (i : Fin n) : B→X :=
  F0 (g ∘ unpack) η R+(t*η i) • U (g ∘ unpack) J₁

/-- The native corrected fields are globally chosen as continuous
physical differences, so their measurability requires no selection of
the covector decomposition on conditional fibres. -/
theorem actual (C : T≃T) (hC : Continuous C.symm) (b : Fin (n+1)→ℝ)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z)
    (g : T→ℝ) (hg : ContDiff ℝ 2 g) (hgP : ∀z,0<g z)
    (J₀ J₁ : X→ℝ) (hJ₀ : ContDiff ℝ 2 J₀) (hJ₁ : ContDiff ℝ 2 J₁)
    (η : Fin n→ℝ) (R t : ℝ) (i : Fin n) :
    Continuous (old C b k J₀) ∧ Continuous (delta C b k g J₀ J₁) ∧
      Continuous (err g J₁ η R t i) := by
  let P := ContinuousLinearMap.inl ℝ X X
  let Q := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  have hm : ContDiff ℝ 2 (mid k) := ((hk.log (fun x=>(hkP x).ne')).comp Q.contDiff)
  have hc₀ : Continuous (fun z : X×X=>(toDual ℝ X).symm ((fderiv ℝ (mid k) z).comp P)) :=
    (toDual ℝ X).symm.continuous.comp
      ((((ContinuousLinearMap.compL ℝ X (X×X) ℝ).flip P).continuous).comp
        (hm.continuous_fderiv (by norm_num)))
  have hc₁ : Continuous (gradient J₀) :=
    (toDual ℝ X).symm.continuous.comp (hJ₀.continuous_fderiv (by norm_num))
  have hOld : Continuous (score k J₀) :=
    (hc₀.sub continuous_fst).add (hc₁.comp continuous_fst)
  have hR : Continuous (rawRead (d:=d) b) :=
    continuous_fst.prodMk ((lift b).adjoint.continuous.comp continuous_snd)
  have hDec : Continuous (decode b C) := hR.comp (hC.comp (equiv d n).symm.continuous)
  have ho : Continuous (old C b k J₀) := hOld.comp hDec
  have hQ := hg.comp (equiv d n).symm.contDiff
  have hu := U_continuous (g ∘ unpack) hQ (fun z=>hgP _) J₁ hJ₁
  have he := F0_continuous (g ∘ unpack) hQ (fun z=>hgP _) η R
  have hsmul : Continuous (fun z : B=>(t*η i) • U (g ∘ unpack) J₁ z) :=
    hu.const_smul (t*η i)
  have hErr : Continuous (fun z : B=>F0 (g ∘ unpack) η R z+
      (t*η i) • U (g ∘ unpack) J₁ z) := he.add hsmul
  exact ⟨ho,hu.sub ho,hErr⟩

end
end ColdStartV13.VisitStackAuxiliaryBPActualCorrectedFields
#print axioms ColdStartV13.VisitStackAuxiliaryBPActualCorrectedFields.actual
