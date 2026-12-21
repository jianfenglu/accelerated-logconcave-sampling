import ColdStartV13.VisitReducedArrayGainGeometry
import ColdStartV13.VisitRawFullDensity

namespace ColdStartV13.VisitInitialSourceCoefficients
open Set Finset
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitOuterArithmetic
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped BigOperators
noncomputable section

theorem physical_native {n : ℕ} (a : Fin n→ℝ) (j : Fin n) {p : ℝ} (hp : 10≤p) :
    precisionGain p*observedColumn (spareCompletion a) (Fin.last n) (precisionGain p)
      j.castSucc=a j := by
  have hβ := (precisionGain_bounds hp).1.ne'
  have hj : j.castSucc≠Fin.last n := by
    intro h
    have hh := congrArg Fin.val h
    exact (Nat.ne_of_lt j.isLt) hh
  rw [observedColumn,scaledSpare,ite_eq_right hj,spareCompletion,Fin.snoc_castSucc]
  field_simp [hβ]

/-- The manuscript specifies ζ₀=1. Thus the tested correction is
multiplied by the original sampling length, not by its square or by
the separately normalized observed column entry. -/
theorem root_native (grid H nw : ℕ) (g₁ g₂ : ℝ) {p : ℝ} (hp : 10≤p)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ)
    (hζ : ζ ⟨0,by simp [paddedRows]⟩=1) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let a := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    let b := observedColumn (spareCompletion a) (Fin.last n) (precisionGain p)
    precisionGain p*b 0=sampleLength (1/16) g₁ g₂ := by
  intro n a b
  let j : Fin n := ⟨0,by simp [n,paddedRows]⟩
  have h0 : j.castSucc=(0:Fin (n+1)) := rfl
  rw [←h0]
  change precisionGain p*observedColumn (spareCompletion a) (Fin.last n)
      (precisionGain p) j.castSucc=_
  rw [physical_native a j hp]
  have hζ' : ζ j=1 := hζ
  change ζ j*paddedCoeff grid H nw g₁ g₂ j=_
  rw [hζ',one_mul]
  exact paddedCoeff_initial grid H nw g₁ g₂

theorem spare_native_positive (grid H nw : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    {p : ℝ} (hp : 10≤p) (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀ i,0≤ζ i) (hζ₁ : ∀ i,ζ i≤1) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let a := reduced (paddedCoeff grid H nw g₁ g₂) ζ
    0<observedColumn (spareCompletion a) (Fin.last n) (precisionGain p) (Fin.last n) := by
  intro n a
  obtain ⟨hβ,hβlo,_⟩ := precisionGain_bounds hp
  have hMass : ∑ i,(a i)^2≤1/128 :=
    (reduced_mass (paddedCoeff grid H nw g₁ g₂) ζ hζ₀ hζ₁).trans
      (paddedCoeff_mass grid H nw hg g₁ g₂)
  have hr : 0<(precisionGain p)^2-∑ i,(a i)^2 := by linarith
  have hrho : 0<1-∑ i,(a i)^2 := by linarith
  rw [observedColumn,scaledSpare,ite_eq_left rfl,
    reduced_enlarged_spare_gain_exact a hMass (precisionGain p)]
  have hlast : spareCompletion a (Fin.last n)=√(1-∑ i,(a i)^2) := by
    change Fin.snoc (n:=n) (α:=fun _ : Fin (n+1)=>ℝ) a (√(1-∑ i,(a i)^2)) (Fin.last n)=_
    exact Fin.snoc_last (α:=fun _ : Fin (n+1)=>ℝ) _ _
  rw [hlast]
  exact div_pos (mul_pos (div_pos (Real.sqrt_pos.mpr hr) (Real.sqrt_pos.mpr hrho))
    (Real.sqrt_pos.mpr hrho)) hβ

#print axioms physical_native
#print axioms root_native
#print axioms spare_native_positive
end
end ColdStartV13.VisitInitialSourceCoefficients
