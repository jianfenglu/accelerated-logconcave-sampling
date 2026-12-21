import ColdStartV13.VisitGeneralMixedNormalize
namespace ColdStartV13.VisitGeneralSideNormalize
open Real ColdStartV13.VisitGeneralMixedNormalize ColdStartV13.VisitGeneralSelectedBudget ColdStartV13.VisitSpectralTailDecay
noncomputable section
theorem normalize_side {C L σ η v P U W ε : ℝ} (hε : 0≤ε)
    (hL : 1≤L) (hσ : 0<σ) (hη : 0<η) (hv : 0≤v) (hvL : v≤100*L+13)
    (hU : 0≤U) (hW : 0≤W) :
    let M := cap L σ η
    let A := v^2/(2*σ)
    let D := (1+2*σ)*v^2/σ
    let B := (threshold (C+8) (L+M) M)^2+2
    let R := 10+v/(2*η)
    √P*√(100*(D*(W+A*U)+B*U+8*ε))+
      (1+4*R+A)*√P*√U+(√A*√U+√W)*(√A*√P) ≤
      price C L σ η*√P*√(U+W+ε) := by
  intro M A D B R
  obtain ⟨hM,hR2,hAb⟩ := cap_bounds hL hσ hη hv hvL
  have hA : 0≤A := by dsimp [A]; positivity
  have hD : 0≤D := by dsimp [D]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have hR : 0≤R := by dsimp [R]; positivity
  have hDb : D≤8*(1+2*σ)*M^2 := by
    change (1+2*σ)*v^2/σ≤_
    have he : (1+2*σ)*v^2/σ=(2*(1+2*σ))*(v^2/(2*σ)) := by ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left hAb (by positivity)).trans_eq (by ring)
  have hRb : R≤2*M := by
    have he : R=10+(v/η)/2 := by dsimp [R]; ring
    rw [he]
    change 10+v/η/2≤2*cap L σ η
    linarith only [hR2,hM]
  let A' := 4*M^2
  let D' := 8*(1+2*σ)*M^2
  have hAA : A≤A' := hAb
  have hDD : D≤D' := hDb
  have hLower : (1+D)*(1+A+B+8) ≤ (1+D')*(1+A'+B+8) := by
    exact mul_le_mul (add_le_add (le_refl 1) hDD) (by linarith only [hAA])
      (by positivity) (by dsimp [D']; positivity)
  have hMono : priceCore A D B R≤priceCore A' D' B (2*M) := by
    unfold priceCore
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hLower (by norm_num : (0:ℝ)≤100))
      (by linarith only [hRb,hAA])) (by linarith only [hAA])
  have h := normalize_prices (P:=P) hA hD hB hR hU hW hε
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMono
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
end
end ColdStartV13.VisitGeneralSideNormalize
#print axioms ColdStartV13.VisitGeneralSideNormalize.normalize_side
