import ColdStartV13.VisitGeneralSelectedBudget

namespace ColdStartV13.VisitGeneralMixedNormalize
open Real
open ColdStartV13.VisitGeneralSelectedBudget
open ColdStartV13.VisitSpectralTailDecay (threshold)
noncomputable section

/-- The absolute coefficient in the one-observation bound. Every symbol
here is an actual local price; in particular the raw mark and weighted
momentum score errors have not been redefined. -/
def priceCore (A D B R : ℝ) : ℝ :=
  100*((1+D)*(1+A+B+8))+(1+4*R+A)+(1+2*A)

/-- Combine hard position-adjoint, hard correction, and easy projected
terms with the original additive ε₀⁴ regularizer. -/
theorem normalize_prices {A D B R P U W ε : ℝ}
    (hA : 0≤A) (hD : 0≤D) (hB : 0≤B) (hR : 0≤R)
    (hU : 0≤U) (hW : 0≤W) (hε : 0≤ε) :
    √P*√(100*(D*(W+A*U)+B*U+8*ε))+
      (1+4*R+A)*√P*√U+
      (√A*√U+√W)*(√A*√P) ≤
      priceCore A D B R*√P*√(U+W+ε) := by
  let S := U+W+ε
  let Q := 100*((1+D)*(1+A+B+8))
  have hS : 0≤S := by dsimp [S]; positivity
  have hUS : U≤S := by dsimp [S]; linarith
  have hWS : W≤S := by dsimp [S]; linarith
  have hES : ε≤S := by dsimp [S]; linarith
  have hQ : 1≤Q := by
    dsimp [Q]
    have h1 : 1≤1+D := by linarith
    have h2 : 1≤1+A+B+8 := by linarith
    exact (by norm_num : (1:ℝ)≤100*1).trans (mul_le_mul_of_nonneg_left
      (one_le_mul_of_one_le_of_one_le h1 h2) (by norm_num : (0:ℝ)≤100))
  have hCost : 100*(D*(W+A*U)+B*U+8*ε) ≤ Q*S := by
    have hBound : W+A*U≤(1+A)*S := by
      rw [add_mul,one_mul]
      exact add_le_add hWS (mul_le_mul_of_nonneg_left hUS hA)
    have h₁ : D*((1+A)*S)+B*S+8*S≤(1+D)*(1+A+B+8)*S := by
      have htemp : 0≤(1+A+D*B+8*D)*S := by positivity
      linarith only [htemp]
    have hbnd := mul_le_mul_of_nonneg_left
      ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left hBound hD)
        (mul_le_mul_of_nonneg_left hUS hB)) (mul_le_mul_of_nonneg_left hES (by norm_num : (0:ℝ)≤8))).trans h₁)
      (by norm_num : (0:ℝ)≤100)
    exact hbnd.trans_eq (by dsimp [Q]; ring)
  have hQsqrt : √Q≤Q := by
    exact (Real.sqrt_le_iff).mpr ⟨by linarith,by nlinarith only [mul_nonneg (show 0≤Q by linarith) (show 0≤Q-1 by linarith)]⟩
  have hHard : √P*√(100*(D*(W+A*U)+B*U+8*ε))≤Q*√P*√S := by
    have h := Real.sqrt_le_sqrt hCost
    rw [Real.sqrt_mul (by linarith : 0≤Q)] at h
    have hg := h.trans (mul_le_mul_of_nonneg_right hQsqrt (Real.sqrt_nonneg _))
    exact (mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hCorr : (1+4*R+A)*√P*√U≤(1+4*R+A)*√P*√S :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hUS) (by positivity)
  have hAsqrt : √A≤1+A := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [sq_nonneg A,hA]
  have hEasy : (√A*√U+√W)*(√A*√P)≤(1+2*A)*√P*√S := by
    have hU' := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hUS) (Real.sqrt_nonneg A)
    have hW' := Real.sqrt_le_sqrt hWS
    calc
      _ ≤ (√A*√S+√S)*(√A*√P) := mul_le_mul_of_nonneg_right (add_le_add hU' hW') (by positivity)
      _ = (A+√A)*√P*√S := by
        rw [show (√A*√S+√S)*(√A*√P)=(√A^2+√A)*√P*√S by ring,Real.sq_sqrt hA]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
        linarith only [hAsqrt]
  exact (add_le_add (add_le_add hHard hCorr) hEasy).trans_eq (by
    unfold priceCore
    dsimp only [Q,S]
    ring)

/-- Polynomial in L for every fixed original log-rate/noise constant.
The precision v has been dominated by the manuscript's endpoint, not
left behind in the number multiplying the error estimates. -/
def price (C L σ η : ℝ) : ℝ :=
  let M := cap L σ η
  let A := 4*M^2
  let D := 8*(1+2*σ)*M^2
  let B := (threshold (C+8) (L+M) M)^2+2
  priceCore A D B (2*M)

theorem normalize_limited {C L σ η v P U W : ℝ}
    (hL : 1≤L) (hσ : 0<σ) (hη : 0<η) (hv : 0≤v) (hvL : v≤100*L+13)
    (hU : 0≤U) (hW : 0≤W) :
    let M := cap L σ η
    let A := v^2/(2*σ)
    let D := (1+2*σ)*v^2/σ
    let B := (threshold (C+8) (L+M) M)^2+2
    let R := 10+v/(2*η)
    let ε := (2:ℝ)^(-4*L)
    √P*√(100*(D*(W+A*U)+B*U+8*ε))+
      (1+4*R+A)*√P*√U+(√A*√U+√W)*(√A*√P) ≤
      price C L σ η*√P*√(U+W+ε) := by
  intro M A D B R ε
  obtain ⟨hM,hR2,hAb⟩ := cap_bounds hL hσ hη hv hvL
  have hA : 0≤A := by dsimp [A]; positivity
  have hD : 0≤D := by dsimp [D]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have hR : 0≤R := by dsimp [R]; positivity
  have hε : 0≤ε := by dsimp [ε]; positivity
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
end ColdStartV13.VisitGeneralMixedNormalize
#print axioms ColdStartV13.VisitGeneralMixedNormalize.normalize_prices
#print axioms ColdStartV13.VisitGeneralMixedNormalize.normalize_limited
