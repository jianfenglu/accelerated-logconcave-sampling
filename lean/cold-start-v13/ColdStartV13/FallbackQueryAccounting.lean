import ColdStartV13.ApproxLMCTransfer

/-!
# Conditional-on-draws query count for the actual fallback transitions
-/

namespace ColdStartV13.FallbackQueryAccounting

open Set InnerProductSpace Metric MeasureTheory
open ColdStartV13.ProxEllipsoid ColdStartV13.ApproxLMCTransfer

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]

/-- Same oracle, stopping threshold, and fallback as the implemented
proximal drift, now pairing its displacement with its exact call count. -/
def countedProx (V : E → ℝ) (ell : ℝ) (j : ℕ) (x : E) : ℕ × E :=
  let s := Ellipsoid.search (fun y => gradient V y+(y-x)) (ell*(1+‖x‖))
    (proximalSearchFuel E j) (Ellipsoid.start (2*(1+‖x‖)))
  (s.1,x-s.2.getD x)

theorem countedProx_value (V : E → ℝ) (ell : ℝ) (j : ℕ) (x : E) :
    (countedProx V ell j x).2 = proximalSearchDrift V ell j x := rfl

theorem countedProx_calls (V : E → ℝ) (ell : ℝ) (j : ℕ) (x : E) :
    (countedProx V ell j x).1 ≤ proximalSearchFuel E j+1 :=
  Ellipsoid.search_le _ _ _ _

/-- Every finite path uses its prescribed noise draws and counts the
actual adaptive calls through the terminating ellipsoid search. -/
def countedLMCPath (V : E → ℝ) (ell h : ℝ) (j : ℕ) : E → List E → ℕ × E
  | x,[] => (0,x)
  | x,z::zs =>
    let p := countedProx V ell j x
    let rest := countedLMCPath V ell h j (x-h • p.2+Real.sqrt (2*h) • z) zs
    (p.1+rest.1,rest.2)

theorem countedLMCPath_value (V : E → ℝ) (ell h : ℝ) (j : ℕ) (x : E) (l : List E) :
    (countedLMCPath V ell h j x l).2 =
      l.foldl (fun x z => eulerMean (proximalSearchDrift V ell j) h x+Real.sqrt (2*h) • z) x := by
  induction l generalizing x with
  | nil => rfl
  | cons z l ih =>
    simp only [countedLMCPath,countedProx_value,ih,List.foldl_cons,eulerMean]

theorem countedLMCPath_calls (V : E → ℝ) (ell h : ℝ) (j : ℕ) (x : E) (l : List E) :
    (countedLMCPath V ell h j x l).1 ≤ l.length*(proximalSearchFuel E j+1) := by
  induction l generalizing x with
  | nil => simp only [countedLMCPath,List.length_nil,zero_mul,le_refl]
  | cons z l ih =>
    simp only [countedLMCPath,List.length_cons]
    have hp := countedProx_calls V ell j x
    have hr := ih (x-h • (countedProx V ell j x).2+Real.sqrt (2*h) • z)
    exact (add_le_add hp hr).trans_eq (by ring)

/-- A closed polynomial bound for the actual iteration count in the
source fallback schedule (for fixed calibration constants K,cstep,C').
The condition number of W grows only as a polynomial in u. -/
theorem fallbackN_poly_bound {d u δ K C' cstep : ℝ} (hd : 0 < d) (hdu : d ≤ u)
    (hu : 1 ≤ u) (hδ : 0 < δ) (hK : 0 < K) (hδu : δ⁻¹ ≤ K*u)
    (hC : 0 < C') (hc : 0 < cstep)
    (hχu : fallbackChi d δ ≤ (1+102400*K^3)*u^8) :
    (fallbackN C' d δ (fallbackH cstep d δ) u : ℝ) ≤
      (C'*(1+102400*K^3)^2*K^2/cstep+1)*u^20 := by
  let χ := fallbackChi d δ
  let h := fallbackH cstep d δ
  let A := 1+102400*K^3
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hχ : 0 < χ := by unfold χ fallbackChi; positivity
  have hh : 0 < h := by unfold h fallbackH; positivity
  have hA : 0 < A := by unfold A; positivity
  have hN := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ C'*χ*u/h)
  have h1 : (fallbackN C' d δ h u : ℝ) ≤ C'*χ*u/h+1 := hN.le
  have he : C'*χ*u/h = (C'/cstep)*(d*u*χ^2*(δ⁻¹)^2) := by
    unfold h fallbackH
    change C'*χ*u/(cstep*δ^2/(d*χ)) = _
    field_simp [hd.ne',hχ.ne',hδ.ne',hc.ne']
  rw [he] at h1
  have hχ2 : χ^2 ≤ (A*u^8)^2 := pow_le_pow_left₀ hχ.le hχu _
  have hδ2 : (δ⁻¹)^2 ≤ (K*u)^2 := pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) hδu _
  have h2 : d*u*χ^2*(δ⁻¹)^2 ≤ u*u*(A*u^8)^2*(K*u)^2 := by
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hdu hu0.le) hχ2
      (sq_nonneg _) (by positivity)) hδ2 (sq_nonneg _) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg hC.le hc.le)
  have h20 : 1 ≤ u^20 := one_le_pow₀ hu
  have he₂ : C'/cstep*(u*u*(A*u^8)^2*(K*u)^2) = (C'*A^2*K^2/cstep)*u^20 := by ring
  rw [he₂] at h3
  change (fallbackN C' d δ h u : ℝ) ≤ (C'*A^2*K^2/cstep+1)*u^20
  exact h1.trans (by nlinarith only [h3,h20])

end
end ColdStartV13.FallbackQueryAccounting
