import ColdStartV13.ClockMatrixInverse

/-! Actual inverse-center product follows from the two endpoint
bounds, with no loss on the contracted coordinate. -/
namespace ColdStartV13.ClockCoefficientAssembly
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.ClockProductRows ColdStartV13.ClockMatrixEndpoint ColdStartV13.ClockMatrixInverse
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "sm∞" => ((⊤ : ENat) : WithTop ENat)

def matNeg (M : Mat ι) : Mat ι := fun i j x=>-M i j x

private theorem scaled_jet_neg (ρ : ℝ) (d : List ι) (f : V ι→ℝ)
    (_hf : ContDiff ℝ sm∞ f) :
    scaledDerivatives ρ d (fun x=>-f x) =
      fun x=>-scaledDerivatives ρ d f x := by
  induction d with
  | nil => rfl
  | cons k d ih =>
    simp only [scaledDerivatives,ih,partialD,fderiv_fun_neg,neg_apply,mul_neg]

theorem jetMatrix_neg (ρ : ℝ) (w : V ι) (A : Mat ι) (hA : Smooth A) (n : ℕ) :
    jetMatrix ρ w (matNeg A) n = fun d i j=>-jetMatrix ρ w A n d i j := by
  funext d i j
  unfold jetMatrix jet matNeg
  rw [scaled_jet_neg _ _ _ (hA i j)]

/-- Actual endpoint inverse followed by an independently tested
center matrix. The resulting coefficient has polynomial-in-N base. -/
theorem inverse_center_product (ρ : ℝ) (x : V ι) (J B D : Mat ι)
    (hJ : Smooth J) (hB : Smooth B) (hD : Smooth D)
    (hJB : matProduct J B=ClockMatrixInverse.Id) (hBJ : matProduct B J=ClockMatrixInverse.Id)
    {N : ℕ} {M G u C : ℝ} (hM : 0≤M) (hG : 0≤G) (hu : 0<u) (hC : 0≤C)
    (hB0 : Both (jetMatrix ρ x B 0) G)
    (hJjet : ∀ j,0<j → j≤N → Both (jetMatrix ρ x J j) (M*u^j))
    (hDjet : ∀ j≤N,Both (jetMatrix ρ x D j) (C*u^j)) :
    let L := 2*u*((N:ℝ)+1)*(1+G*M)
    ∀ n≤N,Both (jetMatrix ρ x (matNeg (matProduct B D)) n) (G*C*(2*L)^n) := by
  intro L n hn
  have hL : 0≤L := by dsimp [L]; positivity
  have huL : u≤L := by
    have hi : (1:ℝ)≤((N:ℝ)+1) := by linarith [show (0:ℝ)≤N by positivity]
    have hj : (1:ℝ)≤1+G*M := by linarith only [mul_nonneg hG hM]
    have hk : (1:ℝ)≤((N:ℝ)+1)*(1+G*M) := one_le_mul_of_one_le_of_one_le hi hj
    have he := mul_le_mul_of_nonneg_left hk hu.le
    dsimp [L]
    nlinarith only [he,hu.le]
  have hBjets : ∀ n≤N, Both (jetMatrix ρ x B n) (G*L^n) :=
    inverse_endpoints_finite ρ x J B hJ hB hJB hBJ N hM hG hu hB0 hJjet
  have hDs (l : ℕ) (hl : l≤n) : Both (jetMatrix ρ x D l) (C*L^l) :=
    (hDjet l (hl.trans hn)).mono (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le huL _) hC)
  have h := geometric_matProduct ρ x B D hB hD n hG hC hL
    (fun j hj=>hBjets j (hj.trans hn)) hDs
  have hS : Smooth (matProduct B D) :=
    fun i j=>ContDiff.sum (fun k _ => (hB i k).mul (hD k j))
  rw [jetMatrix_neg ρ x _ hS n]
  simpa only [abs_neg,abs_one,one_mul,neg_one_mul] using h.smul (-1:ℝ)

end
end ColdStartV13.ClockCoefficientAssembly
#print axioms ColdStartV13.ClockCoefficientAssembly.inverse_center_product
