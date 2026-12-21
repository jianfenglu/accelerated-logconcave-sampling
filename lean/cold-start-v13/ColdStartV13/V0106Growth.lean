import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ColdStartV13.StandardAxiomAudit

/-! Witnessed one-variable polynomial growth on the macroscopic half-line.
This is used to pass explicitly computed finite ENNReal tariffs into the
same universal schedule, without assuming polynomial dependence. -/
namespace ColdStartV13.V0106Growth
open scoped ENNReal
noncomputable section

def RG (f : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, ∃ n : ℕ, 0≤c ∧ ∀ x : ℝ, 1≤x → |f x|≤c*x^n

def EG (f : ℝ → ℝ≥0∞) : Prop :=
  ∃ c : ℝ, ∃ n : ℕ, 0≤c ∧ ∀ x : ℝ, 1≤x → f x≤ENNReal.ofReal (c*x^n)

theorem rc (r : ℝ) : RG (fun _ => r) :=
  ⟨|r|,0,abs_nonneg _,fun _ _ => by simp⟩

theorem rx : RG (fun x => x) :=
  ⟨1,1,by norm_num,fun x hx => by simp [abs_of_nonneg (by linarith : 0≤x)]⟩

private theorem mono {x c : ℝ} (hx : 1≤x) (hc : 0≤c) {i j : ℕ} (h : i≤j) :
    c*x^i ≤ c*x^j := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx h) hc

theorem ra {f g : ℝ → ℝ} (hf : RG f) (hg : RG g) : RG (fun x => f x+g x) := by
  obtain ⟨c,i,hc,hf⟩ := hf
  obtain ⟨b,j,hb,hg⟩ := hg
  refine ⟨c+b,max i j,add_nonneg hc hb,fun x hx => ?_⟩
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add ((hf x hx).trans (mono hx hc (le_max_left ..)))
    ((hg x hx).trans (mono hx hb (le_max_right ..))))

theorem rm {f g : ℝ → ℝ} (hf : RG f) (hg : RG g) : RG (fun x => f x*g x) := by
  obtain ⟨c,i,hc,hf⟩ := hf
  obtain ⟨b,j,hb,hg⟩ := hg
  refine ⟨c*b,i+j,mul_nonneg hc hb,fun x hx => ?_⟩
  have hx' : 0≤x := by linarith
  simpa only [abs_mul,pow_add,mul_mul_mul_comm c] using
    mul_le_mul (hf x hx) (hg x hx) (abs_nonneg _) (mul_nonneg hc (pow_nonneg hx' i))

theorem rp {f : ℝ → ℝ} (hf : RG f) (r : ℕ) : RG (fun x => f x^r) := by
  obtain ⟨c,i,hc,hf⟩ := hf
  exact ⟨c^r,i*r,pow_nonneg hc _,fun x hx => by
    simpa only [abs_pow,mul_pow,pow_mul] using pow_le_pow_left₀ (abs_nonneg _) (hf x hx) r⟩

theorem er {f : ℝ → ℝ} (h : RG f) : EG (fun x => ENNReal.ofReal (f x)) := by
  obtain ⟨c,i,hc,h⟩ := h
  exact ⟨c,i,hc,fun x hx => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (h x hx))⟩

theorem en (k : ℕ) : EG (fun _ => (k:ℝ≥0∞)) := by
  refine ⟨k,0,by positivity,fun x _hx => ?_⟩
  simp

theorem ec (k : ℝ≥0∞) (hk : k≠⊤) : EG (fun _ => k) := by
  exact ⟨k.toReal,0,ENNReal.toReal_nonneg,fun x _ => by simp [ENNReal.ofReal_toReal hk]⟩

theorem ea {f g : ℝ → ℝ≥0∞} (hf : EG f) (hg : EG g) : EG (fun x => f x+g x) := by
  obtain ⟨c,i,hc,hf⟩ := hf
  obtain ⟨b,j,hb,hg⟩ := hg
  refine ⟨c+b,max i j,add_nonneg hc hb,fun x hx => ?_⟩
  have hx' : 0≤x := by linarith
  rw [add_mul,ENNReal.ofReal_add (mul_nonneg hc (pow_nonneg hx' _)) (mul_nonneg hb (pow_nonneg hx' _))]
  exact add_le_add ((hf x hx).trans (ENNReal.ofReal_le_ofReal (mono hx hc (le_max_left ..))))
    ((hg x hx).trans (ENNReal.ofReal_le_ofReal (mono hx hb (le_max_right ..))))

theorem em {f g : ℝ → ℝ≥0∞} (hf : EG f) (hg : EG g) : EG (fun x => f x*g x) := by
  obtain ⟨c,i,hc,hf⟩ := hf
  obtain ⟨b,j,hb,hg⟩ := hg
  refine ⟨c*b,i+j,mul_nonneg hc hb,fun x hx => ?_⟩
  have hx' : 0≤x := by linarith
  rw [pow_add,mul_mul_mul_comm c b,ENNReal.ofReal_mul (mul_nonneg hc (pow_nonneg hx' _))]
  exact mul_le_mul' (hf x hx) (hg x hx)

end
end ColdStartV13.V0106Growth
#assert_standard_axioms ColdStartV13.V0106Growth.ea
#assert_standard_axioms ColdStartV13.V0106Growth.em
