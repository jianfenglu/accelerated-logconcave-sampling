import ColdStartV13.ClockScheduledPhysicalSkewMark
import ColdStartV13.VisitClockMarkPolynomial
namespace ColdStartV13.VisitSkewMarkPolynomial
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitClockMarkPolynomial
noncomputable section
def skewC : ℝ := 2+Real.exp 1+(1+Real.exp 1)*24576+176160768
def P (q : ℝ) := 300*skewC^7*(q⁻¹)^63

def raw (f : ℝ) :=
  let b := f+f*f
  let u := b+b*f
  let v := (u*b+u*b)+u
  let w₀ := b
  let w₁ := b+u*f
  let w₂ := (b+u*f)+(u*f+v*f)
  let w := max w₀ (max w₁ w₂)
  (w+w)+(f*(w+w)+f*(w+w)+f*(w+w)+f*(w+w))

theorem raw_le {f : ℝ} (hf : 1≤f) : raw f ≤ 300*f^7 := by
  let b := f+f*f
  let u := b+b*f
  let v := (u*b+u*b)+u
  let w₀ := b
  let w₁ := b+u*f
  let w₂ := (b+u*f)+(u*f+v*f)
  let w := max w₀ (max w₁ w₂)
  have hf0 : 0≤f := by linarith
  have hp (m n : ℕ) (h : m≤n) : f^m≤f^n := pow_le_pow_right₀ hf h
  have hb0 : 0≤b := by dsimp [b];positivity
  have hu0 : 0≤u := by dsimp [u];positivity
  have hv0 : 0≤v := by dsimp [v];positivity
  have hb : b≤2*f^2 := by dsimp [b];nlinarith only [hp 1 2 (by decide)]
  have hu : u≤4*f^3 := by dsimp [u];nlinarith only [hb,mul_le_mul_of_nonneg_right hb hf0,hp 2 3 (by decide)]
  have hv : v≤20*f^5 := by
    dsimp [v]
    nlinarith only [hu,mul_le_mul hu hb hb0 (by positivity : 0≤4*f^3),hp 3 5 (by decide)]
  have hw₁ : w₁ ≤ 6*f^4 := by dsimp [w₁];nlinarith only [hb,mul_le_mul_of_nonneg_right hu hf0,hp 2 4 (by decide)]
  have hw₂ : w₂ ≤30*f^6 := by
    dsimp [w₂]
    nlinarith only [hw₁,show w₁=b+u*f from rfl,mul_le_mul_of_nonneg_right hu hf0,mul_le_mul_of_nonneg_right hv hf0,hp 4 6 (by decide)]
  have hw : w≤30*f^6 := by
    apply max_le _ (max_le _ hw₂)
    · dsimp [w₀];nlinarith only [hb,hp 2 6 (by decide),pow_nonneg hf0 6]
    · nlinarith only [hw₁,hp 4 6 (by decide),pow_nonneg hf0 6]
  change (w+w)+(f*(w+w)+f*(w+w)+f*(w+w)+f*(w+w))≤_
  nlinarith only [hw,mul_le_mul_of_nonneg_left hw hf0,hp 6 7 (by decide)]

theorem scheduled_skew_price {B K s : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K) :
    let p := s*B
    let q := Precision.q B K
    let gain := endpoint (q^2)
    let ρ := Real.sqrt (1-gain^2)/2
    let Ac := 6144*(ρ^2)⁻¹
    let Fc := 49152*rowBound p q*((q^2/2)^2)⁻¹
    let E := Real.exp 1
    let Bc := 1+(E+1)+(1+E)*Ac+Fc
    raw Bc≤P q := by
  intro p q gain ρ Ac Fc E Bc
  obtain ⟨_,hq,hq2,_,_,_,_⟩ := scheduled_row_inputs hB hK hdy hCut
  obtain ⟨hi,_,hrow⟩ := actual_velocity_prefactors hB hK hdy hCut
  have hle : q^2≤1 := pow_le_one₀ hq.le (hq2.trans (by norm_num)) 
  have hg : gain^2=1-(q^2)^2 := Real.sq_sqrt (by nlinarith only [pow_le_one₀ (sq_nonneg q) hle (n:=2)])
  have hrho : ρ=q^2/2 := by dsimp only [ρ];rw [hg];simp [Real.sqrt_sq (sq_nonneg q)]
  have he : ((q^2/2)^2)⁻¹=4*(q⁻¹)^4 := by field_simp;norm_num
  have hac : Ac=24576*(q⁻¹)^4 := by unfold Ac;rw [hrho,he];ring
  have hf : Fc ≤ 176160768*(q⁻¹)^9 := by
    dsimp only [Fc]
    rw [he]
    calc
      _≤49152*(896*(q⁻¹)^5)*(4*(q⁻¹)^4) := by gcongr
      _=_ := by ring
  have hu : 0≤(q⁻¹)^9 := by positivity
  have h₁ : 1≤(q⁻¹)^9 := one_le_pow₀ hi
  have h₄ : (q⁻¹)^4≤(q⁻¹)^9 := pow_le_pow_right₀ hi (by decide)
  have hp : Bc≤skewC*(q⁻¹)^9 := by
    dsimp only [Bc]
    rw [hac]
    unfold skewC
    dsimp only [E]
    nlinarith only [hf,mul_le_mul_of_nonneg_left h₁ (show 0≤2+Real.exp 1 by positivity),
      mul_le_mul_of_nonneg_left h₄ (show 0≤(1+Real.exp 1)*24576 by positivity)]
  have hf0 : 0≤Fc := by dsimp [Fc];unfold rowBound;positivity
  have hac0 : 0≤Ac := by rw [hac];positivity
  have hb : 1≤Bc := by dsimp [Bc,E];nlinarith only [hf0,hac0,Real.exp_pos 1,mul_nonneg hac0 (Real.exp_pos 1).le]
  calc
    _≤300*Bc^7 := raw_le hb
    _≤300*(skewC*(q⁻¹)^9)^7 := by gcongr
    _=P q := by unfold P;ring
end
end ColdStartV13.VisitSkewMarkPolynomial
#print axioms ColdStartV13.VisitSkewMarkPolynomial.scheduled_skew_price
