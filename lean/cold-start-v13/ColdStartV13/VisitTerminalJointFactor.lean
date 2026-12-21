import ColdStartV13.VisitTerminalNoisyRow
import ColdStartV13.VisitTerminalRetainedNoise
namespace ColdStartV13.VisitTerminalJointFactor
open Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalRankLift ColdStartV13.VisitTerminalNoisyRow
noncomputable section
variable {C E : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
local notation "ip" => inner ℝ
theorem gain_sq {p : ℝ} (hp : 0<p) : (gain p)^2=p/(1+p) := sq_sqrt (div_nonneg hp.le (by linarith))
theorem gain_pos {p : ℝ} (hp : 0<p) : 0<gain p := sqrt_pos.2 (div_pos hp (by linarith))
theorem usable {χ p h : ℝ} (_hχ : 0≤χ) (hχ₁ : χ≤128/127) (hh : 0≤h) (hh₁ : h≤1/10)
    (hp : 10≤p) (hW : h*(p+2)≤3/2) : 0<1/p-χ*h^2 := by
  have h1 : χ*h≤1/5 := (mul_le_mul hχ₁ hh₁ hh (by norm_num)).trans (by norm_num)
  have h2 : h*p≤3/2 := by linarith
  have h3 := mul_le_mul h1 h2 (mul_nonneg hh (by linarith)) (by norm_num : 0≤(1:ℝ)/5)
  have hp₀ : 0<p := by linarith
  exact sub_pos.mpr ((lt_div_iff₀ hp₀).2 (by nlinarith only [h3]))
theorem variance (l e : C) {χ p h : ℝ} (hl : ip l l=1+χ) (he : ip e e=1) (hle : ip l e=1)
    (hχ : 0≤χ) (hχ₁ : χ≤128/127) (hh : 0≤h) (hh₁ : h≤1/10)
    (hp : 10≤p) (hW : h*(p+2)≤3/2) :
    (noise l e h p χ)^2+(fill l e h p χ)^2=(gain p*√(1/p-χ*h^2))^2 := by
  have hp₀ : 0<p := by linarith
  have h2 : 0<1+(p+2) := by linarith
  have h3 : χ<p+2 := by linarith
  have hrow := upper l e hl he hle hχ hχ₁ hh hp hW
  have hnorm : ‖row l e h p χ‖^2≤1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) hrow.2 2
  have hll : L l (p+2) χ (row l e h p χ)=gain p • (e+h • (e-l)) := by
    rw [←Lmap_apply,row,map_smul,Lmap_apply,inv_action hχ h3 _ _ hl]
  have HV := norm_lift hχ h3 l (row l e h p χ) hl
  rw [hll,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,(row_facts l e hl he hle h).2] at HV
  rw [noise,fill,div_pow,Real.sq_sqrt h2.le,Real.sq_sqrt (by linarith),mul_pow,
    Real.sq_sqrt (usable hχ hχ₁ hh hh₁ hp hW).le]
  have hsum : (gain p)^2*(1+1/p)=1 := by
    rw [gain_sq hp₀]; field_simp; ring
  linarith [show (gain p)^2*(1+χ*h^2)+(gain p)^2*(1/p-χ*h^2)=(gain p)^2*(1+1/p) by ring]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {A S : Type*} [MeasurableSpace A] [MeasurableSpace S]
local notation "Gaus" => (stdGaussian E)
/-- §6.4: exact upper factorization jointly with an arbitrary retained side (including Y, marks)
and the same physical N. The left uses only that side, the upper array B_(p+2), and one fresh noise. -/
theorem actual (μ : Measure A) [SFinite μ] (Y : A→S) (B : A→(C→L[ℝ]E)) (hY : Measurable Y)
    (hB : ∀ v, Measurable (fun z=>B z v)) (l e n : C) {χ p h : ℝ}
    (hn : ip l n=0) (hl : ip l l=1+χ) (he : ip e e=1) (hle : ip l e=1)
    (hχ : 0≤χ) (hχ₁ : χ≤128/127) (hh : 0≤h) (hh₁ : h≤1/10)
    (hp : 10≤p) (hW : h*(p+2)≤3/2) :
    (μ.prod ((stdGaussian E).prod Gaus)).map (fun z : A×(E×E) =>
      let Bhi := lift (B z.1) l (p+2) χ z.2.1
      ((Y z.1,Bhi n), Bhi (row l e h p χ)+fill l e h p χ • z.2.2)) =
    (μ.prod Gaus).map (fun z : A×E => ((Y z.1,B z.1 n),obs (B z.1) l e h p χ z.2)) := by
  have h3 : χ<p+2 := by linarith
  have hp₀ : 0<p := by linarith
  have hc := mul_pos (gain_pos hp₀) (sqrt_pos.2 (usable hχ hχ₁ hh hh₁ hp hW))
  simpa only [lift_fixed _ _ _ _ _ _ hn,through _ _ _ _ hl hχ h3,obs,smul_add,smul_smul] using
    VisitTerminalRetainedNoise.retained μ (fun z=>(Y z,B z n))
      (fun z=>gain p • B z (e+h • (e-l))) (hY.prodMk (hB n))
      ((hB _).const_smul _) hc (variance l e hl he hle hχ hχ₁ hh hh₁ hp hW)
end
end ColdStartV13.VisitTerminalJointFactor
#print axioms ColdStartV13.VisitTerminalJointFactor.actual
