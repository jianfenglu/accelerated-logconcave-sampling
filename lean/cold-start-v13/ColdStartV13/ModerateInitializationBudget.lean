import ColdStartV13.ModerateInitializationMoments
import ColdStartV13.ModerateDecoderTaylor
import ColdStartV13.V13OriginalNormalization
import ColdStartV13.Precision

/-!
# Source parameter and law specialization of the cold comparison start

The exact initial entropy bound, Gaussian score, and second moment are
consumed with the actual depth/precision choice.  Only the initial state
is addressed; no positive-step comparison recurrence is assumed.
-/
namespace ColdStartV13.ModerateInitializationBudget

open Set Filter MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.GibbsCurvature ColdStartV13.HeatTail
open ColdStartV13.ModerateInitializationEntropy ColdStartV13.ModerateInitializationMoments
open ColdStartV13.ExactLMCMixing ColdStartV13.Precision ColdStartV13.V13OriginalNormalization
open scoped NNReal ENNReal ProbabilityTheory RealInnerProductSpace

noncomputable section

private theorem scale_inv_eq_sqrt {b : ℝ} : scale b⁻¹ = √b := by
  unfold scale
  rw [Real.sqrt_inv,inv_inv]

theorem selected_start_parameters {A cutoff d : ℕ} {κ ε : ℝ}
    (hAB : 16*(cutoff+10) ≤ A) (hκ : 1 ≤ κ) (hκu : κ ≤ size d ε ^ cutoff) :
    let s := depthExponent A (size d ε)
    let K := 2^s
    let L := bits A K s
    let b := a A K
    0 < b ∧ b ≤ 1 ∧ 1 ≤ L ∧ Real.log (κ*(1+b⁻¹)) ≤ 6*(L:ℝ) := by
  intro s K L b
  obtain ⟨hAK,hfit,hfour,_,_,heDy,_⟩ := selected_small_growth (d:=d) hAB (by linarith) hκu
  change A^2 ≤ K at hAK
  have hA : 1 ≤ A := by omega
  have hAco : (1:ℝ) ≤ A := by exact_mod_cast hA
  have hK : 1 ≤ K := Nat.one_le_pow s 2 (by decide)
  have hK16 : 16 ≤ K := by nlinarith only [hAK,hAB]
  have hL : 1 ≤ L := by
    have hs := exponent_ge_four hK16 (s:=s) rfl
    change 1 ≤ K^2*(s*A)
    have hp : 0 < K^2*(s*A) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos (by omega) (by omega))
    omega
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hb : 0 < b := a_pos hK
  have hnN : 1 ≤ n A K := Nat.one_le_pow 4 _ (Nat.pow_pos (by omega))
  have hn : (1:ℝ) ≤ n A K := by exact_mod_cast hnN
  have hb₁ : b ≤ 1 := by
    unfold b a q
    apply pow_le_one₀ (by positivity)
    exact (inv_le_one₀ (by positivity : 0 < (n A K : ℝ)^K)).2 (one_le_pow₀ hn)
  let W' := W K
  have hu : 16 ≤ size d ε := le_max_right _ _
  have hW : 1 ≤ W' := by change 1 ≤ W K; linarith only [hu,hfit]
  have hWpos : 0 < W' := by linarith
  have hwlog : 0 ≤ Real.log W' := Real.log_nonneg hW
  have heq : (W')^A = (2:ℝ)^L := by
    change (ε₀ A K) = ((2:ℝ)^L)⁻¹ at heDy
    have hh := congrArg Inv.inv heDy
    rw [inv_ε₀ hfour,inv_inv] at hh
    exact hh
  have heqlog : (A:ℝ)*Real.log W' = (L:ℝ)*Real.log 2 := by
    have hh := congrArg Real.log heq
    simpa only [Real.log_pow] using hh
  have hl2 : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hl2' : (L:ℝ)*Real.log 2 ≤ L := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hl2 (show 0 ≤ (L:ℝ) by positivity)
  have hlogs : (A:ℝ)*Real.log W' ≤ L := heqlog.le.trans hl2'
  have h1 : Real.log κ ≤ (L:ℝ) := by
    have hU : 0 ≤ size d ε := by linarith
    have hku : κ ≤ W'^cutoff := hκu.trans (pow_le_pow_left₀ hU hfit _)
    have hc : (cutoff:ℝ) ≤ A := by exact_mod_cast (show cutoff ≤ A by omega)
    have hl := Real.strictMonoOn_log.monotoneOn (show 0 < κ by linarith)
      (show 0 < W'^cutoff by positivity) hku
    rw [Real.log_pow] at hl
    exact hl.trans ((mul_le_mul_of_nonneg_right hc hwlog).trans hlogs)
  have h4 : Real.log b⁻¹ ≤ 4*(L:ℝ) := by
    have hl := Real.strictMonoOn_log.monotoneOn (inv_pos.mpr hb)
      (show 0 < W'^4 by positivity) (inv_a_le hK hAK)
    rw [Real.log_pow] at hl
    have hAl : Real.log W' ≤ (A:ℝ)*Real.log W' := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hAco hwlog
    exact hl.trans (mul_le_mul_of_nonneg_left (hAl.trans hlogs) (by norm_num))
  have hbI : 1 ≤ b⁻¹ := (one_le_inv₀ hb).2 hb₁
  have h5 : Real.log (1+b⁻¹) ≤ 5*(L:ℝ) := by
    have hl := Real.strictMonoOn_log.monotoneOn (show 0 < 1+b⁻¹ by positivity)
      (show 0 < 2*b⁻¹ by positivity) (show 1+b⁻¹ ≤ 2*b⁻¹ by linarith)
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (inv_ne_zero hb.ne')] at hl
    linarith only [hl,h4,hl2,hL']
  refine ⟨hb,hb₁,hL,?_⟩
  rw [Real.log_mul (show κ ≠ 0 by linarith) (show 1+b⁻¹ ≠ 0 by positivity)]
  linarith only [h1,h5]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem scaled_initial_assumptions {U : E → ℝ} (hU : Differentiable ℝ U)
    {b : ℝ≥0} (hb : 0 < b) {κ : ℝ} (hκ : 1 ≤ κ)
    (hSC : StrongConvexOn univ κ⁻¹ U) (hLip : LipschitzWith 1 (gradient U))
    (hU0 : U 0 = 0) (hMode : ∀ x, U 0 ≤ U x) :
    let F := scaledPotential U b
    Differentiable ℝ F ∧ StrongConvexOn univ ((b:ℝ)/κ) F ∧
      (∀ x, F 0 ≤ F x) ∧ LipschitzWith b (gradient F) ∧
      (∀ x, quadratic ((b:ℝ)/κ) x ≤ F x) ∧ (∀ x, F x ≤ quadratic b x) := by
  intro F
  have hB : 0 < (b:ℝ) := by exact_mod_cast hb
  have hk : 0 < κ := by linarith
  have hFeq : F = normalized U 0 ((b:ℝ)⁻¹) := by
    funext x
    simp only [F,scaledPotential,normalized,affine,scale_inv_eq_sqrt,zero_add,hU0,sub_zero]
  have hFd : Differentiable ℝ F := hFeq ▸ normalized_diff hU 0 ((b:ℝ)⁻¹)
  have hFsc : StrongConvexOn univ ((b:ℝ)/κ) F := by
    rw [hFeq,show ((b:ℝ)/κ) = κ⁻¹/(b:ℝ)⁻¹ by field_simp [hB.ne',hk.ne']]
    exact normalized_strong hSC (inv_pos.mpr hB) 0
  have hF0 : F 0 = 0 := by simp [F,scaledPotential,hU0]
  have hMode' (x : E) : F 0 ≤ F x := by simpa only [F,scaledPotential,smul_zero] using hMode (√(b:ℝ) • x)
  have hFLip : LipschitzWith b (gradient F) := by
    rw [hFeq,normalized_gradient hU,scale_inv_eq_sqrt]
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [affine,scale_inv_eq_sqrt,zero_add,dist_eq_norm,← smul_sub,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg (b:ℝ))]
    have hh := hLip.dist_le_mul (√(b:ℝ) • x) (√(b:ℝ) • y)
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg (b:ℝ))] at hh
    exact (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)).trans_eq
      (by rw [← mul_assoc,← pow_two,Real.sq_sqrt hB.le])
  have hGrad0 : gradient F 0 = 0 := ProxEllipsoid.gradient_at_mode_zero 0 hMode'
  have hlow (x : E) : quadratic ((b:ℝ)/κ) x ≤ F x := by
    have h := ProxEllipsoid.strong_tangent hFsc hFd 0 x
    have hzero : fderiv ℝ F 0 = 0 :=
      ((show IsMinOn F univ (0:E) from fun z _ => hMode' z).isLocalMin univ_mem).fderiv_eq_zero
    simpa only [hF0,hzero,sub_zero,zero_apply,zero_add,quadratic] using h
  have hhigh (x : E) : F x ≤ quadratic b x := by
    have h := ModerateDecoderTaylor.smooth_taylor_abs hFd hFLip 0 x
    simp only [zero_add,hF0,hGrad0,sub_zero,inner_zero_left] at h
    exact (le_abs_self _).trans h
  exact ⟨hFd,hFsc,hMode',hFLip,hlow,hhigh⟩

/-- Source cold-start quantities computed from the actual laws.  Since the
initial momentum relative score and current are zero, the source
initial Lyapunov value is `H0 + ℓ² I0 / 256`. -/
theorem initial_budget_on_exact_schedule {U : E → ℝ} (hU : Differentiable ℝ U)
    {A cutoff : ℕ} {κ ε : ℝ}
    (hAB : 16*(cutoff+10) ≤ A) (hκ : 1 ≤ κ)
    (hκu : κ ≤ size (Module.finrank ℝ E) ε ^ cutoff)
    (hSC : StrongConvexOn univ κ⁻¹ U) (hLip : LipschitzWith 1 (gradient U))
    (hU0 : U 0 = 0) (hMode : ∀ x, U 0 ≤ U x) :
    let d := Module.finrank ℝ E
    let s := depthExponent A (size d ε)
    let K := 2^s
    let L := bits A K s
    let F := scaledPotential U (a A K)
    let μ := heatLaw (gibbs F) 1
    let H0 := klDiv (law E) (μ.prod (stdGaussian E))
    let HX0 := klDiv (stdGaussian E) μ
    let I0 := ∫ w : E×E, ‖positionRelativeScore F w.1‖^2 ∂law E
    let V0 := H0.toReal+(1/32:ℝ)^2*I0/256
    H0 = HX0 ∧ H0 ≠ ⊤ ∧ H0.toReal ≤ 3*(d:ℝ)*(L:ℝ) ∧ I0 ≤ 20*(d:ℝ) ∧
    0 ≤ V0 ∧ V0 ≤ 4*(d:ℝ)*(L:ℝ) ∧
    (∫ w : E×E, (‖w.1‖^2+‖w.2‖^2) ∂(law E)) = 2*(d:ℝ) := by
  intro d s K L F μ H0 HX0 I0 V0
  obtain ⟨hb,hb₁,hL,hlog⟩ := selected_start_parameters hAB hκ hκu
  let b : ℝ≥0 := ⟨a A K,hb.le⟩
  have hb' : 0 < b := by exact_mod_cast hb
  have hb₁' : b ≤ 1 := by exact_mod_cast hb₁
  obtain ⟨hFd,hFsc,hFmode,hFLip,hlo,hhi⟩ := scaled_initial_assumptions hU hb' hκ hSC hLip hU0 hMode
  obtain ⟨hHe,hHb⟩ := initial_phase_entropy hFd.continuous hb hκ hlo hhi
  change H0 = HX0 at hHe
  change H0 ≤ ENNReal.ofReal (((d:ℝ)/2)*Real.log (κ*(1+(a A K)⁻¹))) at hHb
  have hfin : H0 ≠ ⊤ := ne_of_lt (hHb.trans_lt ENNReal.ofReal_lt_top)
  have hHnon : 0 ≤ Real.log (κ*(1+(a A K)⁻¹)) := by
    apply Real.log_nonneg
    have hh : (1:ℝ) ≤ 1+(a A K)⁻¹ := by linarith only [inv_nonneg.mpr hb.le]
    exact one_le_mul_of_one_le_of_one_le hκ hh
  have hH : H0.toReal ≤ 3*(d:ℝ)*(L:ℝ) := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hHb
    rw [ENNReal.toReal_ofReal (by positivity)] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq (by ring))
  have hα : 0 < (a A K)/κ := div_pos hb (by linarith)
  have hI := (initial_fisher hFd hb₁' hα hFsc hFmode hFLip).2
  change I0 ≤ 20*(d:ℝ) at hI
  have hI0 : 0 ≤ I0 := integral_nonneg fun _ => sq_nonneg _
  have hH0 : 0 ≤ H0.toReal := ENNReal.toReal_nonneg
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hdL : (d:ℝ) ≤ (d:ℝ)*(L:ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL' (by positivity : 0 ≤ (d:ℝ))
  refine ⟨hHe,hfin,hH,hI,?_,?_,initial_second_moment.2⟩
  · unfold V0
    positivity
  · unfold V0
    linarith only [hH,hI,hdL]

end
end ColdStartV13.ModerateInitializationBudget
