import ColdStartV13.StandardAxiomAudit
import ColdStartV13.ModerateComparisonMoment
import ColdStartV13.Lyapunov
import ColdStartV13.ModerateFinalBudget
import ColdStartV13.Precision

/-!
# Uniform comparison-chain moment bound on the selected schedule

Actual conditional phase laws are assembled by a probability kernel.
Only the positive-step Lyapunov inequality and entropy domination
remain as upstream hypotheses. No globally simultaneous success event
or deterministic substitute for random past lengths is used.
-/
namespace ColdStartV13.ModerateComparisonMomentUniform

open Set Filter MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.ModerateComparisonMoment ColdStartV13.GibbsCurvature ColdStartV13.HeatTail
open ColdStartV13.Precision
open scoped NNReal ENNReal ProbabilityTheory RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {Y : Type*} [MeasurableSpace Y]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem phaseMoment2_comp (h : Measure Y) [IsProbabilityMeasure h]
    (K : Kernel Y (E × E)) [IsMarkovKernel K] :
    phaseMoment2 (K ∘ₘ h) = ∫⁻ y, phaseMoment2 (K y) ∂h := by
  have hM : Measurable (fun w : E × E => ENNReal.ofReal (‖w.1‖^2+‖w.2‖^2)) := by fun_prop
  unfold phaseMoment2
  rw [← Measure.snd_compProd,Measure.snd]
  rw [lintegral_map hM measurable_snd]
  change (∫⁻ w, (fun w : Y × (E × E) => ENNReal.ofReal (‖w.2.1‖^2+‖w.2.2‖^2)) w ∂h ⊗ₘ K) = _
  have hh : Measurable (fun w : Y × (E × E) => ENNReal.ofReal (‖w.2.1‖^2+‖w.2.2‖^2)) := hM.comp measurable_snd
  exact Measure.lintegral_compProd hh

theorem mixed_source_moment_bound [CompleteSpace E] [Nontrivial E]
    (h : Measure Y) [IsProbabilityMeasure h] (K : Kernel Y (E × E)) [IsMarkovKernel K]
    {F : E → ℝ} (hF : Differentiable ℝ F) {a : ℝ≥0} (ha : 0 < a) {κ : ℝ} (hκ : 1 ≤ κ)
    (hSC : StrongConvexOn univ ((a:ℝ)/κ) F) (hmode : ∀ x, F 0 ≤ F x)
    (hLip : LipschitzWith a (gradient F))
    (hMem : ∀ᵐ y ∂h, MemLp (id : E → E) 2 (K y).fst ∧ MemLp (id : E → E) 2 (K y).snd)
    {B : ℝ} (hB : 0 ≤ B)
    (hH : (∫⁻ y, klDiv (K y) ((heatLaw (gibbs F) 1).prod (stdGaussian E)) ∂h) ≤
      ENNReal.ofReal B) :
    let m := (a:ℝ)/(κ+a)
    Integrable (fun w : E × E => ‖w.1‖^2+‖w.2‖^2) (K ∘ₘ h) ∧
    (∫ w : E × E, (‖w.1‖^2+‖w.2‖^2) ∂(K ∘ₘ h)) ≤
      (8*B+4*(Module.finrank ℝ E:ℝ))/m := by
  intro m
  let μ := heatLaw (gibbs F) 1
  let ρ := μ.prod (stdGaussian E)
  let H := fun y => klDiv (K y) ρ
  let c := (8:ℝ≥0∞)/(ENNReal.ofReal m)
  let D : ℝ := Module.finrank ℝ E
  let C := ENNReal.ofReal (4*D/m)
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hm : 0 < m := by
    unfold m
    exact div_pos ha' (by linarith)
  have hc : c ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by positivity)
  have hC (x : Y) : (8:ℝ≥0∞)*(H x/ENNReal.ofReal m)+C = C+c*H x := by
    unfold c
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_assoc,mul_comm (H x),← mul_assoc,add_comm]
  have hpoint : ∀ᵐ y ∂h, phaseMoment2 (K y) ≤ C+c*H y := by
    filter_upwards [hMem] with y hy
    exact (source_phase_moment2_le_entropy (K y) hF ha hκ hSC hmode hLip hy.1 hy.2).trans_eq (hC y)
  have hS : phaseMoment2 (K ∘ₘ h) ≤ ENNReal.ofReal ((8*B+4*D)/m) := by
    rw [phaseMoment2_comp]
    calc
      _ ≤ ∫⁻ y, C+c*H y ∂h := lintegral_mono_ae hpoint
      _ = C+c*(∫⁻ y, H y ∂h) := by
        rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
          lintegral_const_mul' _ _ hc]
      _ ≤ C+c*ENNReal.ofReal B := by gcongr
      _ = _ := by
        have hce : c = ENNReal.ofReal (8/m) := by
          unfold c
          rw [ENNReal.ofReal_div_of_pos hm,ENNReal.ofReal_ofNat]
        unfold C
        rw [hce,← ENNReal.ofReal_mul (by positivity : 0 ≤ 8/m),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have htop : phaseMoment2 (K ∘ₘ h) ≠ ⊤ := ne_of_lt (hS.trans_lt ENNReal.ofReal_lt_top)
  have hi := (lintegral_ofReal_ne_top_iff_integrable (f := fun w : E × E => ‖w.1‖^2+‖w.2‖^2)
    (by fun_prop) (Eventually.of_forall fun _ => by positivity)).1 htop
  have heq : phaseMoment2 (K ∘ₘ h) = ENNReal.ofReal
      (∫ w : E × E, (‖w.1‖^2+‖w.2‖^2) ∂(K ∘ₘ h)) :=
    (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => by positivity)).symm
  have hSm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
  rw [heq,ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity),
    ENNReal.toReal_ofReal (by positivity)] at hSm
  exact ⟨hi,hSm⟩

/-- The scalar iteration is imported. On the exact selected parameters
the additive error contributes at most one uniformly at every time,
not just at the final step. -/
theorem selected_all_energy {A cutoff d : ℕ} {κ ε : ℝ} {V : ℕ → ℝ}
    (hAB : 16*(cutoff+10) ≤ A) (hA20 : 20 ≤ A) (hd : 1 ≤ d)
    (hκ : 1 ≤ κ) (hκu : κ ≤ size d ε ^ cutoff)
    (hV : 0 ≤ V 0) :
    let s := depthExponent A (size d ε)
    let K := 2^s
    let L := bits A K s
    let e := ε₀ A K
    let θ := ξ A K κ
    V 0 ≤ 4*(d:ℝ)*(L:ℝ) →
    (∀ n, V (n+1) ≤ (1-θ/131072)*V n + 2*e^2) →
    ∀ n, V n ≤ 5*(d:ℝ)*(L:ℝ) := by
  intro s K L e θ hV0 hRec n
  obtain ⟨hAK,_,_,_,_,heDy,hgrowth⟩ := selected_small_growth (d:=d) hAB (by linarith) hκu
  change A^2 ≤ K at hAK
  have hK : 1 ≤ K := Nat.one_le_pow s 2 (by decide)
  have hK16 : 16 ≤ K := by nlinarith only [hA20,hAK]
  have hs := exponent_ge_four hK16 (s:=s) rfl
  have hL : 20 ≤ L := by
    change 20 ≤ K^2*(s*A)
    have hks : 1 ≤ K^2*s := by
      have hp : 0 < K^2*s := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      omega
    calc
      _ ≤ A := hA20
      _ ≤ K^2*s*A := by simpa only [one_mul] using Nat.mul_le_mul_right A hks
      _ = _ := by ring
  have he : 0 < e := ε₀_pos hK
  have heSmall : e ≤ (262144:ℝ)⁻¹ := by
    rw [show e = ((2:ℝ)^L)⁻¹ from heDy]
    apply inv_anti₀ (by norm_num)
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 18 ≤ L by omega)
    norm_num at h
    exact h
  have he₁ : e ≤ 1 := heSmall.trans (by norm_num)
  have hm : 0 < m A K κ := m_pos hK (by linarith)
  have ha : 0 < a A K := a_pos hK
  have hm₁ : m A K κ ≤ 1 := by
    unfold m
    exact (div_le_one (by linarith)).2 (by linarith)
  have hθ : 0 < θ := by
    change 0 < (1/32:ℝ)*√(m A K κ)
    positivity
  have hθ₁ : θ ≤ 1 := by
    have hh := Real.sqrt_le_sqrt hm₁
    rw [Real.sqrt_one] at hh
    change (1/32:ℝ)*√(m A K κ) ≤ 1
    linarith only [hh]
  let N := steps A K s κ
  have ht : (A:ℝ)*(L:ℝ) ≤ (N:ℝ)*θ := by
    apply (div_le_iff₀ hθ).1
    exact Nat.le_ceil _
  have hAc : (1:ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
  have hLc : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hAL : (1:ℝ) ≤ (A:ℝ)*(L:ℝ) := one_le_mul_of_one_le_of_one_le hAc hLc
  have hInv : θ⁻¹ ≤ (N:ℝ) := (inv_le_iff_one_le_mul₀ hθ).2 (hAL.trans ht)
  have hg := ColdStartV13.ModerateFinalBudget.small_growth_inverse_sqrt he he₁ hgrowth
  change (N:ℝ)+_ ≤ (√e)⁻¹ at hg
  have hInv' : θ⁻¹ ≤ (√e)⁻¹ :=
    hInv.trans (by linarith only [hg,Real.sqrt_nonneg ((d:ℝ)*L/m A K κ)])
  have hw : 0 < √e := Real.sqrt_pos.2 he
  have hw1 : √e ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt he₁
  have hn : 2*e^2/(θ/131072) ≤ 1 := by
    calc
      _ = (262144*e^2)*θ⁻¹ := by ring
      _ ≤ (262144*e^2)*(√e)⁻¹ := mul_le_mul_of_nonneg_left hInv' (by positivity)
      _ = 262144*e*√e := by
        let t := √e
        have ht : t^2 = e := Real.sq_sqrt he.le
        change 262144*e^2*t⁻¹ = 262144*e*t
        rw [← ht]
        field_simp [show t ≠ 0 from hw.ne']
      _ ≤ 262144*e := mul_le_of_le_one_right (by positivity) hw1
      _ ≤ 1 := by linarith only [heSmall]
  have hR := ColdStartV13.Lyapunov.iterate (V:=V) (rate:=θ/131072)
    (noise:=2*e^2) (by positivity) (by linarith only [hθ₁]) (by positivity) hV hRec n
  have hExp : Real.exp (-(n:ℝ)*(θ/131072)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdL : (1:ℝ) ≤ (d:ℝ)*(L:ℝ) := one_le_mul_of_one_le_of_one_le hd' hLc
  have hh := mul_le_of_le_one_left hV hExp
  nlinarith only [hR,hV0,hn,hh,hdL]

/-- Actual positive-step mixture of all conditioning histories. The
upstream analytic inputs are (i) square integrability of each comparison
kernel's two coordinates, (ii) conditional entropy domination by the
mean Lyapunov value, and (iii) its recurrence. The source's exact
selected scale and time count are enforced. -/
theorem selected_uniform_comparison_moments [CompleteSpace E] [Nontrivial E]
    (hist : ℕ → Measure Y) (step : ℕ → Kernel Y (E × E))
    (histProb : ∀ n, IsProbabilityMeasure (hist n))
    (stepMarkov : ∀ n, IsMarkovKernel (step n))
    {F : E → ℝ} (hF : Differentiable ℝ F) {A cutoff : ℕ} {κ ε : ℝ} {V : ℕ → ℝ}
    (hAB : 16*(cutoff+10) ≤ A) (hA20 : 20 ≤ A)
    (hd : 1 ≤ Module.finrank ℝ E) (hκ : 1 ≤ κ)
    (hκu : κ ≤ size (Module.finrank ℝ E) ε ^ cutoff) (hV : 0 ≤ V 0) :
    let d := Module.finrank ℝ E
    let s := depthExponent A (size d ε)
    let K := 2^s
    let L := bits A K s
    let e := ε₀ A K
    let θ := ξ A K κ
    let m := Precision.m A K κ
    let ρ := (heatLaw (gibbs F) 1).prod (stdGaussian E)
    let b : ℝ≥0 := ⟨a A K, (a_pos (Nat.one_le_pow s 2 (by decide))).le⟩
    StrongConvexOn univ ((b:ℝ)/κ) F →
    (∀ x, F 0 ≤ F x) →
    LipschitzWith b (gradient F) →
    (V 0 ≤ 4*(d:ℝ)*(L:ℝ)) →
    (∀ n, V (n+1) ≤ (1-θ/131072)*V n + 2*e^2) →
    (∀ n, ∀ᵐ y ∂hist n, MemLp (id : E → E) 2 (step n y).fst ∧
      MemLp (id : E → E) 2 (step n y).snd) →
    (∀ n, (∫⁻ y, klDiv (step n y) ρ ∂hist n) ≤ ENNReal.ofReal (8*V n)) →
    ∀ n, Integrable (fun w : E×E => ‖w.1‖^2+‖w.2‖^2) (step n ∘ₘ hist n) ∧
      (∫ w : E × E, (‖w.1‖^2+‖w.2‖^2) ∂(step n ∘ₘ hist n)) ≤
        324*(d:ℝ)*(L:ℝ)/m := by
  intro d s K L e θ m ρ b hsc hmode hLip hV0 hRec hMem hH n
  let : IsProbabilityMeasure (hist n) := histProb n
  let : IsMarkovKernel (step n) := stepMarkov n
  have hVn := selected_all_energy hAB hA20 hd hκ hκu hV hV0 hRec n
  have hHb : (∫⁻ y, klDiv (step n y) ρ ∂hist n) ≤ ENNReal.ofReal (40*(d:ℝ)*(L:ℝ)) :=
    (hH n).trans (ENNReal.ofReal_le_ofReal (by linarith only [hVn]))
  have hb : 0 < b := by exact_mod_cast (a_pos (A:=A) (Nat.one_le_pow s 2 (by decide)))
  have hm : 0 < m := m_pos (Nat.one_le_pow s 2 (by decide)) (by linarith only [hκ])
  obtain ⟨hI,hB⟩ := mixed_source_moment_bound (hist n) (step n) hF hb hκ hsc hmode hLip
    (hMem n) (by positivity : 0 ≤ 40*(d:ℝ)*(L:ℝ)) hHb
  refine ⟨hI,hB.trans ?_⟩
  have hLs : (1:ℝ) ≤ L := by
    have hK : 1 ≤ K := Nat.one_le_pow s 2 (by decide)
    have hSel : A^2 ≤ K := (selected_fit A (size d ε)).1
    have hK16 : 16 ≤ K := by nlinarith only [hSel,hA20]
    have hs := exponent_ge_four hK16 (s:=s) rfl
    have hA : 1 ≤ A := by omega
    have hpos : 0 < L := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos (by omega) (by omega))
    exact_mod_cast hpos
  apply (div_le_div_iff_of_pos_right hm).2
  have hdL : (d:ℝ) ≤ (d:ℝ)*(L:ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hLs (by positivity : 0 ≤ (d:ℝ))
  change 8*(40*(d:ℝ)*(L:ℝ))+4*(d:ℝ) ≤ 324*(d:ℝ)*(L:ℝ)
  nlinarith only [hdL]


end
end ColdStartV13.ModerateComparisonMomentUniform

#assert_standard_axioms ColdStartV13.ModerateComparisonMomentUniform.mixed_source_moment_bound
#assert_standard_axioms ColdStartV13.ModerateComparisonMomentUniform.selected_all_energy
