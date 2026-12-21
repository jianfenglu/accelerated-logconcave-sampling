import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticVariance

/-! Two actual averages used to pass from the pointwise current comparison
to the deterministic recurrence of the averaged energy. -/
namespace ColdStartV13.KineticAverages
open ColdStartV13.Lyapunov ColdStartV13.KineticVariance
open MeasureTheory Set Filter
open scoped MeasureTheory
noncomputable section

private theorem avg_const {T c : ℝ} (hT : T ≠ 0) : avg T (fun _ => c) = c := by
  unfold avg
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm, mul_div_cancel_right₀ _ hT]

private theorem avg_mono {T : ℝ} (hT : 0 < T) {f g : ℝ→ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T)
    (h : ∀ u ∈ Icc 0 T, f u ≤ g u) :
    avg T f ≤ avg T g :=
  div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on hT.le hf hg h) hT.le

private theorem avg_add {T : ℝ} {f g : ℝ→ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T) :
    avg T (fun u => f u + g u) = avg T f + avg T g := by
  unfold avg
  rw [intervalIntegral.integral_add hf hg,add_div]

private theorem avg_sub {T : ℝ} {f g : ℝ→ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T) :
    avg T (fun u => f u - g u) = avg T f - avg T g := by
  unfold avg
  rw [intervalIntegral.integral_sub hf hg,sub_div]

private theorem avg_mul_left {T c : ℝ} {f : ℝ→ℝ} :
    avg T (fun u => c*f u) = c*avg T f := by
  unfold avg
  rw [intervalIntegral.integral_const_mul,mul_div_assoc]

private theorem shifted_integrable {T δ C : ℝ} {q : ℝ→ℝ} (hT : 0 < T) (hδ : 0 ≤ δ)
    (hM : Measurable q) (hC : ∀ u ∈ Icc 0 (T+δ), |q u| ≤ C) :
    IntervalIntegrable (fun u => q (u+δ)) volume 0 T := by
  refine (intervalIntegrable_const (c:=C)).mono_fun'
    (hM.comp (measurable_id.add_const _)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
  rw [uIoc_of_le hT.le] at hu
  exact hC (u+δ) ⟨add_nonneg hu.1.le hδ,by linarith only [hu.2]⟩

/-- Average a pointwise current bound over the *actual* uniform smoothing
interval. The only loss in replacing the shifted input current is the
explicit 3ξ sup bound for the two boundary slivers and refresh factor. -/
theorem fixed_length_average {q qout D V : ℝ→ℝ} {ell ξ b C hx D₁ B : ℝ}
    (hell : 0 < ell) (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1) (hb : ell/2 ≤ b ∧ b ≤ ell)
    (hM : Measurable q) (hC : ∀ u ∈ Icc 0 (ell^2/ξ+b^2), |q u| ≤ C)
    (hqout : IntervalIntegrable qout volume 0 (ell^2/ξ))
    (hD : IntervalIntegrable D volume 0 (ell^2/ξ))
    (hV : IntervalIntegrable V volume 0 (ell^2/ξ))
    (hP : ∀ u ∈ Icc 0 (ell^2/ξ),
      qout u-refresh ξ*q (u+b^2) ≤ -hx/8+D₁/2+3*D u/2+B+V u) :
    avg (ell^2/ξ) qout - avg (ell^2/ξ) q ≤
      -hx/8+D₁/2+3*avg (ell^2/ξ) D/2+B+avg (ell^2/ξ) V+3*ξ*C := by
  let T := ell^2/ξ
  have hT : 0 < T := by dsimp [T]; positivity
  have hQ := shifted_integrable (δ:=b^2) hT (sq_nonneg b) hM hC
  have hCst : IntervalIntegrable (fun _ : ℝ => -hx/8+D₁/2+B) volume 0 T := intervalIntegrable_const
  have hD' : IntervalIntegrable (fun u => (3/2:ℝ)*D u) volume 0 T := hD.const_mul _
  have hG := avg_mono hT (hqout.sub (hQ.const_mul (refresh ξ))) ((hCst.add hD').add hV)
    (g:=fun u => (-hx/8+D₁/2+B)+(3/2:ℝ)*D u+V u)
    (fun u hu => by linarith only [hP u hu])
  change avg T (fun u => qout u-refresh ξ*q (u+b^2)) ≤ _ at hG
  rw [avg_sub hqout (hQ.const_mul _),avg_mul_left,
    avg_add (hCst.add hD') hV,avg_add hCst hD',avg_const hT.ne',avg_mul_left] at hG
  have hS := (abs_le.mp (physical_avg_shift hell hξ hξ₁ hb hM hC)).2
  linarith only [hG,hS]

/-- In v13 the distribution over the sampled physical lengths may be
arbitrary here. Integrability is explicit; conditional heat losses and
Fisher errors are integrated instead of assumed as averaged consequences. -/
theorem average_lengths {S : Type*} [MeasurableSpace S] (ν : Measure S)
    [IsProbabilityMeasure ν] {qout D₁ D₂ gap FI G Kout : S→ℝ}
    {q ξ hx k C R : ℝ}
    (hQ : Integrable qout ν) (hA : Integrable D₁ ν) (hD : Integrable D₂ ν)
    (hB : Integrable gap ν) (hV : Integrable FI ν)
    (hG : Integrable G ν) (hK : Integrable Kout ν)
    (hShift : ξ*C ≤ 2*Real.sqrt (hx*k))
    (hPoint : ∀ᵐ s ∂ν, qout s-q ≤ -hx/8+D₁ s/2+3*D₂ s/2+gap s+FI s+3*ξ*C)
    (hHeat : ∀ᵐ s ∂ν, ξ*D₂ s ≤ 6*G s)
    (hFisher : ∀ᵐ s ∂ν, ξ*FI s ≤ 256*R)
    (hMomentum : ∀ᵐ s ∂ν, ξ*Kout s ≤ G s) :
    ((∫ s, qout s ∂ν)-q ≤ -hx/8+(∫ s, D₁ s ∂ν)/2+3*(∫ s, D₂ s ∂ν)/2+
      (∫ s, gap s ∂ν)+(∫ s, FI s ∂ν)+6*Real.sqrt (hx*k)) ∧
    ξ*(∫ s, D₂ s ∂ν) ≤ 6*(∫ s, G s ∂ν) ∧
    ξ*(∫ s, FI s ∂ν) ≤ 256*R ∧
    ξ*(∫ s, Kout s ∂ν) ≤ ∫ s, G s ∂ν := by
  have hqi : Integrable (fun s => qout s-q) ν := hQ.sub (integrable_const _)
  have hAi := hA.div_const (2:ℝ)
  have hDi := (hD.const_mul (3:ℝ)).div_const (2:ℝ)
  have hci : Integrable (fun s => -hx/8+D₁ s/2+3*D₂ s/2+gap s+FI s+3*ξ*C) ν :=
    (((((integrable_const _).add hAi).add hDi).add hB).add hV).add (integrable_const _)
  have h := integral_mono_ae hqi hci hPoint
  have addI {f g : S→ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
      (∫ s, f s+g s ∂ν) = (∫ s, f s ∂ν)+(∫ s, g s ∂ν) := integral_add hf hg
  have ha₀ : Integrable (fun _ : S => -hx/8) ν := integrable_const _
  have ha₁ : Integrable (fun s : S => -hx/8+D₁ s/2) ν := ha₀.add hAi
  have ha₂ : Integrable (fun s : S => -hx/8+D₁ s/2+3*D₂ s/2) ν := ha₁.add hDi
  have ha₃ : Integrable (fun s : S => -hx/8+D₁ s/2+3*D₂ s/2+gap s) ν := ha₂.add hB
  have ha₄ : Integrable (fun s : S => -hx/8+D₁ s/2+3*D₂ s/2+gap s+FI s) ν := ha₃.add hV
  rw [integral_sub hQ (integrable_const _),addI ha₄ (integrable_const _),
    addI ha₃ hV,addI ha₂ hB,addI ha₁ hDi,addI ha₀ hAi,integral_div,integral_div,integral_const_mul] at h
  have hDiEq : (∫ s, 3*D₂ s/2 ∂ν) = 3*(∫ s, D₂ s ∂ν)/2 := by
    rw [integral_div,integral_const_mul]
  simp only [integral_const,probReal_univ,one_smul] at h
  try rw [hDiEq] at h
  have h₂ := integral_mono_ae (hD.const_mul ξ) (hG.const_mul (6:ℝ)) hHeat
  have h₃ := integral_mono_ae (hV.const_mul ξ) (integrable_const _) hFisher
  have h₄ := integral_mono_ae (hK.const_mul ξ) hG hMomentum
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul] at h₂ h₃ h₄
  exact ⟨by linarith only [h,hShift],h₂,h₃,h₄⟩

end
end ColdStartV13.KineticAverages

#assert_standard_axioms ColdStartV13.KineticAverages.fixed_length_average
#assert_standard_axioms ColdStartV13.KineticAverages.average_lengths
#print axioms ColdStartV13.KineticAverages.fixed_length_average
#print axioms ColdStartV13.KineticAverages.average_lengths
