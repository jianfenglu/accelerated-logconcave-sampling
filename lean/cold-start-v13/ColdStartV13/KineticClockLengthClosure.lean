import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticRandomAveragedClosure
import ColdStartV13.KineticVarianceWindow
import ColdStartV13.KineticHistoryCurrentIntegrability
import ColdStartV13.KineticHistoryVarianceAverage

/-! One variance average followed by the length average. Boundedness,
measurability, and L¹ estimates are discharged from the real entropy
budget, so individual variance-window integrability is not assumed. -/
namespace ColdStartV13.KineticClockLengthClosure
open MeasureTheory Set Filter
open ColdStartV13.Lyapunov ColdStartV13.KineticVariance
open ColdStartV13.KineticVarianceWindow ColdStartV13.KineticVarianceAvgNorm
open ColdStartV13.KineticRandomAveragedClosure ColdStartV13.KineticRandomNormalization
open ColdStartV13.KineticHistoryCurrentIntegrability ColdStartV13.KineticHistoryVarianceAverage
open scoped MeasureTheory
noncomputable section

variable {S : Type*} [MeasurableSpace S]

/-- The scalar length conditional theorem, with one actual scalar variance
window for both input and output clocks. The physical instantiation supplies
the four measured source comparisons, not a Lyapunov or averaged-current estimate. -/
theorem close_length_clock (ν : Measure S) [IsProbabilityMeasure ν]
    {q : ℝ→ℝ} {qo D : S×ℝ→ℝ}
    {b As Hxout Kout Rout B HsharpOut : S→ℝ}
    {ell ξ eps hx k I Hsharp d e : ℝ}
    (hell : 0 < ell) (hell₁ : ell ≤ 1/32)
    (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1)
    (heps : eps^2 ≤ ξ/524288) (hd : 0 ≤ d) (hds : d ≤ eps^4) (he : ξ*e ≤ eps^2)
    (hhx : 0 ≤ hx) (hk : 0 ≤ k) (hI : 0 ≤ I)
    (hM : Measurable q) (hMO : Measurable qo) (hMD : Measurable D)
    (hbM : Measurable b)
    (hXM : Measurable Hxout) (hKM : Measurable Kout) (hSharpM : Measurable HsharpOut)
    (hAL : Integrable As ν) (hBL : Integrable B ν)
    (hb : ∀ᵐ s ∂ν, ell/2 ≤ b s ∧ b s ≤ ell)
    (hB₀ : ∀ᵐ s ∂ν, 0 ≤ B s)
    (hX₀ : ∀ᵐ s ∂ν, 0 ≤ Hxout s)
    (hK₀ : ∀ᵐ s ∂ν, 0 ≤ Kout s)
    (hR₀ : ∀ᵐ s ∂ν, 0 ≤ Rout s)
    (hRG : ∀ᵐ s ∂ν, Rout s ≤ As s-(Hxout s+Kout s))
    (hKR : ∀ᵐ s ∂ν, ξ*Kout s ≤ Rout s)
    (hSharpLo : ∀ᵐ s ∂ν, (Kout s+Rout s)/4 ≤ HsharpOut s-Hxout s)
    (hSharpHi : ∀ᵐ s ∂ν, HsharpOut s-Hxout s ≤ 2*(Kout s+Rout s))
    (hQ : ∀ v ≥ 0, ξ*|q v| ≤ 2*Real.sqrt ((hx+d)*k))
    (hQout : ∀ᵐ s ∂ν, ∀ u ≥ 0, ξ*|qo (s,u)| ≤ 2*Real.sqrt ((Hxout s+d)*Kout s))
    (hD : ∀ᵐ s ∂ν, ∀ u ∈ Icc 0 (ell^2/ξ), 0 ≤ D (s,u) ∧
      ξ*D (s,u) ≤ 6*(As s-(Hxout s+Kout s)))
    (hP : ∀ᵐ s ∂ν, ∀ u ∈ Icc 0 (ell^2/ξ),
      qo (s,u)-refresh ξ*q (u+(b s)^2) ≤
        -hx/8+(As s-hx)/2+3*D (s,u)/2+B s+(u+(b s)^2)*I+e)
    (hLower : (k+(ell^2/128*I+ξ*k))/4 ≤ Hsharp-hx)
    (hUpper : Hsharp-hx ≤ 2*(k+(ell^2/128*I+ξ*k))) :
    let T := ell^2/ξ
    let R := ell^2/128*I+ξ*k
    let G := fun s => As s-(Hxout s+Kout s)
    let Qi := normalizedCurrent ξ hx k (avg T q)
    let Qo := fun s => normalizedCurrent ξ (Hxout s) (Kout s) (avg T (fun u => qo (s,u)))
    (∫ s, HsharpOut s ∂ν)-Hsharp+(R+(∫ s, G s ∂ν))/4+
      ξ*(∫ s, B s ∂ν) ≤ eps^2*(1+(hx+k)) →
      Integrable Qo ν ∧ Integrable HsharpOut ν ∧
      (Hsharp/2 ≤ energy ξ Hsharp Qi ∧ energy ξ Hsharp Qi ≤ 2*Hsharp) ∧
      (∫ s, energy ξ (HsharpOut s) (Qo s) ∂ν) ≤
        (1-ξ/131072)*energy ξ Hsharp Qi+2*eps^2 := by
  intro T R G Qi Qo hdrop
  have hT : 0 < T := div_pos (sq_pos_of_pos hell) hξ
  have hReg : ξ*k ≤ R := by
    unfold R
    linarith only [show 0 ≤ ell^2/128*I by positivity]
  have hG₀ : ∀ᵐ s ∂ν, 0 ≤ G s := by
    filter_upwards [hR₀,hRG] with s h₀ hh
    exact h₀.trans hh
  have hXK : ∀ᵐ s ∂ν, 0 ≤ Hxout s ∧ 0 ≤ Kout s ∧ Hxout s+Kout s ≤ As s := by
    filter_upwards [hX₀,hK₀,hG₀] with s h₀ h₁ h₂
    exact ⟨h₀,h₁,sub_nonneg.mp h₂⟩
  have hXL : Integrable Hxout ν := by
    apply hAL.mono' hXM.aestronglyMeasurable
    filter_upwards [hXK] with s hs
    rw [Real.norm_eq_abs,abs_of_nonneg hs.1]
    linarith only [hs.2.1,hs.2.2]
  have hKL : Integrable Kout ν := by
    apply hAL.mono' hKM.aestronglyMeasurable
    filter_upwards [hXK] with s hs
    rw [Real.norm_eq_abs,abs_of_nonneg hs.2.1]
    linarith only [hs.1,hs.2.2]
  have hGL : Integrable G ν := hAL.sub (hXL.add hKL)
  have hSL : Integrable HsharpOut ν := by
    apply (hAL.const_mul 2).mono' hSharpM.aestronglyMeasurable
    filter_upwards [hX₀,hK₀,hR₀,hRG,hSharpLo,hSharpHi] with s hx' hk' hR' hRG' hLo hHi
    have hn : 0 ≤ HsharpOut s := by linarith
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    linarith
  let C := 2*Real.sqrt ((hx+d)*k)/ξ
  have hCeq : ξ*C = 2*Real.sqrt ((hx+d)*k) := by unfold C; exact mul_div_cancel₀ _ hξ.ne'
  have hQC : ∀ u ≥ 0, |q u| ≤ C := by
    intro u hu
    exact (le_div_iff₀ hξ).2 (by simpa only [mul_comm] using hQ u hu)
  have hQi : |ξ*avg T q| ≤ 2*Real.sqrt ((hx+d)*k) :=
    (avg_current_bound hT hξ (fun u hu => hQ u hu.1)).2.2
  let Qbar := fun s => avg T (fun u => qo (s,u))
  let Dbar := fun s => avg T (fun u => D (s,u))
  let Vbar := fun s => avg T (fun u => (u+(b s)^2)*I)
  have hQbarM : Measurable Qbar := measurable_history_avg hMO hT.le
  have hDbarM : Measurable Dbar := measurable_history_avg hMD hT.le
  have hVbarM : Measurable Vbar := by
    have hVMeas : Measurable (fun z : S×ℝ => (z.2+(b z.1)^2)*I) := by fun_prop
    exact measurable_history_avg hVMeas hT.le
  have hQbar : ∀ᵐ s ∂ν, |ξ*Qbar s| ≤ 2*Real.sqrt ((Hxout s+d)*Kout s) := by
    filter_upwards [hQout] with s hs
    exact (avg_current_bound hT hξ (fun u hu => hs u hu.1)).2.2
  have hQbarL := history_current_integrable ν hξ hd hQbarM hXL hKL hX₀ hK₀ hQbar
  have hQoL := normalized_history_current_integrable ν hξ hQbarM hXM hKM hXL hKL hX₀ hK₀
  have hVar : ∀ᵐ s ∂ν,
      (Qbar s-avg T q ≤ -hx/8+(As s-hx)/2+3*Dbar s/2+B s+Vbar s+3*ξ*C+e) ∧
      0 ≤ Dbar s ∧ ξ*Dbar s ≤ 6*G s ∧ 0 ≤ Vbar s ∧ ξ*Vbar s ≤ 256*R := by
    filter_upwards [hb,hQout,hD,hP] with s hbs hq hD' hPoint
    have hqo : Measurable (fun u => qo (s,u)) := hMO.comp (measurable_const.prodMk measurable_id)
    have hdM : Measurable (fun u => D (s,u)) := hMD.comp (measurable_const.prodMk measurable_id)
    have hvM : Measurable (fun u => (u+(b s)^2)*I) := by fun_prop
    have hqoC (u : ℝ) (hu : u ∈ Icc 0 T) : |qo (s,u)| ≤ 2*Real.sqrt ((Hxout s+d)*Kout s)/ξ :=
      (le_div_iff₀ hξ).2 (by simpa only [mul_comm] using hq u hu.1)
    have hvC (u : ℝ) (hu : u ∈ Icc 0 T) : 0 ≤ (u+(b s)^2)*I ∧ ξ*((u+(b s)^2)*I) ≤ 256*R := by
      have hh := (variance_bounds hξ hξ₁ hell.le hell₁ hbs hu.2).2.1
      have hr : ell^2*I ≤ 128*R := by
        unfold R
        linarith only [mul_nonneg hξ.le hk]
      exact ⟨mul_nonneg (add_nonneg hu.1 (sq_nonneg _)) hI,fisherLoss hI hh hr⟩
    exact fixed_length_average_of_bounds hell hξ hξ₁ hbs hM hqo hdM hvM
      (fun u hu => hQC u hu.1) hqoC hD' hvC hPoint
  have hDL : Integrable Dbar ν := by
    apply (hGL.const_mul 6 |>.div_const ξ).mono' hDbarM.aestronglyMeasurable
    filter_upwards [hVar] with s hs
    rw [Real.norm_eq_abs,abs_of_nonneg hs.2.1]
    exact (le_div_iff₀ hξ).2 (by simpa only [mul_comm] using hs.2.2.1)
  have hVL : Integrable Vbar ν := by
    apply (integrable_const (256*R/ξ)).mono' hVbarM.aestronglyMeasurable
    filter_upwards [hVar] with s hs
    rw [Real.norm_eq_abs,abs_of_nonneg hs.2.2.2.1]
    exact (le_div_iff₀ hξ).2 (by simpa only [mul_comm] using hs.2.2.2.2)
  have hEntropy : ∀ᵐ s ∂ν, As s-hx ≤ G s+Kout s+HsharpOut s-hx := by
    filter_upwards [hSharpLo,hK₀,hR₀] with s hlo hk' hR'
    unfold G
    linarith
  have hMo : ∀ᵐ s ∂ν, ξ*Kout s ≤ G s := by
    filter_upwards [hKR,hRG] with s h₁ h₂
    exact h₁.trans h₂
  have hS : Step ξ eps hx k R (∫ s, G s ∂ν) (∫ s, B s ∂ν)
      Hsharp (∫ s, HsharpOut s ∂ν) Qi := by
    refine ⟨hξ,hξ₁,hhx,hk,integral_nonneg_of_ae hG₀,integral_nonneg_of_ae hB₀,
      hReg,hLower,hUpper,hdrop,?_⟩
    exact normalized_current_bound hξ hhx hk
  have hClose := contract_of_fibre_randomized ν hS heps he hd hds hQbarL
    (hAL.sub (integrable_const hx)) hDL hBL hVL hGL hKL hSL hX₀ hK₀ hXM hKM hQbarM
    hQi hQbar hCeq.le
    (hVar.mono (fun _ hs => hs.1)) (hVar.mono (fun _ hs => hs.2.2.1))
    (hVar.mono (fun _ hs => hs.2.2.2.2)) hMo hEntropy
  have hEq : (∫ s, energy ξ (HsharpOut s) (Qo s) ∂ν) =
      energy ξ (∫ s, HsharpOut s ∂ν) (∫ s, Qo s ∂ν) := by
    unfold energy
    rw [integral_add hSL ((hQoL.const_mul ξ).div_const 2048),integral_div,integral_const_mul]
  rw [hEq]
  exact ⟨hQoL,hSL,hClose.1,hClose.2⟩

end
end ColdStartV13.KineticClockLengthClosure

#print axioms ColdStartV13.KineticClockLengthClosure.close_length_clock

#assert_standard_axioms ColdStartV13.KineticClockLengthClosure.close_length_clock
