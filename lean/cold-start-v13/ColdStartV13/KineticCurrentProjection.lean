import ColdStartV13.OUMarkov
import ColdStartV13.KineticCurrentNorm

/-! The exact Gaussian-observation testing step in the v13 current. -/
namespace ColdStartV13.KineticCurrentProjection
open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open ColdStartV13.OUMarkov ColdStartV13.OUProjection ColdStartV13.KineticCurrentNorm
open scoped RealInnerProductSpace ENNReal MeasureTheory
noncomputable section
variable {Ω N S T E : Type*} [mΩ : MeasurableSpace Ω] [mN : MeasurableSpace N]
    [mS : MeasurableSpace S] [MeasurableSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For a displacement depending only on the observed position and fresh
independent noise, only the momentum conditional on the original position
contributes to the expected pairing. The noise law here can be Gaussian
or any other independent law. -/
theorem current_tested_projection {μ : Measure Ω} {ν : Measure N}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Ω→S} (hY : Measurable Y) {step : S×N→T} (hstep : Measurable step)
    {p : Ω→E} (hp : MemLp p 2 μ) {d : T→E} (hdM : StronglyMeasurable d)
    (hd : MemLp (fun z : Ω×N => d (step (Y z.1,z.2))) 2 (μ.prod ν)) :
    (∫ z : Ω×N, inner ℝ (d (step (Y z.1,z.2))) (p z.1) ∂(μ.prod ν)) =
      ∫ z : Ω×N, inner ℝ (d (step (Y z.1,z.2))) ((μ[p | mS.comap Y]) z.1) ∂(μ.prod ν) := by
  let σ := μ.prod ν
  let m := mS.comap Y
  let k := m.prod mN
  let : MeasurableSpace Ω := mΩ
  let q := fun z : Ω×N => d (step (Y z.1,z.2))
  have hm : m ≤ mΩ := hY.comap_le
  have hk : k ≤ mΩ.prod mN := sup_le_sup (MeasurableSpace.comap_mono hm) le_rfl
  have hYm : @Measurable Ω S m mS Y := measurable_iff_comap_le.mpr le_rfl
  have hZ : @Measurable (Ω×N) T k _ (fun z => step (Y z.1,z.2)) :=
    hstep.comp ((hYm.comp (@measurable_fst Ω N m mN)).prodMk (@measurable_snd Ω N m mN))
  have hq : StronglyMeasurable[k] q := hdM.comp_measurable hZ
  have hP : MemLp (p ∘ (Prod.fst : Ω×N→Ω)) 2 σ := hp.comp_fst ν
  let F := hP.toLp (p ∘ Prod.fst)
  let G := hd.toLp q
  let P := (condExpL2 E ℝ hk F : Lp E 2 σ)
  have hG : G =ᵐ[σ] q := hd.coeFn_toLp
  have hF : F =ᵐ[σ] p ∘ (Prod.fst : Ω×N→Ω) := hP.coeFn_toLp
  have hP' : P =ᵐ[σ] (μ[p | m]) ∘ (Prod.fst : Ω×N→Ω) :=
    (hP.condExpL2_ae_eq_condExp hk).trans
      (condExp_prod_fst (ν:=ν) hm (hp.integrable (by norm_num)))
  have hGi : AEStronglyMeasurable[k] G σ := hq.aestronglyMeasurable.congr hG.symm
  have heq : inner ℝ P G = inner ℝ F G :=
    inner_condExpL2_eq_inner_fun hk F G hGi
  have hA : (∫ z : Ω×N, inner ℝ (q z) (p z.1) ∂σ) = inner ℝ F G := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF,hG] with z hFz hGz
    change inner ℝ (q z) (p z.1) = inner ℝ (F z) (G z)
    rw [hFz,hGz,Function.comp_apply,real_inner_comm]
  have hB : (∫ z : Ω×N, inner ℝ (q z) ((μ[p | m]) z.1) ∂σ) = inner ℝ P G := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hP',hG] with z hPz hGz
    change inner ℝ (q z) ((μ[p | m]) z.1) = inner ℝ (P z) (G z)
    rw [hPz,hGz,Function.comp_apply,real_inner_comm]
  exact hA.trans (heq.symm.trans hB.symm)

/-- The actual observed current inherits the exact 2√(HX K) bound from
the displacement cost and the original conditional momentum L² cost. -/
theorem current_bound_after_projection {μ : Measure Ω} {ν : Measure N}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Ω→S} (hY : Measurable Y) {step : S×N→T} (hstep : Measurable step)
    {p : Ω→E} (hp : MemLp p 2 μ) {d : T→E} (hdM : StronglyMeasurable d)
    (hd : MemLp (fun z : Ω×N => d (step (Y z.1,z.2))) 2 (μ.prod ν))
    {ell m hx k : ℝ} (hℓ : 0 < ell) (hm : 0 < m) (hx₀ : 0 ≤ hx) (hk₀ : 0 ≤ k)
    (hD : (∫ z : Ω×N, ‖d (step (Y z.1,z.2))‖^2 ∂(μ.prod ν)) ≤ 2*hx/m)
    (hP : (∫ z : Ω, ‖μ[p | mS.comap Y] z‖^2 ∂μ) ≤ 2*k) :
    (ell*Real.sqrt m)*|(∫ z : Ω×N, inner ℝ (d (step (Y z.1,z.2))) (p z.1) ∂(μ.prod ν))/ell| ≤
      2*Real.sqrt (hx*k) := by
  rw [current_tested_projection hY hstep hp hdM hd]
  have hp' := memLp_condExp hY.comap_le hp
  have hEq : (∫ z : Ω×N, ‖μ[p | mS.comap Y] z.1‖^2 ∂(μ.prod ν)) =
      ∫ z : Ω, ‖μ[p | mS.comap Y] z‖^2 ∂μ :=
    by simpa only [probReal_univ,one_smul] using
      (integral_fun_fst (μ:=μ) (ν:=ν) (fun z : Ω => ‖μ[p | mS.comap Y] z‖^2))
  exact (current_pairing_bound (μ.prod ν) hd (hp'.comp_fst ν) hℓ hm hx₀ hk₀ hD
    (hEq.trans_le hP)).1

end
end ColdStartV13.KineticCurrentProjection
