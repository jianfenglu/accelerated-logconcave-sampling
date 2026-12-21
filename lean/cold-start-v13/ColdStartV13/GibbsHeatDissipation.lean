import ColdStartV13.FisherZeroGibbs

/-!
# Two-sided relative heat entropy drop for C¹,¹ Gibbs pairs

For a strongly convex reference the two exact coefficients in v13
Eq. (ct-heat) follow from the actual integrated relative de Bruijn
formula and the verified Fisher clock, with its genuine initial
one-sided bound. The source's more general measure/reference domain
is intentionally not claimed here.
-/

namespace ColdStartV13.GibbsHeatDissipation

open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Filter Set
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.GibbsCurvature ColdStartV13.FisherHeatConsequences
open ColdStartV13.FisherHeatEvolution ColdStartV13.FisherZeroGibbs
open scoped NNReal ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem gaussian_gibbs_ct_heat_upper {U V : E → ℝ} {A B : ℝ≥0} {m v : ℝ}
    (hm : 0 < m) (hmB : m ≤ (B:ℝ)) (hv : 0 < v)
    (hU : Differentiable ℝ U) (hV : Differentiable ℝ V)
    (hAU : LipschitzWith A (fderiv ℝ U)) (hBV : LipschitzWith B (fderiv ℝ V))
    (hsc : StrongConvexOn Set.univ m V)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hp : MemLp (id : E → E) 4 (gibbs U)) (hq : MemLp (id : E → E) 2 (gibbs V))
    (hfin : klDiv (gibbs U) (gibbs V) ≠ ⊤) :
    (klDiv (gibbs U) (gibbs V)).toReal-
      (klDiv (heatLaw (gibbs U) v) (heatLaw (gibbs V) v)).toReal ≤
      v*(∫ x, ‖fderiv ℝ (fun y => V y-U y) x‖^2 ∂(gibbs U))/(2*(1+m*v)) := by
  let p := gibbs U
  let q := gibbs V
  let : IsProbabilityMeasure p := gibbs_probability hIU
  let : IsProbabilityMeasure q := gibbs_probability hIV
  let I := relativeFisher p q
  let I₀ := ∫ x, ‖fderiv ℝ (fun y => V y-U y) x‖^2 ∂p
  let G := fun t => I₀/(1+m*t)^2
  let F := fun t => I₀*(t/(1+m*t))
  have hcap (t : ℝ) (ht : t ∈ Ioo 0 v) : I t ≤ G t := by
    exact fisher_upper_of_eventual_upper_clock hm.le
      (fun s hs => gaussian_relativeFisher_gibbs_differential (stdOrthonormalBasis ℝ E) p hp
        hm hmB hs hsc hV hBV.norm_sub_le hIV)
      (gibbs_relativeFisher_initial_upper hU hV hAU hBV
        (monotone_fderiv_of_strongConvexOn hm.le hV hsc) hIU hIV
        (hp.mono_exponent (by norm_num)) m) ht.1
  have hGC : ContinuousOn G (Icc 0 v) := by
    unfold G
    refine continuousOn_const.div (by fun_prop) ?_
    intro x hx
    exact ne_of_gt (show 0 < (1+m*x)^2 by have := hx.1; positivity)
  have hD (t : ℝ) (ht : t ∈ Icc 0 v) : HasDerivAt F (G t) t := by
    have hden : 0 < 1+m*t := by have := ht.1; positivity
    have hn : HasDerivAt (fun y : ℝ => 1+m*y) m t := by
      simpa using ((hasDerivAt_id t).const_mul m).const_add 1
    have hratio : HasDerivAt (fun y : ℝ => y/(1+m*y)) (1/(1+m*t)^2) t := by
      convert (hasDerivAt_id t).div hn hden.ne' using 1
      · rfl
      · simp only [id_eq,one_mul]
        congr 1
        ring
    convert hratio.const_mul I₀ using 1
    unfold G
    ring
  have hGi : IntervalIntegrable G volume 0 v := hGC.intervalIntegrable_of_Icc hv.le
  obtain ⟨hII,hEntropy⟩ := gaussian_relative_deBruijn_integrated_zero p q
    (hp.mono_exponent (by norm_num)) hq hfin hv
  have hIle := intervalIntegral.integral_mono_on_of_le_Ioo hv.le hII hGi hcap
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hD t (by rwa [uIcc_of_le hv.le] at ht)) hGi] at hIle
  change _ ≤ v*I₀/(2*(1+m*v))
  rw [hEntropy]
  have hfzero : F 0 = 0 := by simp [F]
  rw [hfzero,sub_zero] at hIle
  change (∫ t in 0..v, I t)/2 ≤ v*I₀/(2*(1+m*v))
  exact (div_le_div_of_nonneg_right hIle (by norm_num)).trans_eq
    (by unfold F; field_simp [show 1+m*v ≠ 0 by positivity])

theorem gaussian_gibbs_ct_heat_C11 {U V : E → ℝ} {A B : ℝ≥0} {m v : ℝ}
    (hm : 0 < m) (hmB : m ≤ (B:ℝ)) (hv : 0 < v)
    (hU : Differentiable ℝ U) (hV : Differentiable ℝ V)
    (hAU : LipschitzWith A (fderiv ℝ U)) (hBV : LipschitzWith B (fderiv ℝ V))
    (hsc : StrongConvexOn Set.univ m V)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hp : MemLp (id : E → E) 4 (gibbs U)) (hq : MemLp (id : E → E) 2 (gibbs V))
    (hfin : klDiv (gibbs U) (gibbs V) ≠ ⊤) :
    let p := gibbs U
    let q := gibbs V
    let D := fun t => (klDiv (heatLaw p t) (heatLaw q t)).toReal
    let I₀ := ∫ x, ‖fderiv ℝ (fun y => V y-U y) x‖^2 ∂p
    HasDerivAt D (-relativeFisher p q v/2) v ∧
      (1/2:ℝ)*(1+m*v)*v*relativeFisher p q v ≤ (klDiv p q).toReal-D v ∧
      (klDiv p q).toReal-D v ≤ v*I₀/(2*(1+m*v)) := by
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability hIU
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  refine ⟨(gaussian_relative_deBruijn_law (gibbs U) (gibbs V)
    (hp.mono_exponent (by norm_num)) hq hv).2,
    gaussian_gibbs_entropy_drop_lower (stdOrthonormalBasis ℝ E) (gibbs U)
      hm hmB hv hp hq hfin hsc hV hBV.norm_sub_le hIV,
    gaussian_gibbs_ct_heat_upper hm hmB hv hU hV hAU hBV hsc hIU hIV hp hq hfin⟩

end
end ColdStartV13.GibbsHeatDissipation
