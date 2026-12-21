import ColdStartV13.VisitDensitySecondRatio
import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace ColdStartV13.VisitDensityRatioCalculus
open MeasureTheory Set Finset
open ColdStartV13.VisitDensitySecondRatio (heat_full_second_ratio)
open ColdStartV13.HeatEquation ColdStartV13.VisitComplementDensity
open scoped ENNReal BigOperators
noncomputable section

variable {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T]

structure RatioTwo (f : S → ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  pos : ∀ x, 0<f x
  ratio : ∃ C ≥ (1:ℝ), ∀ x (n : ℕ), n≤2 → ‖iteratedFDeriv ℝ n f x‖ ≤ C*(1+‖x‖)^n*f x

namespace RatioTwo

theorem const (c : ℝ) (hc : 0<c) : RatioTwo (fun _ : S => c) := by
  refine ⟨contDiff_const,fun _=>hc,1,le_rfl,fun x n hn => ?_⟩
  rcases eq_or_ne n 0 with rfl|h
  · rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg hc.le,pow_zero,mul_one,one_mul]
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    simp only [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
    positivity

theorem prod {f g : S→ℝ} (hf : RatioTwo f) (hg : RatioTwo g) :
    RatioTwo (fun x => f x*g x) := by
  obtain ⟨C,hC,hF⟩ := hf.ratio
  obtain ⟨D,hD,hG⟩ := hg.ratio
  refine ⟨hf.smooth.mul hg.smooth,fun y=>mul_pos (hf.pos y) (hg.pos y),
    4*C*D,by nlinarith only [hC,hD,mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hD)],?_⟩
  intro x n hn
  have h₀ := norm_iteratedFDeriv_mul_le hf.smooth hg.smooth x (n:=n) (by exact_mod_cast hn)
  let w := 1+‖x‖
  let P := C*D*w^n*(f x*g x)
  have hf0 := (hf.pos x).le
  have hg0 := (hg.pos x).le
  have hP : 0≤P := by dsimp [P,w]; positivity
  refine h₀.trans ?_
  calc
    _ ≤ ∑ i ∈ range (n+1), (n.choose i:ℝ)*P := by
      refine sum_le_sum fun i hi => ?_
      have hii : i≤n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h₁ := hF x i (hii.trans hn)
      have h₂ := hG x (n-i) ((Nat.sub_le n i).trans hn)
      have hPoi : (n.choose i:ℝ)*(C*w^i*f x)*(D*w^(n-i)*g x) = (n.choose i:ℝ)*P := by
        have heW : w^i*w^(n-i) = w^n := by rw [← pow_add,Nat.add_sub_of_le hii]
        calc
          _ = (n.choose i:ℝ)*(C*D*(w^i*w^(n-i))*(f x*g x)) := by ring
          _ = _ := by rw [heW]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂
        (norm_nonneg _) (by positivity)).trans_eq hPoi
    _ = (2:ℝ)^n*P := by rw [←sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
    _ ≤ 4*P := mul_le_mul_of_nonneg_right (by
      calc (2:ℝ)^n ≤ 2^2 := pow_le_pow_right₀ (by norm_num) hn
           _ = 4 := by norm_num) hP
    _ = _ := by dsimp only [P,w]; ring

theorem comp_linear {f : T→ℝ} (hf : RatioTwo f) (L : S→L[ℝ]T) : RatioTwo (f ∘ L) := by
  obtain ⟨C,hC,hF⟩ := hf.ratio
  let B := 1+‖L‖
  have hB : 1≤B := le_add_of_nonneg_right (norm_nonneg _)
  have hBp : 0 < B := zero_lt_one.trans_le hB
  refine ⟨hf.smooth.comp L.contDiff,fun y=>hf.pos (L y),C*B^4,?_,?_⟩
  · exact one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hB)
  · intro x n hn
    have hX : 1+‖L x‖ ≤ B*(1+‖x‖) := by
      dsimp [B]
      nlinarith only [L.le_opNorm x,norm_nonneg L,norm_nonneg x]
    have hLL : ‖L‖≤B := le_add_of_nonneg_left zero_le_one
    rw [L.iteratedFDeriv_comp_right hf.smooth x (by exact_mod_cast hn)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    calc
      _ ≤ (C*(1+‖L x‖)^n*f (L x))*B^n :=
        mul_le_mul (hF (L x) n hn) (pow_le_pow_left₀ (norm_nonneg _) hLL n) (by positivity)
          (by positivity [hf.pos (L x)])
      _ ≤ (C*(B*(1+‖x‖))^n*f (L x))*B^n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hX n) (by linarith only [hC]))
          (hf.pos (L x)).le) (by positivity)
      _ = (C*B^(n+n))*(1+‖x‖)^n*f (L x) := by rw [mul_pow,pow_add]; ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega)) (by linarith only [hC]))
          (by positivity)) (hf.pos (L x)).le
end RatioTwo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem heat_ratio_two (ρ : Measure E) [IsProbabilityMeasure ρ] {v : ℝ} (hv : 0<v) :
    RatioTwo (density ρ v) := by
  obtain ⟨C,hC,h⟩ := heat_full_second_ratio ρ hv (le_rfl (a:=v))
  obtain ⟨hS,hP⟩ := gaussian_density_contDiff_pos ρ hv
  refine ⟨hS,hP,C+1,by linarith only [hC],fun x n hn=>?_⟩
  interval_cases n
  · rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg (hP x).le,pow_zero,mul_one]
    exact le_mul_of_one_le_left (hP x).le (by linarith only [hC])
  · rw [norm_iteratedFDeriv_one]
    rw [pow_one]
    exact ((h v ⟨le_rfl,le_rfl⟩ x).1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (by positivity)) (hP x).le)
  · rw [← norm_iteratedFDeriv_fderiv (n:=1), norm_iteratedFDeriv_one]
    exact ((h v ⟨le_rfl,le_rfl⟩ x).2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (by positivity)) (hP x).le)

theorem std_ratio_two : RatioTwo (stdDensity (E:=E)) := by
  have h := heat_ratio_two (Measure.dirac (0:E)) (v:=1) (by norm_num)
  have he : density (Measure.dirac (0:E)) 1 = stdDensity := by
    funext x
    simp [density,normalizer,weight,prefactor,stdDensity]
  exact he ▸ h

#print axioms RatioTwo.prod
#print axioms RatioTwo.comp_linear
#print axioms std_ratio_two
end
end ColdStartV13.VisitDensityRatioCalculus
