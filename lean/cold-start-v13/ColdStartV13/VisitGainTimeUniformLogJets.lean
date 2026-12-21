import ColdStartV13.VisitGainTimeHeatTiltCore
import ColdStartV13.VisitGainTimeQuadraticHeatJets
import ColdStartV13.VisitGainTimeUniformUnitMoment

/-! Uniform polynomial bounds of the ordinary unit-heat logarithmic
jets across a proved common prior ball. This reuses the original
terminal heat tilt identity and its analytic cumulant machinery. -/
namespace ColdStartV13.VisitGainTimeUniformLogJets
open Real Set Filter MeasureTheory ProbabilityTheory Finset
open ColdStartV13.HeatEquation (density weight normalizer)
open ColdStartV13.HeatTail (ballMass)
open ColdStartV13.GaussianConvolution (posterior)
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.CumulantTensorCanonical ColdStartV13.CumulantAnalytic
open ColdStartV13.VisitGainTimeHeatTiltCore
open ColdStartV13.VisitGainTimeQuadraticHeatJets (gaussLog gaussLogAnalytic gaussLog_jet)
open private wordMomentWeight wordMomentNorm wordMomentWeight_bound from ColdStartV13.CumulantTensorCanonical
open scoped ENNReal ContDiff
noncomputable section
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local notation "X" => V ι

omit [DecidableEq ι] in
theorem moment (k : ℕ) {R m : ℝ} (hR : 0≤R) (hm : 0<m) :
    ∃ C≥1,∀ (μ : Measure X) [IsProbabilityMeasure μ],m≤ballMass μ R→
      ∀ y:X,(∫ x,‖x‖^k ∂posterior μ 1 y)≤C*(1+‖y‖)^(3*k) := by
  obtain ⟨C,hC,hk⟩ := VisitGainTimeUniformUnitMoment.actual (E:=X) k hR hm
  refine ⟨C,hC,?_⟩
  intro μ _ hB y
  have e : (∫x,‖x‖^k ∂posterior μ 1 y)=(∫x,weight 1 y x*‖x‖^k ∂μ)/normalizer μ 1 y := by
    rw [posterior,integral_tilted,←integral_div]
    apply integral_congr_ae (ae_of_all _ (fun x=>?_))
    change (Real.exp (-‖x-y‖^2/(2*1^2))/(∫u,Real.exp (-‖u-y‖^2/(2*1^2)) ∂μ))*(‖x‖^k)=_
    simp only [one_pow,weight,normalizer,mul_one]
    ring
  rw [e]
  exact (hk μ hB y).2

omit [DecidableEq ι] in
theorem mgf (k : ℕ) {R m : ℝ} (hR : 0≤R) (hm : 0<m) :
    ∃ C≥1,∀ (μ : Measure X) [IsProbabilityMeasure μ],m≤ballMass μ R→
      ∀ y:X,‖iteratedFDeriv ℝ k (vectorMoment (posterior μ 1 y) []) 0‖≤C*(1+‖y‖)^(3*k) := by
  obtain ⟨C,hC,hk⟩ := moment (ι:=ι) k hR hm
  refine ⟨C,hC,?_⟩
  intro μ _ hB y
  let ν:=posterior μ 1 y
  have hE:=radial μ y
  have hi : Integrable (fun x:X=>‖x‖^k) ν := by
    simpa only [zero_mul,Real.exp_zero,mul_one] using hE k 0 le_rfl
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro u
  rw [iteratedFDeriv_vectorMoment ν hE,List.append_nil]
  change ‖∫x,wordMomentWeight (List.ofFn u) x*Real.exp (inner ℝ x (0:X)) ∂ν‖≤_
  simp only [inner_zero_right,Real.exp_zero,mul_one]
  let v:=∏i,‖u i‖
  have hv : 0≤v := Finset.prod_nonneg (fun _ _=>norm_nonneg _)
  have hbound (x:X) : ‖wordMomentWeight (List.ofFn u) x‖≤v*‖x‖^k := by
    simpa only [Real.norm_eq_abs,wordMomentNorm,List.map_ofFn,List.prod_ofFn,List.length_ofFn,Function.comp_apply,v]
      using wordMomentWeight_bound (List.ofFn u) x
  calc
    _ ≤ ∫x,v*‖x‖^k ∂ν := norm_integral_le_of_norm_le (hi.const_mul v) (ae_of_all _ hbound)
    _ = (∫x,‖x‖^k ∂ν)*v := by rw [integral_const_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hk μ hB y) hv

omit [DecidableEq ι] in
theorem logmgf (n : ℕ) {R m : ℝ} (hR : 0≤R) (hm : 0<m) :
    ∃ C≥1,∀ (μ : Measure X) [IsProbabilityMeasure μ],m≤ballMass μ R→
      ∀ y:X,‖iteratedFDeriv ℝ n (vectorLogMgf (posterior μ 1 y)) 0‖≤C*(1+‖y‖)^(3*n) := by
  choose B hB hJB using fun j : ℕ=>mgf (ι:=ι) j hR hm
  let S:=Finset.range (n+1)
  let P:=1+∑j∈S,B j
  let A:=1+∑j∈S,‖iteratedFDeriv ℝ j Real.log 1‖
  have hP : 1≤P := le_add_of_nonneg_right (Finset.sum_nonneg (fun j _=>(hB j).trans' zero_le_one))
  have hA : 1≤A := le_add_of_nonneg_right (Finset.sum_nonneg (fun j _=>norm_nonneg _))
  have hn : 1≤(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  refine ⟨n.factorial*A*P^n,one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn hA) (one_le_pow₀ hP),?_⟩
  intro μ _ hball y
  let M:=vectorMoment (posterior μ 1 y) []
  let _:=tilted_probability μ y
  have hM : M 0=1 := by simp [M,vectorMoment,wordMomentWeight]
  have hg : ContDiffOn ℝ ∞ Real.log (Ioi 0) := contDiffOn_id.log (fun _ ht=>ht.ne')
  have hf : ContDiffOn ℝ ∞ M univ := (vectorMoment_smooth _ (radial μ y) []).contDiffOn
  have hC (j : ℕ) (hj : j≤n) : ‖iteratedFDerivWithin ℝ j Real.log (Ioi 0) (M 0)‖≤A := by
    rw [hM,iteratedFDerivWithin_of_isOpen j isOpen_Ioi (show (1:ℝ)∈Set.Ioi (0:ℝ) from Set.mem_Ioi.mpr (zero_lt_one : (0:ℝ)<1))]
    have := Finset.single_le_sum (s:=S) (f:=fun i=>‖iteratedFDeriv ℝ i Real.log 1‖) (fun i _=>norm_nonneg _)
      (show j∈S from Finset.mem_range.mpr (by omega))
    dsimp [A]; linarith
  have hD (j : ℕ) (hj : 1≤j) (hjn : j≤n) :
      ‖iteratedFDerivWithin ℝ j M univ 0‖≤(P*(1+‖y‖)^3)^j := by
    rw [iteratedFDerivWithin_univ,mul_pow,←pow_mul]
    have h₁ := Finset.single_le_sum (s:=S) (f:=B) (fun i _=>(hB i).trans' zero_le_one)
      (show j∈S from Finset.mem_range.mpr (by omega))
    have h₂ : B j≤P := by dsimp [P];linarith
    exact (hJB j μ hball y).trans (mul_le_mul_of_nonneg_right
      (h₂.trans (le_self_pow₀ hP (by omega))) (by positivity))
  have H := norm_iteratedFDerivWithin_comp_le hg hf (by simp : (n:ℕ∞ω)≤((⊤ : ℕ∞):ℕ∞ω))
    isOpen_Ioi.uniqueDiffOn uniqueDiffOn_univ (fun t _=>M_pos μ y t) (mem_univ (0:X)) hC hD
  change ‖iteratedFDeriv ℝ n (Real.log ∘ M) 0‖≤_
  simpa only [iteratedFDerivWithin_univ,mul_pow,←pow_mul,←mul_assoc] using H

omit [DecidableEq ι] in
theorem heat (n : ℕ) {R m : ℝ} (hR : 0≤R) (hm : 0<m) :
    ∃ C≥1,∀ (μ : Measure X) [IsProbabilityMeasure μ],m≤ballMass μ R→
      ContDiff ℝ ω (fun y=>Real.log (density μ 1 y)) ∧
      ∀ j : ℕ,1≤j→j≤n→∀ y:X,
        ‖iteratedFDeriv ℝ j (fun y=>Real.log (density μ 1 y)) y‖≤C*(1+‖y‖)^(3*n+1) := by
  let Q:X→ℝ:=gaussLog
  choose C hC hc using fun j : ℕ=>logmgf (ι:=ι) j hR hm
  obtain ⟨D,hD,hD'⟩:=gaussLog_jet (E:=X) n
  let B:=1+∑j∈Finset.range (n+1),C j
  have hB:1≤B:=le_add_of_nonneg_right (Finset.sum_nonneg (fun j _=>(hC j).trans' zero_le_one))
  refine ⟨B+D,by linarith,?_⟩
  intro μ _ hball
  let H:X→ℝ:=fun y=>Real.log (density μ 1 y)-Q y
  have hShift (y t:X) : H (y+t)=H y+vectorLogMgf (posterior μ 1 y) t := by
    have hy : 0<density μ 1 y := (ColdStartV13.HeatEquation.gaussian_density_contDiff_pos μ zero_lt_one).2 y
    dsimp only [H,Q,gaussLog,vectorLogMgf]
    rw [shift,Real.log_mul (mul_pos hy (Real.exp_pos _)).ne' (M_pos μ y t).ne',
      Real.log_mul hy.ne' (Real.exp_pos _).ne',Real.log_exp,norm_add_sq_real];ring
  have vm (y:X) : ContDiff ℝ ω (vectorLogMgf (posterior μ 1 y)) := by
    let _:=tilted_probability μ y
    exact (show AnalyticOnNhd ℝ (vectorLogMgf (posterior μ 1 y)) univ from
      fun x _=>vectorLogMgf_analytic _ (radial μ y) x).contDiff
  have hH : ContDiff ℝ ω H := by
    rw [show H=(fun _=>H 0)+vectorLogMgf (posterior μ 1 0) from
      funext (fun t=>by simpa only [zero_add,Pi.add_apply] using hShift 0 t)]
    exact contDiff_const.add (vm 0)
  have hQ : ContDiff ℝ ω Q := gaussLogAnalytic
  have hlog : (fun y=>Real.log (density μ 1 y))=H+Q := funext (fun _=>by dsimp [H];ring)
  refine ⟨hlog.symm ▸ hH.add hQ,?_⟩
  intro j hj hjn y
  have hEq : (fun t=>H (y+t))=(fun _=>H y)+vectorLogMgf (posterior μ 1 y) := funext (hShift y)
  have hj' : j≠0 := by omega
  have hd : iteratedFDeriv ℝ j H y=iteratedFDeriv ℝ j (vectorLogMgf (posterior μ 1 y)) 0 := by
    calc
      _ = iteratedFDeriv ℝ j (fun t=>H (y+t)) 0 := by rw [iteratedFDeriv_comp_add_left,add_zero]
      _ = _ := by rw [hEq,iteratedFDeriv_add contDiff_const ((vm y).of_le (by simp)),iteratedFDeriv_const_of_ne hj',zero_add]
  have hBC : C j≤B := by
    have h:=Finset.single_le_sum (s:=Finset.range (n+1)) (f:=C) (fun i _=>(hC i).trans' zero_le_one)
      (show j∈Finset.range (n+1) from Finset.mem_range.mpr (by omega))
    dsimp [B];linarith
  have h₁ : 1≤1+‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  rw [hlog,iteratedFDeriv_add (hH.of_le (by simp)) (hQ.of_le (by simp)),add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [hd]
    exact (hc j μ hball y).trans (mul_le_mul hBC (pow_le_pow_right₀ h₁ (by omega)) (by positivity) (by linarith [hC j]))
  · exact (hD' j hj hjn y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by omega)) (by linarith))

#print axioms moment
#print axioms mgf
#print axioms logmgf
#print axioms heat
end
end ColdStartV13.VisitGainTimeUniformLogJets
