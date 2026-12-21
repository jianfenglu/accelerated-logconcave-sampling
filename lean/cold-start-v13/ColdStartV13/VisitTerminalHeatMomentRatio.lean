import ColdStartV13.VisitGaussianProjectionMoments
import ColdStartV13.CumulantTensorCanonical
import ColdStartV13.HeatSpatialJets
import ColdStartV13.VisitStackPrechartLogProduct
namespace ColdStartV13.VisitTerminalHeatMomentRatio
open Real Set MeasureTheory ProbabilityTheory
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.VisitGaussianProjectionMoments
open ColdStartV13.GaussianConvolution (posterior)
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.CumulantTensorCanonical ColdStartV13.AppellDirectional
open scoped ENNReal ContDiff
open private integrable_weight from ColdStartV13.HeatEquation
noncomputable section
set_option maxHeartbeats 800000
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem kernel_int (μ:Measure E)[IsProbabilityMeasure μ](y:E):Integrable (weight 1 y) μ:=integrable_weight μ zero_lt_one y

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- All polynomial moment insertions in the posterior of an arbitrary whitened old
phase have polynomial growth in the literal observation. No log-concavity
or tail condition on the pre-heat prior is used. -/
theorem moment (μ:Measure E)[IsProbabilityMeasure μ](k:ℕ):
    ∃C≥1,∀y:E, let den:=normalizer μ 1 y
      Integrable (fun x:E=>(1+‖x‖)^k*weight 1 y x) μ ∧
      (∫x,(1+‖x‖)^k*weight 1 y x ∂μ)/den≤C*(1+‖y‖)^k:=by
  obtain ⟨R,hR,hball⟩:=exists_ballMass_pos μ
  let c:ℝ:=1/4
  have htail:Integrable (fun x:E=>Real.exp (-(c/4)*‖x‖^2)) μ:=by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' (by fun_prop)
    apply ae_of_all;intro x
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_one_iff.mpr;exact mul_nonpos_of_nonpos_of_nonneg (by dsimp [c];norm_num) (sq_nonneg _)
  obtain ⟨K,hK,hbound⟩:=retained_polynomial_moment μ k (C:=1) (L:=ballMass μ R) (c:=c) (b:=1) zero_lt_one hball (by dsimp [c];norm_num) zero_le_one htail
  refine ⟨1+K*(1+R)^k,le_add_of_nonneg_right (mul_nonneg hK.le (pow_nonneg (by linarith : 0≤1+R) k)),?_⟩
  intro y den
  let X:=‖y‖+R
  let a:=Real.exp (-‖y‖^2/2)
  let H:=fun x:E=>a*weight 1 y x
  let F:=fun x:E=>(1+‖x‖)^k
  have ha:0<a:=Real.exp_pos _
  have hx:0≤X:=add_nonneg (norm_nonneg _) hR
  have hA:∫x,H x ∂μ=a*den:=integral_const_mul _ _
  have htop(x:E):H x≤1*Real.exp (-c*‖x‖^2):=by
    dsimp only [H,weight,a];rw [←Real.exp_add,one_mul]
    apply Real.exp_le_exp.mpr
    have htri:‖x‖≤‖x-y‖+‖y‖:=by simpa only [sub_add_cancel] using norm_add_le (x-y) y
    have sq:=pow_le_pow_left₀ (norm_nonneg _) htri 2
    dsimp [c];nlinarith only [sq,sq_nonneg (‖x-y‖-‖y‖)]
  have hlow:ballMass μ R*Real.exp (-1*X^2)≤∫x,H x ∂μ:=by
    rw [hA]
    have hz:=normalizer_lower_on_window μ (a:=1) (u:=1) zero_lt_one le_rfl hR y
    have hcomp:Real.exp (-1*X^2)≤a*Real.exp (-X^2/(2*1)):=by
      dsimp only [a];rw [←Real.exp_add];apply Real.exp_le_exp.mpr
      have hpow:=pow_le_pow_left₀ (norm_nonneg y) (by dsimp [X];linarith : ‖y‖≤X) 2
      linarith
    calc
      _ ≤ ballMass μ R*(a*Real.exp (-X^2/(2*1))):=mul_le_mul_of_nonneg_left hcomp hball.le
      _ = a*(ballMass μ R*Real.exp (-X^2/(2*1))):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_left hz ha.le
  obtain ⟨iF,est⟩:=hbound X H F hx ((kernel_int μ y).const_mul a) (fun x=>mul_nonneg ha.le (Real.exp_nonneg _)) htop hlow
    (by dsimp [F];fun_prop) (fun x=>by dsimp [F];positivity)
    (fun x=>pow_le_pow_left₀ (by positivity) (by dsimp [X];linarith) k)
  have cancel(x:E):a⁻¹*(F x*H x)=F x*weight 1 y x:=by dsimp only [H];field_simp [ha.ne']
  have iF':Integrable (fun x=>F x*weight 1 y x) μ:=by
    simpa only [cancel] using iF.const_mul a⁻¹
  refine ⟨iF',?_⟩
  have hB:(∫x,F x*H x ∂μ)=a*(∫x,F x*weight 1 y x ∂μ):=by
    rw [←integral_const_mul]; exact integral_congr_ae (ae_of_all _ (fun x=>by dsimp [H];ring))
  rw [hA,hB,mul_div_mul_left _ _ ha.ne'] at est
  have grow:1+X≤(1+R)*(1+‖y‖):=by dsimp [X];nlinarith only [mul_nonneg hR (norm_nonneg y)]
  refine est.trans ?_
  calc
    K*(1+X)^k≤K*((1+R)*(1+‖y‖))^k:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) grow k) hK.le
    _ ≤ _:=by rw [mul_pow];nlinarith only [pow_nonneg (by positivity:0≤1+‖y‖) k]
end
end ColdStartV13.VisitTerminalHeatMomentRatio
#print axioms ColdStartV13.VisitTerminalHeatMomentRatio.moment

namespace ColdStartV13.VisitTerminalHeatMomentRatio
open Real Set Filter MeasureTheory ProbabilityTheory Finset
open ColdStartV13.HeatEquation (density weight normalizer prefactor)
open ColdStartV13.GaussianConvolution (posterior)
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.PosteriorMixedJets ColdStartV13.PosteriorJets
open ColdStartV13.CumulantTensorCanonical ColdStartV13.CumulantAnalytic
open private wordMomentWeight wordMomentNorm wordMomentWeight_bound wordMomentWeight_continuous integrable_weight_exp from ColdStartV13.CumulantTensorCanonical
open scoped ContDiff ENNReal
noncomputable section
set_option maxHeartbeats 850000
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local notation "X" => V ι
omit [DecidableEq ι] in
theorem radial (μ:Measure X)[IsProbabilityMeasure μ](y:X):HasRadialEnvelopes (posterior μ 1 y):=by
  let T:Observable X:=⟨norm,continuous_norm.measurable,1,1,zero_le_one,fun a=>by simp [abs_of_nonneg (norm_nonneg a)]⟩
  intro n R hR
  have h:=integrable_poly_linear_envelope μ zero_lt_one y Observable.one T rfl n hR
  change Integrable (fun a:X=>abs (1:ℝ) * (abs ‖a‖)^n * Real.exp (R * abs ‖a‖)) (posterior μ 1 y) at h
  simpa only [abs_one,one_mul,abs_of_nonneg (norm_nonneg _)] using h

omit [DecidableEq ι] in
theorem moment_poly (μ:Measure X)[IsProbabilityMeasure μ](k:ℕ):
    ∃C≥1,∀y:X,(∫x,‖x‖^k ∂posterior μ 1 y)≤C*(1+‖y‖)^k:=by
  obtain ⟨C,hC,hk⟩:=moment μ k
  refine ⟨C,hC,fun y=>?_⟩
  obtain ⟨hi,hB⟩:=hk y
  have den:0<normalizer μ 1 y:= by exact integral_exp_pos (kernel_int μ y)
  let F:=fun x:X=>‖x‖^k*weight 1 y x
  have hF(x:X):F x≤(1+‖x‖)^k*weight 1 y x:=mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg x) (by linarith) k) (Real.exp_nonneg _)
  have iF:Integrable F μ:=hi.mono' (by dsimp [F,weight];fun_prop) (ae_of_all _ (fun x=>by
     rw [Real.norm_of_nonneg (show 0≤F x from mul_nonneg (pow_nonneg (norm_nonneg x) k) (Real.exp_nonneg _))];exact hF x))
  have p : (∫x,‖x‖^k ∂posterior μ 1 y)=(∫x,F x ∂μ)/normalizer μ 1 y:=by
    rw [posterior,integral_tilted,←integral_div]
    apply integral_congr_ae (ae_of_all _ (fun x=>?_))
    change (Real.exp (-‖x-y‖^2/(2*1^2))/(∫u,Real.exp (-‖u-y‖^2/(2*1^2)) ∂μ))*(‖x‖^k)=_
    simp only [one_pow,weight,normalizer,F,mul_one];ring
  rw [p]
  exact (div_le_div_of_nonneg_right (integral_mono iF hi hF) den.le).trans hB

omit [DecidableEq ι] in
/-- The original moving tilt's *full mixed Fréchet tensor*, including non-diagonal
directions, has a global polynomial bound in its genuine moving center. -/
theorem mgf_jets (μ:Measure X)[IsProbabilityMeasure μ](k:ℕ):
    ∃C≥1,∀y:X,‖iteratedFDeriv ℝ k (vectorMoment (posterior μ 1 y) []) 0‖≤C*(1+‖y‖)^k:=by
  obtain ⟨C,hC,hk⟩:=moment_poly μ k
  refine ⟨C,hC,fun y=>?_⟩
  let ν:=posterior μ 1 y
  have hE:=radial μ y
  have hi:Integrable (fun x:X=>‖x‖^k) ν:=by
    simpa only [zero_mul,Real.exp_zero,mul_one] using hE k 0 le_rfl
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro u
  rw [iteratedFDeriv_vectorMoment ν hE,List.append_nil]
  change ‖∫x,wordMomentWeight (List.ofFn u) x*Real.exp (inner ℝ x (0:X)) ∂ν‖≤_
  simp only [inner_zero_right,Real.exp_zero,mul_one]
  let v:=∏i,‖u i‖
  have hv:0≤v:=Finset.prod_nonneg (fun _ _=>norm_nonneg _)
  have hbound(x:X):‖wordMomentWeight (List.ofFn u) x‖≤v*‖x‖^k:=by
    simpa only [Real.norm_eq_abs,wordMomentNorm,List.map_ofFn,List.prod_ofFn,List.length_ofFn,Function.comp_apply,v] using wordMomentWeight_bound (List.ofFn u) x
  calc
    _ ≤ ∫x,v*‖x‖^k ∂ν:=norm_integral_le_of_norm_le (hi.const_mul v) (ae_of_all _ hbound)
    _ = (∫x,‖x‖^k ∂ν)*v:=by rw [integral_const_mul,mul_comm]
    _ ≤ _:=mul_le_mul_of_nonneg_right (hk y) hv

omit [DecidableEq ι] in
/-- Exact translation identity. In particular the logarithmic MGF is taken for the
same old phase tilt. Its value at the origin is 1 before taking the logarithm. -/
theorem shift (μ:Measure X)[IsProbabilityMeasure μ](y t:X):
    density μ 1 (y+t)=density μ 1 y*Real.exp (-inner ℝ y t-‖t‖^2/2)*vectorMoment (posterior μ 1 y) [] t:=by
  let A:=Real.exp (-inner ℝ y t-‖t‖^2/2)
  let Z:=normalizer μ 1 y
  have hz:0<Z:=integral_exp_pos (kernel_int μ y)
  have e(x:X):weight 1 (y+t) x=A*(weight 1 y x*Real.exp (inner ℝ x t)):=by
    dsimp [weight,A];rw [←Real.exp_add,←Real.exp_add]
    apply congrArg Real.exp
    rw [show x-(y+t)=(x-y)-t by abel,norm_sub_sq_real,inner_sub_left];ring
  have mg:vectorMoment (posterior μ 1 y) [] t=(∫x,weight 1 y x*Real.exp (inner ℝ x t) ∂μ)/Z:=by
    unfold vectorMoment; simp only [wordMomentWeight,List.map_nil,List.prod_nil,one_mul]
    rw [posterior,integral_tilted,←integral_div]
    apply integral_congr_ae (ae_of_all _ (fun x=>?_))
    simp only [one_pow,smul_eq_mul,Z,normalizer,weight];ring
  rw [mg]
  change prefactor X 1 * (∫x,weight 1 (y+t) x ∂μ)=prefactor X 1*Z*A*_
  simp_rw [e]; rw [integral_const_mul];field_simp [hz.ne']
end
end ColdStartV13.VisitTerminalHeatMomentRatio
#print axioms ColdStartV13.VisitTerminalHeatMomentRatio.mgf_jets
#print axioms ColdStartV13.VisitTerminalHeatMomentRatio.shift

namespace ColdStartV13.VisitTerminalHeatMomentRatio
open Real Set Filter Finset MeasureTheory ProbabilityTheory
open ColdStartV13.HeatEquation (density weight)
open ColdStartV13.GaussianConvolution (posterior)
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.CumulantTensorCanonical ColdStartV13.CumulantAnalytic
open ColdStartV13.VisitStackPrechartLogProduct ColdStartV13.VisitStackPolynomialLogTransport
open private wordMomentWeight integrable_weight_exp from ColdStartV13.CumulantTensorCanonical
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 800000
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local notation "X" => V ι
omit [DecidableEq ι] in
theorem tilted_probability (μ:Measure X)[IsProbabilityMeasure μ](y:X):IsProbabilityMeasure (posterior μ 1 y):=by
  apply isProbabilityMeasure_tilted
  simp only [one_pow];exact kernel_int μ y

omit [DecidableEq ι] in
theorem M_pos (μ:Measure X)[IsProbabilityMeasure μ](y t:X):0<vectorMoment (posterior μ 1 y) [] t:=by
  let _:=tilted_probability μ y
  have he:=integrable_weight_exp _ (radial μ y) t []
  simp only [wordMomentWeight,List.map_nil,List.prod_nil,one_mul] at he
  simpa only [vectorMoment,wordMomentWeight,List.map_nil,List.prod_nil,one_mul] using integral_exp_pos he

omit [DecidableEq ι] in
/-- A bound on ALL Fréchet derivatives at zero of the actual moving posterior log MGF.
Faà di Bruno is used on the positive real axis, at the unit normalizing value;
no lower bound on the old conditional density, nor uniform side moments, are assumed. -/
theorem logmgf_jets (μ:Measure X)[IsProbabilityMeasure μ](n:ℕ):
    ∃C≥1,∀y:X,‖iteratedFDeriv ℝ n (vectorLogMgf (posterior μ 1 y)) 0‖≤C*(1+‖y‖)^n:=by
  choose B hB hJB using mgf_jets μ
  let S:=Finset.range (n+1)
  let P:=1+∑j∈S,B j
  let A:=1+∑j∈S,‖iteratedFDeriv ℝ j Real.log 1‖
  have hP:1≤P:=le_add_of_nonneg_right (Finset.sum_nonneg (fun j _=>(hB j).trans' zero_le_one))
  have hA:1≤A:=le_add_of_nonneg_right (Finset.sum_nonneg (fun j _=>norm_nonneg _))
  have hn:1≤(n.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos n
  refine ⟨n.factorial*A*P^n,one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn hA) (one_le_pow₀ hP),?_⟩
  intro y
  let M:=vectorMoment (posterior μ 1 y) []
  let _:=tilted_probability μ y
  have hM:M 0=1:=by simp [M,vectorMoment,wordMomentWeight]
  have hg:ContDiffOn ℝ ∞ Real.log (Ioi 0):=contDiffOn_id.log (fun _ ht=>ht.ne')
  have hf:ContDiffOn ℝ ∞ M univ:=(vectorMoment_smooth _ (radial μ y) []).contDiffOn
  have hC (j:ℕ)(hj:j≤n):‖iteratedFDerivWithin ℝ j Real.log (Ioi 0) (M 0)‖≤A:=by
    rw [hM,iteratedFDerivWithin_of_isOpen j isOpen_Ioi (show (1:ℝ)∈Set.Ioi (0:ℝ) from Set.mem_Ioi.mpr (zero_lt_one : (0:ℝ)<1))]
    have := Finset.single_le_sum (s:=S) (f:=fun i=>‖iteratedFDeriv ℝ i Real.log 1‖) (fun i _=>norm_nonneg _) (show j∈S from Finset.mem_range.mpr (by omega))
    dsimp [A];linarith
  have hD (j:ℕ)(hj:1≤j)(hjn:j≤n):‖iteratedFDerivWithin ℝ j M univ 0‖≤(P*(1+‖y‖))^j:=by
    rw [iteratedFDerivWithin_univ,mul_pow]
    have h₁:=Finset.single_le_sum (s:=S) (f:=B) (fun i _=>(hB i).trans' zero_le_one) (show j∈S from Finset.mem_range.mpr (by omega))
    have h₂:B j≤P:=by dsimp [P];linarith
    exact (hJB j y).trans (mul_le_mul_of_nonneg_right (h₂.trans (le_self_pow₀ hP (by omega))) (by positivity))
  have H:=norm_iteratedFDerivWithin_comp_le hg hf (by simp : (n:ℕ∞ω)≤∞)
    isOpen_Ioi.uniqueDiffOn uniqueDiffOn_univ (fun t _=>M_pos μ y t) (mem_univ (0:X)) hC hD
  change ‖iteratedFDeriv ℝ n (Real.log ∘ M) 0‖≤_
  simpa only [iteratedFDerivWithin_univ,mul_pow,←mul_assoc] using H

omit [DecidableEq ι] in
/-- The genuine pre-heat phase need not be log-concave. Positive full-rank heat yields
analyticity and polynomial growth of every finite joint log-density jet at once. -/
theorem logdensity (μ:Measure X)[IsProbabilityMeasure μ](n:ℕ):
    ContDiff ℝ ω (fun y=>Real.log (density μ 1 y)) ∧
    PolyJets (fun y=>Real.log (density μ 1 y)) n (n+1):=by
  let Q:X→ℝ:=gaussLog
  let H:X→ℝ:=fun y=>Real.log (density μ 1 y)-Q y
  have hShift(y t:X):H (y+t)=H y+vectorLogMgf (posterior μ 1 y) t:=by
    have hy:0<density μ 1 y:=(ColdStartV13.HeatEquation.gaussian_density_contDiff_pos μ zero_lt_one).2 y
    dsimp only [H,Q,gaussLog,vectorLogMgf]
    rw [shift,Real.log_mul (mul_pos hy (Real.exp_pos _)).ne' (M_pos μ y t).ne',
      Real.log_mul hy.ne' (Real.exp_pos _).ne',Real.log_exp,norm_add_sq_real];ring
  have vm (y:X):ContDiff ℝ ω (vectorLogMgf (posterior μ 1 y)):=by
    let _:=tilted_probability μ y
    exact (show AnalyticOnNhd ℝ (vectorLogMgf (posterior μ 1 y)) univ from fun x _=>vectorLogMgf_analytic _ (radial μ y) x).contDiff
  have hH:ContDiff ℝ ω H:=by
    rw [show H=(fun _=>H 0)+vectorLogMgf (posterior μ 1 0) from funext (fun t=>by simpa only [zero_add,Pi.add_apply] using hShift 0 t)]
    exact contDiff_const.add (vm 0)
  have hQ:ContDiff ℝ ω Q:=gaussLogAnalytic
  have hlog:(fun y=>Real.log (density μ 1 y))=H+Q:=funext (fun _=>by dsimp [H];ring)
  rw [hlog]
  refine ⟨hH.add hQ,?_⟩
  choose C hC hc using logmgf_jets μ
  obtain ⟨D,hD,hD'⟩:=gaussLog_jet (E:=X) n
  let B:=1+∑j∈Finset.range (n+1),C j
  have hB:1≤B:=le_add_of_nonneg_right (Finset.sum_nonneg (fun j _=>(hC j).trans' zero_le_one))
  refine ⟨B+D,by linarith,?_⟩
  intro j hj hjn y
  have hj':j≠0:=by omega
  have hEq:(fun t=>H (y+t))=(fun _=>H y)+vectorLogMgf (posterior μ 1 y):=funext (hShift y)
  have hd:iteratedFDeriv ℝ j H y=iteratedFDeriv ℝ j (vectorLogMgf (posterior μ 1 y)) 0:=by
    calc
      _ = iteratedFDeriv ℝ j (fun t=>H (y+t)) 0:=by rw [iteratedFDeriv_comp_add_left,add_zero]
      _ = _:=by rw [hEq,iteratedFDeriv_add contDiff_const ((vm y).of_le (by simp)),iteratedFDeriv_const_of_ne hj',zero_add]
  have hBC:C j≤B:=by
    have h:=Finset.single_le_sum (s:=Finset.range (n+1)) (f:=C) (fun i _=>(hC i).trans' zero_le_one) (show j∈Finset.range (n+1) from Finset.mem_range.mpr (by omega))
    dsimp [B];linarith
  have h₁:1≤1+‖y‖:=le_add_of_nonneg_right (norm_nonneg y)
  rw [iteratedFDeriv_add (hH.of_le (by simp)) (hQ.of_le (by simp)),add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [hd]
    exact (hc j y).trans (mul_le_mul hBC (pow_le_pow_right₀ h₁ (by omega)) (by positivity) (by linarith [hC j]))
  · exact (hD' j hj hjn y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by omega)) (by linarith))
end
end ColdStartV13.VisitTerminalHeatMomentRatio
#print axioms ColdStartV13.VisitTerminalHeatMomentRatio.logmgf_jets
#print axioms ColdStartV13.VisitTerminalHeatMomentRatio.logdensity
