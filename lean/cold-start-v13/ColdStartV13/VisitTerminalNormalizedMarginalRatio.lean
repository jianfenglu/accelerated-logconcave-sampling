import ColdStartV13.VisitGaussianProjectionRatio
import ColdStartV13.PosteriorEntropyEnvelope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
namespace ColdStartV13.VisitTerminalNormalizedMarginalRatio
open Real Set Filter MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitGaussianProjectionMoments
open scoped ContDiff Topology
noncomputable section
variable {H E K:Type*}[NormedAddCommGroup H][NormedSpace ℝ H][NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace K]
set_option maxHeartbeats 800000
omit [NormedSpace ℝ H] [CompleteSpace E] in
/-- The ratio uses an integrated conditional moment at each retained parameter, rather
than replacement by the reciprocal Gaussian lower envelope, which need not be polynomial. -/
theorem ratio {V:Type*}[NormedAddCommGroup V] [MeasurableSpace V]
    (μ:Measure V)(p:H→V→ℝ)(A:H→V→E)(k:ℕ){C L c b D:ℝ}
    (hC:0<C)(hL:0<L)(hc:0<c)(hb:0≤b)(hD:0≤D)
    (hi:Integrable (fun y:V=>exp (-(c/4)*‖y‖^2)) μ)
    (hp:∀x,Integrable (p x) μ)(hpos:∀x y,0≤p x y)
    (hupper:∀x y,p x y≤C*exp (-c*‖y‖^2))(hlower:∀x,L*exp (-b*‖x‖^2)≤∫y,p x y ∂μ)
    (hm:∀x,AEStronglyMeasurable (A x) μ)(hmn:AEStronglyMeasurable (fun y:V=>‖y‖) μ)
    (hA:∀x y,‖A x y‖≤D*(1+‖x‖+‖y‖)^k*p x y):
    ∃M≥0,∀x,‖∫y,A x y ∂μ‖≤M*(1+‖x‖)^k*(∫y,p x y ∂μ):=by
  obtain ⟨B,hB,h⟩:=retained_polynomial_moment μ k hC hL hc hb hi
  refine ⟨D*B,mul_nonneg hD hB.le,?_⟩
  intro x
  let w:=fun y:V=>(1+‖x‖+‖y‖)^k
  obtain ⟨hI,hR⟩:=h ‖x‖ (p x) w (norm_nonneg _) (hp x) (hpos x) (hupper x) (hlower x)
    ((aestronglyMeasurable_const.add hmn).pow k) (fun y=>by dsimp [w];positivity) (fun _=>le_rfl)
  let mass:=∫y,p x y ∂μ
  have hmpos:0<mass:=lt_of_lt_of_le (by positivity) (hlower x)
  have hI':Integrable (fun y=>D*(w y*p x y)) μ:=hI.const_mul D
  have hA':Integrable (A x) μ:=hI'.mono' (hm x) (ae_of_all μ (fun y=>by simpa only [←mul_assoc] using hA x y))
  calc
    ‖∫y,A x y ∂μ‖ ≤ ∫y,‖A x y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫y,D*(w y*p x y) ∂μ := integral_mono hA'.norm hI' (fun y=>by simpa only [←mul_assoc] using hA x y)
    _ = D*(∫y,w y*p x y ∂μ) := integral_const_mul _ _
    _ ≤ D*((B*(1+‖x‖)^k)*mass):=mul_le_mul_of_nonneg_left ((div_le_iff₀ hmpos).mp hR) hD
    _ = _:=by dsimp only [mass];ring

/-- Normalize the very same positive marginal at the evaluation point before
composing with log. It is the conditional moment estimate, not the lower Gaussian
tail reciprocal, that controls all positive-order logarithmic derivatives. -/
theorem log_ratio {p:H→ℝ}(hp:ContDiff ℝ ∞ p)(hpos:∀x,0<p x)
    (d:ℕ→ℕ)(hR:∀n,∃C≥0,∀x,‖iteratedFDeriv ℝ n p x‖≤C*(1+‖x‖)^(d n)*p x)(n:ℕ):
    ∃C≥0,∃deg:ℕ,∀x,‖iteratedFDeriv ℝ (n+1) (log ∘ p) x‖≤C*(1+‖x‖)^deg:=by
  classical
  choose B hB hJ using hR
  let k:=n+1
  let S:=Finset.range (k+1)
  let P:=1+∑j∈S,B j
  let D:=∑j∈S,d j
  let A:=1+∑j∈S,‖iteratedFDeriv ℝ j log 1‖
  have hP:1≤P:=le_add_of_nonneg_right (Finset.sum_nonneg fun j _=>hB j)
  have hA:1≤A:=le_add_of_nonneg_right (Finset.sum_nonneg fun j _=>norm_nonneg _)
  refine ⟨(k.factorial:ℝ)*A*P^k,by positivity, D*k,?_⟩
  intro x
  let M:=fun y=> (p x)⁻¹ • p y
  have hM:M x=1:=inv_mul_cancel₀ (hpos x).ne'
  have hmc:ContDiff ℝ ∞ M:=hp.const_smul _
  have hmp(y:H):M y∈Ioi 0:=mul_pos (inv_pos.mpr (hpos x)) (hpos y)
  have hg:ContDiffOn ℝ ∞ log (Ioi 0):=contDiffOn_id.log (fun _ ht=>ht.ne')
  have hL:ContDiff ℝ ∞ (log ∘ M):=hmc.log (fun y=>(hmp y).ne')
  have hC (j:ℕ)(hj:j≤k):‖iteratedFDerivWithin ℝ j log (Ioi 0) (M x)‖≤A:=by
    rw [hM,iteratedFDerivWithin_of_isOpen j isOpen_Ioi (show (1:ℝ)∈Ioi (0:ℝ) from Set.mem_Ioi.mpr (zero_lt_one : (0:ℝ)<1))]
    have h:=Finset.single_le_sum (s:=S) (f:=fun i=>‖iteratedFDeriv ℝ i log 1‖) (fun i _=>norm_nonneg _) (show j∈S from Finset.mem_range.mpr (by omega))
    dsimp [A];linarith
  have hD(j:ℕ)(hj:1≤j)(hjk:j≤k):‖iteratedFDerivWithin ℝ j M univ x‖≤(P*(1+‖x‖)^D)^j:=by
    have hs:j∈S:=Finset.mem_range.mpr (by omega)
    have hb:B j≤P:=((Finset.single_le_sum (s:=S) (f:=B) (fun i _=>hB i) hs)).trans (le_add_of_nonneg_left zero_le_one)
    have hdd:d j≤D:=Finset.single_le_sum (s:=S) (f:=d) (fun i _=>Nat.zero_le _) hs
    rw [iteratedFDerivWithin_univ,show M=(fun y=>(p x)⁻¹ • p y) from rfl,
      iteratedFDeriv_const_smul_apply' (hp.of_le (by simp)).contDiffAt,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hpos x).le)]
    calc
      _ ≤ (p x)⁻¹*(B j*(1+‖x‖)^(d j)*p x):=mul_le_mul_of_nonneg_left (hJ j x) (inv_nonneg.mpr (hpos x).le)
      _ = B j*(1+‖x‖)^(d j):=by field_simp [(hpos x).ne']
      _ ≤ P*(1+‖x‖)^D:=mul_le_mul hb (pow_le_pow_right₀ (by linarith [norm_nonneg x]) hdd) (by positivity) (by linarith)
      _ ≤ _:=le_self_pow₀ (one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ (by linarith [norm_nonneg x]))) (by omega)
  have h:=norm_iteratedFDerivWithin_comp_le hg hmc.contDiffOn (by simp : (k:ℕ∞ω)≤∞)
    isOpen_Ioi.uniqueDiffOn uniqueDiffOn_univ (fun y _=>hmp y) (mem_univ x) hC hD
  have eq:log ∘ p=(fun _=>log (p x))+(log ∘ M):=by
    funext y;change log (p y)=log (p x)+log ((p x)⁻¹*p y)
    rw [log_mul (inv_ne_zero (hpos x).ne') (hpos y).ne',log_inv];ring
  rw [eq,iteratedFDeriv_add contDiff_const (hL.of_le (by simp)),iteratedFDeriv_const_of_ne (show k≠0 by omega),zero_add]
  simpa only [iteratedFDerivWithin_univ,mul_pow,←pow_mul,←mul_assoc] using h
end
end ColdStartV13.VisitTerminalNormalizedMarginalRatio
#print axioms ColdStartV13.VisitTerminalNormalizedMarginalRatio.ratio
#print axioms ColdStartV13.VisitTerminalNormalizedMarginalRatio.log_ratio
