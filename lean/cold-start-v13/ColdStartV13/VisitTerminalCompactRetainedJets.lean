import ColdStartV13.VisitTerminalActualCompactGain
namespace ColdStartV13.VisitTerminalUniformLogQuotient
open Set Real Filter MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitTerminalUniformMarginal ColdStartV13.VisitTerminalNormalizedMarkQuotient
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 850000
variable {H E:Type*}[NormedAddCommGroup H][NormedSpace ℝ H][NormedAddCommGroup E][NormedSpace ℝ E]

/-- Canonical observed logarithmic derivative ratio uniformly over one set of
physical gains. The jet is centered at its true observed mass, not at a
lower Gaussian envelope or an approximating comparison law. -/
theorem log_ratio (S:Set ℝ)(f:ℝ→H→ℝ)
    (hF:∀s∈S,ContDiff ℝ ∞ (f s))(hposF:∀s∈S,∀x,0<f s x)
    (d:ℕ→ℕ)(hR:∀n,∃C≥0,∀s∈S,∀x,‖iteratedFDeriv ℝ n (f s) x‖≤C*(1+‖x‖)^(d n)*f s x)(n:ℕ):
    ∃C≥0,∃deg:ℕ,∀s∈S,∀x,‖iteratedFDeriv ℝ (n+1) (log ∘ f s) x‖≤C*(1+‖x‖)^deg:=by
  classical
  choose B hB hJ using hR
  let k:=n+1
  let T:=Finset.range (k+1)
  let P:=1+∑j∈T,B j
  let D:=∑j∈T,d j
  let A:=1+∑j∈T,‖iteratedFDeriv ℝ j log 1‖
  have hP:1≤P:=le_add_of_nonneg_right (Finset.sum_nonneg fun j _=>hB j)
  have hA:1≤A:=le_add_of_nonneg_right (Finset.sum_nonneg fun j _=>norm_nonneg _)
  refine ⟨(k.factorial:ℝ)*A*P^k,by positivity, D*k,?_⟩
  intro s hs x
  let p := f s
  have hp : ContDiff ℝ ∞ p := hF s hs
  have hpos : ∀x,0<p x := hposF s hs
  change ‖iteratedFDeriv ℝ (n+1) (log ∘ p) x‖≤_
  let M:=fun y=> (p x)⁻¹ • p y
  have hM:M x=1:=inv_mul_cancel₀ (hpos x).ne'
  have hmc:ContDiff ℝ ∞ M:=hp.const_smul _
  have hmp(y:H):M y∈Ioi 0:=mul_pos (inv_pos.mpr (hpos x)) (hpos y)
  have hg:ContDiffOn ℝ ∞ log (Ioi 0):=contDiffOn_id.log (fun _ ht=>ht.ne')
  have hL:ContDiff ℝ ∞ (log ∘ M):=hmc.log (fun y=>(hmp y).ne')
  have hC (j:ℕ)(hj:j≤k):‖iteratedFDerivWithin ℝ j log (Ioi 0) (M x)‖≤A:=by
    rw [hM,iteratedFDerivWithin_of_isOpen j isOpen_Ioi (show (1:ℝ)∈Ioi (0:ℝ) from Set.mem_Ioi.mpr (zero_lt_one : (0:ℝ)<1))]
    have h:=Finset.single_le_sum (s:=T) (f:=fun i=>‖iteratedFDeriv ℝ i log 1‖) (fun i _=>norm_nonneg _) (show j∈T from Finset.mem_range.mpr (by omega))
    dsimp [A];linarith
  have hD(j:ℕ)(hj:1≤j)(hjk:j≤k):‖iteratedFDerivWithin ℝ j M univ x‖≤(P*(1+‖x‖)^D)^j:=by
    have hmem:j∈T:=Finset.mem_range.mpr (by omega)
    have hb:B j≤P:=((Finset.single_le_sum (s:=T) (f:=B) (fun i _=>hB i) hmem)).trans (le_add_of_nonneg_left zero_le_one)
    have hdd:d j≤D:=Finset.single_le_sum (s:=T) (f:=d) (fun i _=>Nat.zero_le _) hmem
    rw [iteratedFDerivWithin_univ,show M=(fun y=>(p x)⁻¹ • p y) from rfl,
      iteratedFDeriv_const_smul_apply' (hp.of_le (by simp)).contDiffAt,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hpos x).le)]
    calc
      _ ≤ (p x)⁻¹*(B j*(1+‖x‖)^(d j)*p x):=mul_le_mul_of_nonneg_left (hJ j s hs x) (inv_nonneg.mpr (hpos x).le)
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
end ColdStartV13.VisitTerminalUniformLogQuotient
#print axioms ColdStartV13.VisitTerminalUniformLogQuotient.log_ratio
namespace ColdStartV13.VisitTerminalCompactRetainedJets
open Set Real MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitTerminalActualCompactGain ColdStartV13.VisitScaledPrecisionGain
open ColdStartV13.VisitTerminalSignedNativeNumerator ColdStartV13.VisitFiniteGaussianProjection
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 800000
variable {X V G E:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][FiniteDimensional ℝ X]
 [NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]
 [NormedAddCommGroup G][InnerProductSpace ℝ G][FiniteDimensional ℝ G]
 [NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]

/-- On the original compact precision interval, the true observed signed
numerator and the true positive normalizer have all horizontal jet ratios.
The full bank can already include the shared Gaussian row; no per-side
conditional moment is assumed. -/
theorem actual (C:X×V→L[ℝ]G){χ h a v:ℝ}(hχ:0≤χ)(hχ':χ≤128/127)(hh:0≤h)(hh':h≤1/10)
    (ha:10≤a)(hav:a≤v)(hv:h*(v+2)≤3/2)
    (p:((X×V)×G)→ℝ)(hp:TameRatio p 1)(hP:ContDiff ℝ ∞ p)(hpR:Relative p p)
    (F:((X×V)×G)→E)(hF:ContDiff ℝ ∞ F)(hFR:Relative F p):
    let β:=scaledGain χ h
    let T:=fun q=>(chart C (β q)).symm
    let g:=fun q x=>p (T q x)
    let f:=fun q x=>F (T q x)
    let mass:=fun q x=>∫k:V,g q (x,k)
    let num:=fun q x=>∫k:V,f q (x,k)
    (∀q∈Icc a v,∀x,0<mass q x) ∧
    (∀q∈Icc a v,ContDiff ℝ ∞ (mass q) ∧ ContDiff ℝ ∞ (num q)) ∧
    (∀n:ℕ,∃D≥0,∃k:ℕ,∀q∈Icc a v,∀x,‖iteratedFDeriv ℝ n (num q) x‖≤D*(1+‖x‖)^k*mass q x) ∧
    (∀n:ℕ,∃D≥0,∃k:ℕ,∀q∈Icc a v,∀x,‖iteratedFDeriv ℝ n (mass q) x‖≤D*(1+‖x‖)^k*mass q x) ∧
    (∀n:ℕ,∃D≥0,∃k:ℕ,∀q∈Icc a v,∀x,‖iteratedFDeriv ℝ (n+1) (log ∘ mass q) x‖≤D*(1+‖x‖)^k):=by
  classical
  intro β T g f mass num
  have hg(s:ℝ):ContDiff ℝ ∞ (g s):=hP.comp (T s).contDiff
  have hf(s:ℝ):ContDiff ℝ ∞ (f s):=hF.comp (T s).contDiff
  obtain ⟨_,⟨B,L,κ,b,hB,hL,hκ,hb,hU,hLower⟩,hF'⟩:=
    VisitTerminalActualCompactGain.actual C hχ hχ' hh hh' ha hav hv p hp F hF hFR
  have hP':= (VisitTerminalActualCompactGain.actual C hχ hχ' hh hh' ha hav hv p hp p hP hpR).2.2
  choose D hD φ hJ using hF'
  choose A hA k hK using hP'
  obtain ⟨hm0,hn,hN⟩:=VisitTerminalUniformMarginal.signedJets g f hav hB hL hκ hb (fun s _=>hg s)
    (fun s _=>hf s) hU hLower φ (fun n=>⟨D n,hD n,hJ n⟩)
  obtain ⟨_,hm,hmR⟩:=VisitTerminalUniformMarginal.signedJets g g hav hB hL hκ hb (fun s _=>hg s)
    (fun s _=>hg s) hU hLower k (fun n=>⟨A n,hA n,hK n⟩)
  refine ⟨hm0,fun s hs=>⟨hm s hs,hn s hs⟩,?_,?_,?_⟩
  · intro n
    obtain ⟨R,hR,hR'⟩:=hN n
    exact ⟨R,hR,φ n,hR'⟩
  · intro n
    obtain ⟨D,hD,hD'⟩:=hmR n
    exact ⟨D,hD,k n,hD'⟩
  · exact VisitTerminalUniformLogQuotient.log_ratio (Icc a v) mass hm hm0 k hmR
end
end ColdStartV13.VisitTerminalCompactRetainedJets
#print axioms ColdStartV13.VisitTerminalCompactRetainedJets.actual
