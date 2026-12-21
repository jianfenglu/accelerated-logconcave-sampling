import ColdStartV13.V0903TimeWeakSource
import ColdStartV13.SourceGaussianTails
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace ColdStartV13.V0903TimeTestMap
open Filter MeasureTheory Real ContinuousLinearMap
open ClockWeightedDivergence (divergence)
open scoped Topology
noncomputable section
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The test law on the moving source differentiates against the sum of
the true pushed source velocity and the physical row clock. The proof
uses the source strong PDE, not a continuity hypothesis on the final
observed law or a surrogate CE velocity. -/
theorem actual (m : Measure E) [m.IsAddHaarMeasure]
    (hm : ∀a:ℝ,0<a→Integrable (fun z:E=>exp (-a*‖z‖^2)) m)
    (f j : ℝ→E→ℝ) (s : ℝ) (V : E→E)
    (hf : ContDiff ℝ 1 (f s)) (hV : ContDiff ℝ 1 V) (pos : ∀z,0<f s z)
    {N : ℝ} (vel : ∀z,‖V z‖≤N*(1+‖z‖))
    (eq : ∀z,HasDerivAt (fun t=>log (f t z)) (-divergence V z-fderiv ℝ (log ∘ f s) z (V z)) s)
    {U H a : ℝ} (hU : 0≤U) (hH : 0≤H) (ha : 0<a)
    (hOld : ∀ᶠ t in 𝓝 s,Continuous (f t) ∧ Continuous (j t) ∧ ∀z,HasDerivAt (fun r=>f r z) (j t z) t ∧
      ‖f t z‖≤U*exp (-a*‖z‖^2) ∧ ‖j t z‖≤H*exp (-a*‖z‖^2))
    (T : ℝ→E→L[ℝ]Y) (hT : ContDiffAt ℝ 1 T s)
    (φ : Y→ℝ) (hφ : ContDiff ℝ 2 φ) {K : ℝ} (hK : 0≤K) (bound : ∀x,‖φ x‖≤K ∧ ‖fderiv ℝ φ x‖≤K) :
    HasDerivAt (fun t=>∫z,f t z*φ (T t z) ∂m)
      (∫z,f s z*fderiv ℝ φ (T s z) (T s (V z)+deriv T s z) ∂m) s := by
  let G := fun z:E=>exp (-a*‖z‖^2)
  let W := fun z:E=>(1+‖z‖)*G z
  obtain ⟨C,_,poly⟩ := SourceGaussianTails.polynomial_absorbed_in_gaussian ha 1
  have wI : Integrable W m := ((hm (a/2) (by positivity)).const_mul C).mono'
    (by dsimp [W,G];fun_prop) (ae_of_all _ fun z=>by
      dsimp only [W,G];rw [norm_of_nonneg (by positivity)];simpa only [pow_one] using poly ‖z‖ (norm_nonneg _))
  have posG (z:E) : 0≤G z := (exp_pos _).le
  have J (z:E) : G z≤W z := le_mul_of_one_le_left (posG z) (by simp)
  have V' (F : E→ℝ) (h : Continuous F) (B : ℝ) (b : ∀z,‖F z‖≤B*W z) : Integrable F m :=
    (wI.const_mul B).mono' h.aestronglyMeasurable (ae_of_all _ b)
  let dt := deriv T
  let M := ‖dt s‖+1
  have M₀ : 0≤M := by dsimp [M];positivity
  have dc : ContinuousAt dt s := (hT.derivWithin (m:=0) (by norm_num)).continuousAt
  have D := hOld.and ((hT.eventually (by simp)).and (dc.norm.eventually_lt continuousAt_const
    (show ‖dt s‖<M by dsimp [M];linarith)))
  obtain ⟨δ,hδ,n⟩ := Metric.mem_nhds_iff.mp D
  let I := Metric.ball s δ
  have hs : s∈I := Metric.mem_ball_self hδ
  have hi : ∀ᶠ t in 𝓝 s,t∈I := Metric.ball_mem_nhds s hδ
  let A := fun t z=>φ (T t z)*j t z
  let B := fun t z=>f t z*fderiv ℝ φ (T t z) (dt t z)
  let F := fun t z=>f t z*φ (T t z)
  let DF := fun t z=>A t z+B t z
  have cA (t) (ht:t∈I) : Continuous (A t) := (hφ.continuous.comp (T t).continuous).mul (n ht).1.2.1
  have cB (t) (ht:t∈I) : Continuous (B t) := (n ht).1.1.mul
    (((hφ.continuous_fderiv (by norm_num)).comp (T t).continuous).clm_apply (dt t).continuous)
  have vA (t) (ht:t∈I) (z:E) : ‖A t z‖≤K*H*W z := by
    rw [show ‖A t z‖=‖φ (T t z)‖*‖j t z‖ from norm_mul ..,mul_assoc]
    exact mul_le_mul (bound _).1 (((n ht).1.2.2 z).2.2.trans (mul_le_mul_of_nonneg_left (J z) hH)) (norm_nonneg _) hK
  have vB (t) (ht:t∈I) (z:E) : ‖B t z‖≤U*K*M*W z := by
    have one : ‖z‖≤1+‖z‖ := by linarith
    have vv := ((dt t).le_opNorm z).trans (mul_le_mul (n ht).2.2.le one (norm_nonneg _) M₀)
    have e := ((fderiv ℝ φ (T t z)).le_opNorm _).trans (mul_le_mul (bound _).2 vv (norm_nonneg _) hK)
    rw [show ‖B t z‖=‖f t z‖*‖fderiv ℝ φ (T t z) (dt t z)‖ from norm_mul ..]
    exact (mul_le_mul ((n ht).1.2.2 z).2.1 e (norm_nonneg _) (mul_nonneg hU (posG _))).trans_eq (by dsimp [W];ring)
  have der (z:E) (t) (ht:t∈I) : HasDerivAt (fun r=>F r z) (DF t z) t := by
    have ht' := ((apply ℝ Y z).hasFDerivAt.comp_hasDerivAt t ((n ht).2.1.differentiableAt one_ne_zero).hasDerivAt)
    have dp := ((hφ.differentiable (by norm_num) (T t z)).hasFDerivAt.comp_hasDerivAt t ht')
    exact (((n ht).1.2.2 z).1.mul dp).congr_deriv (by change j t z*φ (T t z)+f t z*fderiv ℝ φ (T t z) (deriv T t z)=φ (T t z)*j t z+f t z*fderiv ℝ φ (T t z) (dt t z);ring)
  have hDer := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=m) (F:=F) (F':=DF)
    (Metric.ball_mem_nhds s hδ) (hi.mono (fun t ht=>((n ht).1.1.mul
      (hφ.continuous.comp (T t).continuous)).aestronglyMeasurable))
    (V' _ ((n hs).1.1.mul (hφ.continuous.comp (T s).continuous)) (U*K) (fun z=>by
      dsimp only [F];rw [norm_mul];exact (mul_le_mul ((n hs).1.2.2 z).2.1 (bound _).1 (norm_nonneg _) (by positivity)).trans
        (by rw [mul_right_comm];exact mul_le_mul_of_nonneg_left (J z) (mul_nonneg hU hK))))
    ((cA s hs).add (cB s hs)).aestronglyMeasurable
    (ae_of_all _ fun z t ht=>(norm_add_le _ _).trans ((add_le_add (vA t ht z) (vB t ht z)).trans_eq
      (by ring : _=(K*H+U*K*M)*W z)))
    (wI.const_mul (K*H+U*K*M)) (ae_of_all _ der)).2
  let ψ := φ ∘ T s
  have hψ : ContDiff ℝ 2 ψ := hφ.comp (T s).contDiff
  have dψ (z:E) : fderiv ℝ ψ z=(fderiv ℝ φ (T s z)).comp (T s) :=
    ((hφ.differentiable (by norm_num) _).hasFDerivAt.comp z (T s).hasFDerivAt).fderiv
  have hψB (z:E) : ‖fderiv ℝ ψ z (V z)‖≤(K*‖T s‖*N)*(1+‖z‖) := by
    rw [dψ,comp_apply]
    refine ((fderiv ℝ φ (T s z)).le_opNorm _).trans ?_
    exact (mul_le_mul (bound _).2 (((T s).le_opNorm _).trans (mul_le_mul_of_nonneg_left (vel z) (norm_nonneg _))) (norm_nonneg _) hK).trans_eq (by ring)
  have ib (B':ℝ) (P : E→ℝ) (hcP : Continuous P) (bnd : ∀z,‖P z‖≤B'*(1+‖z‖)) :
      Integrable (fun z=>f s z*P z) m := V' _ (hf.continuous.mul hcP) (U*B') (fun z=>by
    rw [norm_mul]
    exact (mul_le_mul ((n hs).1.2.2 z).2.1 (bnd z) (norm_nonneg _) (mul_nonneg hU (posG _))).trans_eq (by dsimp [W];ring))
  have iJ := ib _ _ ((hψ.continuous_fderiv (by norm_num)).clm_apply hV.continuous) hψB
  have iW := ib (K*N) (fun z=>‖ψ z‖*‖V z‖) ((hψ.continuous.norm).mul hV.continuous.norm) (fun z=>by
    rw [norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (mul_le_mul (bound (T s z)).1 (vel z) (norm_nonneg _) hK).trans_eq (by ring : _=(K*N)*(1+‖z‖)))
  have eW := V0903TimeWeakSource.actual m f (j s) V s hf hV pos (fun z=>((n hs).1.2.2 z).1)
    (n hs).1.2.1.measurable eq ψ hψ (V' _ (cA s hs) _ (vA s hs)) iJ
    (by
      convert iW using 1
      funext z;rw [norm_of_nonneg (pos z).le])
  apply hDer.congr_deriv
  change (∫z,A s z+B s z ∂m)=_
  rw [integral_add (V' _ (cA s hs) _ (vA s hs)) (V' _ (cB s hs) _ (vB s hs))]
  change (∫z,ψ z*j s z ∂m)+_=_
  rw [eW,←integral_add iJ (V' _ (cB s hs) _ (vB s hs))]
  apply integral_congr_ae
  exact ae_of_all _ fun z=>by dsimp only [B,dt];rw [dψ,map_add,mul_add,comp_apply]

end
end ColdStartV13.V0903TimeTestMap
#assert_standard_axioms ColdStartV13.V0903TimeTestMap.actual
