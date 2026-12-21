import ColdStartV13.VisitTerminalUniformMarginal
import ColdStartV13.VisitTerminalObservedImpulseEnvelope
namespace ColdStartV13.VisitTerminalUniformAffineEnvelope
open Real Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitTerminalSignedNativeNumerator ColdStartV13.VisitFiniteGaussianProjection
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 800000
variable {X Y E:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][NormedAddCommGroup Y][NormedSpace ℝ Y]
 [NormedAddCommGroup E][NormedSpace ℝ E]

/-- Uniform derivative ratios and Gaussian caps through the very same bounded
linear change for all gains in the active window. No measurable choice of a
Haar multiplier is needed: retained log derivatives and conditional marks
cancel that gain-dependent positive factor. -/
theorem pull (S:Set ℝ)(A:ℝ→X≃L[ℝ]Y) {P R:ℝ}(hP:1≤P)(hR:1≤R)
    (hA:∀s∈S,‖(A s).toContinuousLinearMap‖≤P)
    (hAi:∀s∈S,‖(A s).symm.toContinuousLinearMap‖≤R)
    (p:Y→ℝ)(ht:TameRatio p 1)(F:Y→E)(hF:ContDiff ℝ ∞ F)(hFrel:Relative F p):
    let g:=fun s x=>p (A s x)
    let j:=fun s x=>F (A s x)
    (∃C L c b:ℝ,0<C ∧ 0<L ∧ 0<c ∧ 0<b ∧
      (∀s∈S,∀x,g s x≤C*exp (-c*‖x‖^2)) ∧
      (∀s∈S,∀x,L*exp (-b*‖x‖^2)≤g s x)) ∧
    ∀n:ℕ,∃D≥0,∃k:ℕ,∀s∈S,∀x,‖iteratedFDeriv ℝ n (j s) x‖≤D*(1+‖x‖)^k*g s x:=by
  intro g j
  obtain ⟨_,C,L,c,b,_,hC,hL,hc,hb,_,hUp,hLo,_⟩:=ht
  have hP0:0<P:=zero_lt_one.trans_le hP
  have hR0:0<R:=zero_lt_one.trans_le hR
  have hpos(z:Y):0≤p z:=(by positivity:0≤L*exp (-b*‖z‖^2)).trans (hLo z)
  have fwd(s:ℝ)(hs:s∈S)(x:X):‖A s x‖≤P*‖x‖:=
    ((A s).toContinuousLinearMap.le_opNorm x).trans (mul_le_mul_of_nonneg_right (hA s hs) (norm_nonneg _))
  have inv(s:ℝ)(hs:s∈S)(x:X):‖x‖≤R*‖A s x‖:=by
    calc
      _ = ‖(A s).symm (A s x)‖:=by rw [(A s).symm_apply_apply]
      _ ≤ ‖(A s).symm.toContinuousLinearMap‖*‖A s x‖:=(A s).symm.toContinuousLinearMap.le_opNorm _
      _ ≤ _:=mul_le_mul_of_nonneg_right (hAi s hs) (norm_nonneg _)
  refine ⟨⟨C,L,c/R^2,b*P^2,hC,hL,by positivity,by positivity,?_,?_⟩,?_⟩
  · intro s hs x
    have hh:(‖x‖/R)^2≤‖A s x‖^2:=pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hR0).2 (by simpa only [mul_comm] using inv s hs x)) 2
    rw [div_pow,div_le_iff₀ (by positivity)] at hh
    refine (hUp (A s x)).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC.le)
    have h':c*‖x‖^2/R^2≤c*‖A s x‖^2:=(div_le_iff₀ (by positivity:0<R^2)).2
      (by nlinarith only [mul_le_mul_of_nonneg_left hh hc.le])
    calc
      _ ≤ -(c*‖x‖^2/R^2):=by linarith only [h']
      _ = _:=by ring
  · intro s hs x
    refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hL.le).trans (hLo (A s x))
    have hh:=pow_le_pow_left₀ (norm_nonneg _) (fwd s hs x) 2
    rw [mul_pow] at hh
    nlinarith only [mul_le_mul_of_nonneg_left hh hb.le]
  · intro n
    obtain ⟨D,hD,k,hJ⟩:=hFrel n
    refine ⟨P^n*D*P^k,by positivity,k,?_⟩
    intro s hs x
    let T: X→L[ℝ]Y := (A s).toContinuousLinearMap
    have hx:1+‖T x‖≤P*(1+‖x‖):=by
      calc
        _ ≤ P+P*‖x‖:=add_le_add hP (fwd s hs x)
        _ = _:=by ring
    change ‖iteratedFDeriv ℝ n (F ∘ T) x‖≤_
    rw [T.iteratedFDeriv_comp_right hF x (by simp)]
    refine ((iteratedFDeriv ℝ n F (T x)).norm_compContinuousLinearMap_le _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    calc
      _ ≤ D*(1+‖T x‖)^k*p (T x)*‖T‖^n:=
        mul_le_mul_of_nonneg_right (hJ _) (pow_nonneg (norm_nonneg _) _)
      _ ≤ D*(P*(1+‖x‖))^k*p (T x)*P^n:=
        mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx _) hD) (hpos _))
          (pow_le_pow_left₀ (norm_nonneg _) (hA s hs) _) (by positivity)
          (mul_nonneg (mul_nonneg hD (by positivity)) (hpos _))
      _ = _:=by change _=P^n*D*P^k*(1+‖x‖)^k*p (T x);rw [mul_pow];ring
end
end ColdStartV13.VisitTerminalUniformAffineEnvelope
#print axioms ColdStartV13.VisitTerminalUniformAffineEnvelope.pull
namespace ColdStartV13.VisitTerminalPhysicalObservationChartBounds
open Real Set ContinuousLinearMap
open ColdStartV13.VisitTerminalObservedImpulseEnvelope
noncomputable section
set_option maxHeartbeats 500000
variable {H V E:Type*}[NormedAddCommGroup H][NormedSpace ℝ H][FiniteDimensional ℝ H]
  [NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V]
  [NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]

/-- Bounds for the actual affine noisy-row shear; the inverse only loses the
true observation's standard deviation. Needed to use a common Gaussian cap
and derivative-ratio constants on an entire physical compact window. -/
theorem actual (C:H×V→L[ℝ]E){σ:ℝ}(hσ:0<σ):
    let J:=shear C σ hσ.ne'
    ‖J.toContinuousLinearMap‖≤1+‖C‖+σ ∧
      ‖J.symm.toContinuousLinearMap‖≤1+σ⁻¹*(1+‖C‖):=by
  intro J
  have hC:0≤‖C‖:=norm_nonneg C
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    change max (max ‖x.1.1‖ ‖C x.1+σ • x.2‖) ‖x.1.2‖≤_
    have hh:‖x.1.1‖≤‖x‖:=(norm_fst_le x.1).trans (norm_fst_le x)
    have hv:‖x.1.2‖≤‖x‖:=(norm_snd_le x.1).trans (norm_fst_le x)
    have hr:1≤1+‖C‖+σ:=by linarith
    apply max_le (max_le (hh.trans (le_mul_of_one_le_left (norm_nonneg _) hr)) ?_)
      (hv.trans (le_mul_of_one_le_left (norm_nonneg _) hr))
    calc
      _ ≤ ‖C x.1‖+‖σ • x.2‖:=norm_add_le _ _
      _ ≤ ‖C‖*‖x‖+σ*‖x‖:=by
        rw [norm_smul,Real.norm_of_nonneg hσ.le]
        exact add_le_add ((C.le_opNorm x.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le _) hC))
          (mul_le_mul_of_nonneg_left (norm_snd_le _) hσ.le)
      _ ≤ _:=by nlinarith only [norm_nonneg x]
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    change max (max ‖y.1.1‖ ‖y.2‖) ‖σ⁻¹ • (y.1.2-C (y.1.1,y.2))‖≤_
    have hh:‖y.1.1‖≤‖y‖:=(norm_fst_le y.1).trans (norm_fst_le y)
    have hv:‖y.2‖≤‖y‖:=norm_snd_le y
    have ho:‖y.1.2‖≤‖y‖:=(norm_snd_le y.1).trans (norm_fst_le y)
    have hs:‖(y.1.1,y.2)‖≤‖y‖:=max_le hh hv
    have hr:1≤1+σ⁻¹*(1+‖C‖):=le_add_of_nonneg_right (by positivity)
    apply max_le (max_le (hh.trans (le_mul_of_one_le_left (norm_nonneg _) hr))
      (hv.trans (le_mul_of_one_le_left (norm_nonneg _) hr))) ?_
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)]
    calc
      _ ≤ σ⁻¹*(‖y.1.2‖+‖C (y.1.1,y.2)‖):=mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ σ⁻¹*(‖y‖+‖C‖*‖y‖):=mul_le_mul_of_nonneg_left
        (add_le_add ho ((C.le_opNorm _).trans (mul_le_mul_of_nonneg_left hs hC))) (by positivity)
      _ = (σ⁻¹*(1+‖C‖))*‖y‖:=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
end
end ColdStartV13.VisitTerminalPhysicalObservationChartBounds
#print axioms ColdStartV13.VisitTerminalPhysicalObservationChartBounds.actual
