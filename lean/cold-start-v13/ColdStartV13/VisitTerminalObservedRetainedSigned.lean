import ColdStartV13.VisitTerminalSignedNativeNumerator
namespace ColdStartV13.VisitTerminalObservedSignedPayload
open Real Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitTerminalSignedNativeNumerator
open ColdStartV13.VisitTerminalObservedImpulseEnvelope ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitStackPrechartLogProduct ColdStartV13.VisitStackExponentialDensityJet ColdStartV13.VisitStackPolynomialLogTransport
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 850000
variable {X Y E:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][NormedAddCommGroup Y][NormedSpace ℝ Y]
 [NormedAddCommGroup E][NormedSpace ℝ E]

theorem pull {f:Y→E}{p:Y→ℝ}(hf:ContDiff ℝ ∞ f)(hR:Relative f p)(hp:∀x,0≤p x)
    (T:X→L[ℝ]Y):Relative (f ∘ T) (p ∘ T):=by
  intro n
  obtain ⟨D,hD,k,hJ⟩:=hR n
  let A:=1+‖T‖
  have hA:1≤A:=le_add_of_nonneg_right (norm_nonneg _)
  refine ⟨‖T‖^n*D*A^k,by positivity,k,?_⟩
  intro x
  have hUp:1+‖T x‖≤A*(1+‖x‖):=by
    dsimp only [A]
    nlinarith only [T.le_opNorm x,norm_nonneg x,norm_nonneg T]
  rw [T.iteratedFDeriv_comp_right hf x (by simp)]
  refine ((iteratedFDeriv ℝ n f (T x)).norm_compContinuousLinearMap_le _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Function.comp_apply]
  calc
    _ ≤ D*(1+‖T x‖)^k*p (T x)*‖T‖^n:=mul_le_mul_of_nonneg_right (hJ (T x)) (by positivity)
    _ ≤ D*(A*(1+‖x‖))^k*p (T x)*‖T‖^n:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hUp _) hD) (hp _))
        (pow_nonneg (norm_nonneg _) _)
    _ = _:=by rw [mul_pow];ring

theorem scale {f:X→E}{p:X→ℝ}(hf:ContDiff ℝ ∞ f)(hR:Relative f p){c:ℝ}(hc:0<c):
    Relative (fun x=>c • f x) (fun x=>p x*c):=by
  intro n
  obtain ⟨D,hD,k,hD'⟩:=hR n
  refine ⟨D,hD,k,?_⟩
  intro x
  rw [iteratedFDeriv_const_smul_apply' (hf.of_le (by simp)).contDiffAt,norm_smul,Real.norm_of_nonneg hc.le]
  exact (mul_le_mul_of_nonneg_left (hD' x) hc.le).trans_eq (by ring)

variable {H V G:Type*}[NormedAddCommGroup H][NormedSpace ℝ H][FiniteDimensional ℝ H]
 [NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V]
 [NormedAddCommGroup G][InnerProductSpace ℝ G][FiniteDimensional ℝ G]
 [MeasurableSpace G][BorelSpace G]

omit [MeasurableSpace G] [BorelSpace G] in
/-- The very same full-bank observed density and signed conditional numerator. The
Haar factor c from the exact observed chart is applied to both; the original
momentum mark is never taken from a separately re-noised source. -/
theorem actual (p:H×V→ℝ)(hp:ContDiff ℝ ω p)(hp0:∀x,0<p x)
    (F:H×V→E)(hF:ContDiff ℝ ∞ F)(hA:Relative (fun x=>p x • F x) p)
    (C:H×V→L[ℝ]G)(σ:ℝ)(hσ:0<σ)(c:ℝ)(hc:0<c):
    let J:=shear C σ hσ.ne'
    let g:=fun x=>pairDensity p (J.symm x)*c
    let n:=fun x=>g x • F (J.symm x).1
    ContDiff ℝ ∞ n ∧ Relative n g :=by
  intro J g n
  let T:((H×G)×V)→L[ℝ](H×V):=(ContinuousLinearMap.fst ℝ _ _).comp J.symm.toContinuousLinearMap
  let P:((H×G)×V)→L[ℝ]G:=(ContinuousLinearMap.snd ℝ _ _).comp J.symm.toContinuousLinearMap
  let a:=fun x:((H×G)×V)=>p (T x) • F (T x)
  let b:=stdDensity ∘ P
  have ha:ContDiff ℝ ∞ a:=(hp.of_le (by simp) |>.smul hF).comp T.contDiff
  have hb:ContDiff ℝ ω b:=by
    rw [show b=(fun x=>exp (gaussLog (P x))) from funext (fun x=>stdDensity_exp_log (P x))]
    exact (gaussLogAnalytic.comp P.contDiff).exp
  have hA':Relative a (p ∘ T):=pull ((hp.of_le (by simp)).smul hF) hA (fun x=>(hp0 x).le) T
  have hB':Relative b b:=by
    intro k
    obtain ⟨A,hA,t⟩:=poly_comp gaussLog P gaussLogAnalytic P.contDiff (gaussLog_jet k) (VisitStackBoundedJetLinear.linear P k) P.lipschitzWith
    refine ⟨(k.factorial:ℝ)*A^k,by positivity,1*k,?_⟩
    intro x
    have h:=exp_ratio (gaussLog ∘ P) (gaussLogAnalytic.comp P.contDiff) hA t x
    change ‖iteratedFDeriv ℝ k (fun y=>stdDensity (P y)) x‖ ≤ _ * stdDensity (P x)
    simpa only [Function.comp_apply,←stdDensity_exp_log] using h
  have eq:n=(fun x=>c • ((b x) • a x)):=by
    funext x
    change (p (T x)*stdDensity (P x)*c) • F (T x)=c • (stdDensity (P x) • (p (T x) • F (T x)))
    rw [smul_smul,smul_smul,show p (T x)*stdDensity (P x)*c=c*stdDensity (P x)*p (T x) by ring]
  rw [eq]
  refine ⟨((hb.of_le (by simp)).smul ha).const_smul _,?_⟩
  exact scale ((hb.of_le (by simp)).smul ha)
    (smul ha (hb.of_le (by simp)) (fun x=>(hp0 _).le) (fun x=>(stdDensity_pos _).le) hA' hB') hc
end
end ColdStartV13.VisitTerminalObservedSignedPayload
#print axioms ColdStartV13.VisitTerminalObservedSignedPayload.actual

namespace ColdStartV13.VisitTerminalRetainedSignedProjection
open Set Real Filter MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitTerminalSignedNativeNumerator ColdStartV13.VisitTerminalFiniteMarginalJets
open ColdStartV13.VisitGaussianProjectionMoments ColdStartV13.VisitFiniteGaussianProjection
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 950000
variable {X V E:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
 [NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]
 [NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]

/-- Signed mark on the same true observation density. Every derivative of the
integrated mark is controlled relative to the exact positive observed marginal,
using the actual normalized conditional moments of the discarded Haar bank. -/
theorem signed (p:X×V→ℝ)(hp:ContDiff ℝ ∞ p)(ht:TameRatio p 1)(F:X×V→E)
    (hF:ContDiff ℝ ∞ F)(hR:Relative F p):
    let mass:=fun x=>∫v:V,p (x,v)
    let num:=fun x=>∫v:V,F (x,v)
    ContDiff ℝ ∞ num ∧ Relative num mass:=by
  intro mass num
  obtain ⟨_,C,L,c,b,_,hC,hL,hc,hb,_,hUp,hLo,_⟩:=ht
  let I:=ContinuousLinearMap.inl ℝ X V
  let J:=fun (n:ℕ)(x:X)(v:V)=>iteratedFDeriv ℝ n (fun y=>F (y,v)) x
  have hco(n:ℕ)(x:X):Continuous (J n x):=by
    let P:=ContinuousMultilinearMap.compContinuousLinearMapL (F:=E) (fun _:Fin n=>I)
    have h:Continuous (fun v:V=>P (iteratedFDeriv ℝ n F (x,v))):=P.continuous.comp
      ((hF.continuous_iteratedFDeriv (by simp)).comp (continuous_const.prodMk continuous_id))
    exact h.congr (fun v=>(slice_jet F hF n x v).symm)
  have hpos(z:X×V):0<p z:=lt_of_lt_of_le (by positivity) (hLo z)
  have hgCap(t:ℝ)(ht:0<t):Integrable (fun v:V=>exp (-t*‖v‖^2)) volume:=
    PosteriorEntropyEnvelope.gaussian_volume_integrable ht
  have hvUp {a:ℝ}(ha:0≤a)(x:X)(v:V):exp (-a*‖(x,v)‖^2)≤exp (-a*‖v‖^2):=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (x,v)) 2) (by linarith))
  have hU(x:X)(v:V):p (x,v)≤C*exp (-c*‖v‖^2):=
    (hUp _).trans (mul_le_mul_of_nonneg_left (hvUp hc.le x v) hC.le)
  have hInt(x:X):Integrable (fun v:V=>p (x,v)) volume:=by
    refine ((hgCap c hc).const_mul C).mono' ((hp.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ (fun v=>?_))
    rw [Real.norm_of_nonneg (hpos _).le];exact hU x v
  obtain ⟨L',hL',hLow⟩:=marginal_lower_of_joint volume p hL hb.le hInt hLo (hgCap b hb) (integral_exp_pos (hgCap b hb))
  have hDom(n:ℕ):∃B:V→ℝ,Integrable B volume ∧ ∀x v,‖J n x v‖≤B v:=by
    obtain ⟨D,hD,k,hD'⟩:=hR n
    obtain ⟨B,hB,hAbs⟩:=SourceGaussianTails.polynomial_absorbed_in_gaussian hc k
    refine ⟨fun v=>(D*C*B)*exp (-(c/2)*‖v‖^2),(hgCap _ (by positivity)).const_mul _,?_⟩
    intro x v
    let w:X×V:=(x,v)
    calc
      ‖J n x v‖ ≤ D*(1+‖w‖)^k*p w:=(slice_bound F hF n x v).trans (hD' w)
      _ ≤ D*(1+‖w‖)^k*(C*exp (-c*‖w‖^2)):=mul_le_mul_of_nonneg_left (hUp w) (by positivity)
      _ = (D*C)*((1+‖w‖)^k*exp (-c*‖w‖^2)):=by ring
      _ ≤ (D*C)*(B*exp (-(c/2)*‖w‖^2)):=mul_le_mul_of_nonneg_left (hAbs _ (norm_nonneg _)) (mul_nonneg hD hC.le)
      _ ≤ _:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_left (hvUp (by linarith) x v) (by positivity)
  have hs(v:V):ContDiff ℝ ∞ (fun x=>F (x,v)):=hF.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨hN,hJ⟩:=horizontal volume (fun x v=>F (x,v)) hs (fun n x=>(hco n x).aestronglyMeasurable) hDom
  refine ⟨hN,?_⟩
  intro n
  obtain ⟨D,hD,k,hD'⟩:=hR n
  have he(x:X)(v:V):‖J n x v‖≤D*(1+‖x‖+‖v‖)^k*p (x,v):=by
    have hz:‖(x,v)‖≤‖x‖+‖v‖:=max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    exact ((slice_bound F hF n x v).trans (hD' _)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) hD) (hpos _).le)
  obtain ⟨D',hD',hDx⟩:=ratio volume (fun x v=>p (x,v)) (J n) k hC hL' hc hb.le hD
    (hgCap _ (by positivity)) hInt (fun x v=>(hpos (x,v)).le) hU hLow
    (fun x=>(hco n x).aestronglyMeasurable) continuous_norm.aestronglyMeasurable he
  exact ⟨D',hD',k,fun x=>by rw [hJ];exact hDx x⟩
end
end ColdStartV13.VisitTerminalRetainedSignedProjection
#print axioms ColdStartV13.VisitTerminalRetainedSignedProjection.signed
