import ColdStartV13.VisitGaussianProjectionRatio
import ColdStartV13.PosteriorEntropyEnvelope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
namespace ColdStartV13.VisitTerminalFiniteMarginalJets
open Real Set Filter MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitGaussianProjectionMoments
open scoped ContDiff Topology
noncomputable section
variable {H E K:Type*}[NormedAddCommGroup H][NormedSpace ℝ H][NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace K]
set_option maxHeartbeats 800000
/-- Differentiate an actual retained density by integrating its horizontal derivatives.
Uniform in the retained variable, not an assumed Gaussian bound on the conditional law. -/
theorem horizontal (μ:Measure K)(F:H→K→E)
    (hc:∀y,ContDiff ℝ ∞ (fun x=>F x y))
    (hmeas:∀n x,AEStronglyMeasurable (fun y=>iteratedFDeriv ℝ n (fun z=>F z y) x) μ)
    (hdom:∀n,∃b:K→ℝ,Integrable b μ ∧ ∀x y,‖iteratedFDeriv ℝ n (fun z=>F z y) x‖≤b y):
    let G:=fun x=>∫y,F x y ∂μ
    ContDiff ℝ ∞ G ∧ ∀n x,iteratedFDeriv ℝ n G x=∫y,iteratedFDeriv ℝ n (fun z=>F z y) x ∂μ:=by
  intro G
  let J (n:ℕ)(x:H)(y:K):=iteratedFDeriv ℝ n (fun z=>F z y) x
  have hI(n:ℕ)(x:H):Integrable (J n x) μ:=by
    obtain ⟨b,hb,h⟩:=hdom n
    exact hb.mono' (hmeas n x) (ae_of_all μ (h x))
  have hd(n:ℕ)(x:H): HasFDerivAt (fun z=>∫y,J n z y ∂μ)
      (∫y,fderiv ℝ (fun z=>J n z y) x ∂μ) x:=by
    let L:=continuousMultilinearCurryLeftEquiv ℝ (fun _:Fin (n+1)=>H) E
    obtain ⟨b,hb,h⟩:=hdom (n+1)
    change HasFDerivAt (fun z=>∫y,J n z y ∂μ) (∫y,L (J (n+1) x y) ∂μ) x
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜:=ℝ) (μ:=μ) (F:=J n)
      (F':=fun z y=>L (J (n+1) z y)) (x₀:=x) (s:=univ) (bound:=b) (by simp)
    · exact Eventually.of_forall (hmeas n)
    · exact hI n x
    · exact L.continuous.comp_aestronglyMeasurable (hmeas (n+1) x)
    · exact ae_of_all μ (fun y z _=>by change ‖L (J (n+1) z y)‖≤_; rw [L.norm_map];exact h z y)
    · exact hb
    · apply ae_of_all μ
      intro y z _
      exact (((hc y).iteratedFDeriv_right (m:=1) (i:=n) (by simp)).differentiable_one z).hasFDerivAt
  have eq(n:ℕ):iteratedFDeriv ℝ n G=fun x=>∫y,J n x y ∂μ:=by
    induction n with
    | zero =>
      funext x
      exact ((continuousMultilinearCurryFin0 ℝ H E).symm.toLinearIsometry.integral_comp_comm (F x)).symm
    | succ n ih =>
      funext x
      apply ContinuousMultilinearMap.ext
      intro w
      let P:=ContinuousMultilinearMap.apply ℝ (fun _:Fin n=>H) E (Fin.tail w)
      let V:=ContinuousMultilinearMap.apply ℝ (fun _:Fin (n+1)=>H) E w
      let L:=continuousMultilinearCurryLeftEquiv ℝ (fun _:Fin (n+1)=>H) E
      let F₀:=fun y:H=>fun t:K=>P (J n y t)
      let D₀:=fun y:H=>fun t:K=>P.comp (L (J (n+1) y t))
      have he: (fun y=>iteratedFDeriv ℝ n G y (Fin.tail w))=(fun y=>∫t,F₀ y t ∂μ):=by
        funext y
        rw [ih,ContinuousMultilinearMap.integral_apply (hI n y)]
        rfl
      have hg:DifferentiableAt ℝ (iteratedFDeriv ℝ n G) x:=by
        rw [ih]
        exact (hd n x).differentiableAt
      rw [hg.iteratedFDeriv_succ_apply_left',he,ContinuousMultilinearMap.integral_apply (hI (n+1) x)]
      obtain ⟨b,hb,hB⟩:=hdom (n+1)
      have hM(y:H):AEStronglyMeasurable (D₀ y) μ:=by
        exact (continuous_const.clm_comp L.continuous).comp_aestronglyMeasurable (hmeas (n+1) y)
      have hdB(y:H)(t:K):‖D₀ y t‖≤‖P‖*b t:=
        ((P.opNorm_comp_le (L (J (n+1) y t))).trans (by rw [L.norm_map];exact mul_le_mul_of_nonneg_left (hB y t) (norm_nonneg _)))
      have H₀:HasFDerivAt (fun y=>∫t,F₀ y t ∂μ) (∫t,D₀ x t ∂μ) x := by
        apply hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜:=ℝ) (μ:=μ) (F:=F₀) (F':=D₀)
          (x₀:=x) (s:=univ) (bound:=fun t=>‖P‖*b t) (by simp)
        · exact Eventually.of_forall (fun y=>P.continuous.comp_aestronglyMeasurable (hmeas n y))
        · exact P.integrable_comp (hI _ _)
        · exact hM x
        · exact ae_of_all _ (fun t y _=>hdB y t)
        · exact hb.const_mul _
        · apply ae_of_all μ
          intro t y _
          exact P.hasFDerivAt.comp y (((hc t).iteratedFDeriv_right (m:=1) (i:=n) (by simp)).differentiable_one y).hasFDerivAt
      have hD:Integrable (D₀ x) μ:=(hb.const_mul ‖P‖).mono' (hM x) (ae_of_all _ (hdB x))
      rw [H₀.fderiv,ContinuousLinearMap.integral_apply hD]
      apply integral_congr_ae
      exact ae_of_all _ (fun y=>by change (L (J (n+1) x y)) (w 0) (Fin.tail w)=V (J (n+1) x y);rfl)
  refine ⟨contDiff_of_differentiable_iteratedFDeriv (fun n _=>?_),(fun n x=>congrFun (eq n) x)⟩
  rw [eq];exact fun x=>(hd n x).differentiableAt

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

section Spatial
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]
omit [CompleteSpace E] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Joint derivative equals the derivative of the literal slice restricted to horizontal
arguments. This applies at each discarded coordinate, not just almost everywhere. -/
theorem slice_jet (f:H×V→E)(hf:ContDiff ℝ ∞ f)(n:ℕ)(x:H)(v:V):
    let I:=ContinuousLinearMap.inl ℝ H V
    iteratedFDeriv ℝ n (fun y=>f (y,v)) x=
      (iteratedFDeriv ℝ n f (x,v)).compContinuousLinearMap (fun _=>I):=by
  intro I
  let g:=fun z:H×V=>f (z+(0,v))
  have hc:ContDiff ℝ ∞ g:=hf.comp (contDiff_id.add contDiff_const)
  have he:(fun y=>f (y,v))=g ∘ I:=by funext y;change _=f ((y,0)+(0,v));simp
  rw [he,I.iteratedFDeriv_comp_right hc x (by simp)]
  rw [show iteratedFDeriv ℝ n g (I x)=iteratedFDeriv ℝ n f (x,v) by
    change iteratedFDeriv ℝ n (fun z=>f (z+(0,v))) (x,0)=_
    rw [iteratedFDeriv_comp_add_right];simp]
omit [CompleteSpace E] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem slice_bound (f:H×V→E)(hf:ContDiff ℝ ∞ f)(n:ℕ)(x:H)(v:V):
    ‖iteratedFDeriv ℝ n (fun y=>f (y,v)) x‖≤‖iteratedFDeriv ℝ n f (x,v)‖:=by
  let I:=ContinuousLinearMap.inl ℝ H V
  have hI:‖I‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y=>by simp [I])
  rw [slice_jet f hf n x v]
  refine ((iteratedFDeriv ℝ n f (x,v)).norm_compContinuousLinearMap_le _).trans ?_
  simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg I) hI (n:=n)) (norm_nonneg (iteratedFDeriv ℝ n f (x,v)))

/-- Discard any finite Gaussian coordinate bank of the same law. All horizontal
density jets retain their polynomial ratio against the actual normalizer, which
yields finite polynomial normalized derivatives in the terminal (Y,O) plane. -/
theorem marginal (p:H×V→ℝ)(hω:ContDiff ℝ ∞ p) {C L c b:ℝ}(hC:0<C)(hL:0<L)(hc:0<c)(hb:0<b)
    (hu:∀z,p z≤C*exp (-c*‖z‖^2))(hl:∀z,L*exp (-b*‖z‖^2)≤p z)(d:ℕ→ℕ)
    (hR:∀n,∃D≥0,∀z,‖iteratedFDeriv ℝ n p z‖≤D*(1+‖z‖)^(d n)*p z):
    let m:=fun x=>∫v:V,p (x,v)
    ContDiff ℝ ∞ m ∧ (∀x,0<m x) ∧ ∀n,∃D≥0,∀x,‖iteratedFDeriv ℝ n m x‖≤D*(1+‖x‖)^(d n)*m x:=by
  intro m
  let I:=ContinuousLinearMap.inl ℝ H V
  let A:=fun (n:ℕ)(x:H)(v:V)=>iteratedFDeriv ℝ n (fun y=>p (y,v)) x
  have hco(n:ℕ)(x:H):Continuous (A n x):=by
    let L:=ContinuousMultilinearMap.compContinuousLinearMapL (F:=ℝ) (fun _:Fin n=>I)
    have h:Continuous (fun v:V=>L (iteratedFDeriv ℝ n p (x,v))):=L.continuous.comp ((hω.continuous_iteratedFDeriv (by simp)).comp (continuous_const.prodMk continuous_id))
    exact h.congr (fun v=>(slice_jet p hω n x v).symm)
  have hpos(z:H×V):0<p z:=lt_of_lt_of_le (by positivity) (hl z)
  have hW(n:ℕ):∃B:V→ℝ,Integrable B volume ∧ ∀x v,‖A n x v‖≤B v:=by
    obtain ⟨D,hD,hD'⟩:=hR n
    obtain ⟨B,hB,hAbs⟩:=SourceGaussianTails.polynomial_absorbed_in_gaussian hc (d n)
    refine ⟨fun v=>(D*C*B)*exp (-(c/2)*‖v‖^2),
      (PosteriorEntropyEnvelope.gaussian_volume_integrable (show 0<c/2 by positivity)).const_mul _,?_⟩
    intro x v
    let z:H×V:=(x,v)
    have hV:exp (-(c/2)*‖z‖^2)≤exp (-(c/2)*‖v‖^2):=Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le z) 2) (by linarith))
    calc
      ‖A n x v‖≤D*(1+‖z‖)^(d n)*p z:=(slice_bound p hω n x v).trans (hD' z)
      _ ≤ D*(1+‖z‖)^(d n)*(C*exp (-c*‖z‖^2)):=mul_le_mul_of_nonneg_left (hu z) (by positivity)
      _ =(D*C)*((1+‖z‖)^(d n)*exp (-c*‖z‖^2)):=by ring
      _ ≤(D*C)*(B*exp (-(c/2)*‖z‖^2)):=mul_le_mul_of_nonneg_left (hAbs _ (norm_nonneg _)) (mul_nonneg hD hC.le)
      _ ≤_:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_left hV (by positivity)
  have hS(v:V):ContDiff ℝ ∞ (fun x=>p (x,v)):=hω.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨hreg,hder⟩:=horizontal volume (fun x v=>p (x,v)) hS (fun n x=>(hco n x).aestronglyMeasurable) hW
  have hInt(x:H):Integrable (fun v:V=>p (x,v)) volume:=by
    obtain ⟨B,hB,hx⟩:=hW 0
    exact hB.mono' ((hω.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ (fun v=>by simpa only [A,norm_iteratedFDeriv_zero] using hx x v))
  have hgCap(t:ℝ)(ht:0<t):Integrable (fun v:V=>exp (-t*‖v‖^2)) volume:=PosteriorEntropyEnvelope.gaussian_volume_integrable ht
  obtain ⟨L',hL',hLow⟩:=marginal_lower_of_joint volume p hL hb.le hInt hl (hgCap b hb) (integral_exp_pos (hgCap b hb))
  have hUp(x:H)(v:V):p (x,v)≤C*exp (-c*‖v‖^2):=(hu _).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (x,v)) 2) (by linarith))) hC.le)
  refine ⟨hreg,(fun x=>lt_of_lt_of_le (by positivity) (hLow x)),?_⟩
  intro n
  obtain ⟨D,hD,hD'⟩:=hR n
  have he(x:H)(v:V):‖A n x v‖≤D*(1+‖x‖+‖v‖)^(d n)*p (x,v):=by
    have hz:‖(x,v)‖≤‖x‖+‖v‖:=max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    exact ((slice_bound p hω n x v).trans (hD' _)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) hD) (hpos _).le)
  obtain ⟨D',hD',hDx⟩:=ratio volume (fun x v=>p (x,v)) (A n) (d n) hC hL' hc hb.le hD
    (hgCap _ (by positivity)) hInt (fun x v=>(hpos (x,v)).le) hUp hLow (fun x=>(hco n x).aestronglyMeasurable)
    continuous_norm.aestronglyMeasurable he
  exact ⟨D',hD',fun x=>by rw [hder];exact hDx x⟩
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
end Spatial
end
end ColdStartV13.VisitTerminalFiniteMarginalJets
#print axioms ColdStartV13.VisitTerminalFiniteMarginalJets.horizontal
#print axioms ColdStartV13.VisitTerminalFiniteMarginalJets.ratio
#print axioms ColdStartV13.VisitTerminalFiniteMarginalJets.marginal
#print axioms ColdStartV13.VisitTerminalFiniteMarginalJets.log_ratio
