import ColdStartV13.VisitTerminalFiniteMarginalJets
import ColdStartV13.VisitTerminalSameDensityTame
namespace ColdStartV13.VisitTerminalNativeImpulseEnvelope
open Set MeasureTheory ProbabilityTheory Real ContinuousLinearMap
open ColdStartV13.VisitTerminalImpulseFiber ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalNativeLikelihood ColdStartV13.VisitTerminalPaddedFrame
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitStackPolynomialLogTransport ColdStartV13.VisitStackPrechartLogProduct
open ColdStartV13.VisitFiniteGaussianProjection ColdStartV13.VisitStackExponentialDensityJet
open ColdStartV13.VisitStackBoundedJetLinear ColdStartV13.VisitTerminalFiniteMarginalJets
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 850000

variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
theorem log_poly {f:X→ℝ}(hf:ContDiff ℝ ω f)(hf0:∀x,0<f x)(e:ℕ→ℕ)
    (hR:∀k,∃C≥0,∀x,‖iteratedFDeriv ℝ k f x‖≤C*(1+‖x‖)^(e k)*f x)(n:ℕ):
    ∃d:ℕ,PolyJets (log ∘ f) n d:=by
  classical
  choose C hC k h using log_ratio (hp:=hf.of_le (by simp)) hf0 e hR
  let I:=Finset.range (n+1)
  let A:=1+∑j∈I,C j
  let D:=∑j∈I,k j
  have hA:1≤A:=le_add_of_nonneg_right (Finset.sum_nonneg fun j _=>hC j)
  refine ⟨D,A,hA,?_⟩
  intro j hj hjn x
  have hs:j-1∈I:=Finset.mem_range.mpr (by omega)
  have hd:k (j-1)≤D:=Finset.single_le_sum (s:=I) (f:=k) (fun i _=>Nat.zero_le _) hs
  have hb:C (j-1)≤A:=(Finset.single_le_sum (s:=I) (f:=C) (fun i _=>hC i) hs).trans (le_add_of_nonneg_left zero_le_one)
  have H:=h (j-1) x
  rw [Nat.sub_add_cancel hj] at H
  exact H.trans (mul_le_mul hb (pow_le_pow_right₀ (by linarith [norm_nonneg x]) hd) (by positivity) (zero_le_one.trans hA))

theorem add_poly (f g:X→ℝ)(hf:ContDiff ℝ ω f)(hg:ContDiff ℝ ω g){n a b:ℕ}
    (hF:PolyJets f n a)(hG:PolyJets g n b):PolyJets (f+g) n (a+b):=by
  obtain ⟨F,hF,hfJ⟩:=hF
  obtain ⟨G,hG,hgJ⟩:=hG
  refine ⟨F+G,by linarith,?_⟩
  intro j hj hn x
  have hh:1≤1+‖x‖:=by linarith [norm_nonneg x]
  rw [iteratedFDeriv_add (hf.of_le (by simp)) (hg.of_le (by simp)),add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((hfJ j hj hn x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (by omega)) (by linarith)))
    ((hgJ j hj hn x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (by omega)) (by linarith))))

/-- Original (Y,N) and all unattenuated spare and nuisance rows on the actual
refreshed history. The same fixed-N density now carries both Gaussian-tame
envelopes and every analytic jet ratio. -/
theorem actual {m d:ℕ}(η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128)
    (μ:Measure (State d (m+1)))(f:State d (m+1)→ℝ)(hμ:μ=densityLaw (vol d (m+1)) f)
    (hf:ContDiff ℝ ω f)(hf0:∀x,0<f x)(ht:TameRatio f 1)
    (e:ℕ→ℕ)(hR:∀k,∃C≥0,∀x,‖iteratedFDeriv ℝ k f x‖≤C*(1+‖x‖)^(e k)*f x):
    let n:=ncol η i
    let hn:inner ℝ n n=1:=(dirs η i hη).2.2.2.2.2.1
    let A:=(bc m d).trans (physical n hn)
    let v:Measure ((Space d×Space d)×Space (rank d n)):=((volume:Measure (Space d)).prod volume).prod volume
    ∃c>0, let g:=fun x=>pairDensity f (A.symm x)*c
       (μ.prod (stdGaussian (Space d))).map A=densityLaw v g ∧
       TameRatio g 1 ∧ ContDiff ℝ ω g ∧
       (∀k,∃D≥0,∃t:ℕ,∀x,‖iteratedFDeriv ℝ k g x‖≤D*(1+‖x‖)^t*g x) ∧
       ∀x,(A x).1=(x.1.1,slot n x):=by
  intro n hn A v
  obtain ⟨c,hc,hL,htg,hs⟩:=VisitTerminalFiberDensity.original η i hη μ f hμ (hf.of_le (by simp)) ht
  let S:=(Space d×Space d)×Space (rank d n)
  let T:S→L[ℝ]State d (m+1):=(ContinuousLinearMap.fst ℝ _ _).comp A.symm.toContinuousLinearMap
  let P:S→L[ℝ]Space d:=(ContinuousLinearMap.snd ℝ _ _).comp A.symm.toContinuousLinearMap
  let u:=(log ∘ f) ∘ T
  let w:=gaussLog ∘ P
  let G:=((fun _:S=>log c)+u)+w
  have hu:ContDiff ℝ ω u:=(hf.log fun x=>(hf0 x).ne').comp T.contDiff
  have hw:ContDiff ℝ ω w:=gaussLogAnalytic.comp P.contDiff
  have hG:ContDiff ℝ ω G:=(contDiff_const.add hu).add hw
  have hg:(fun x:S=>pairDensity f (A.symm x)*c)=(fun x=>exp (G x)):=by
    funext x
    change f (T x)*stdDensity (P x)*c=exp ((log c+log (f (T x)))+gaussLog (P x))
    rw [exp_add,exp_add,exp_log hc,exp_log (hf0 _),←stdDensity_exp_log];ring
  refine ⟨c,hc,hL,htg,hg.symm ▸ hG.exp,?_,hs⟩
  intro k
  obtain ⟨r,hR'⟩:=log_poly hf hf0 e hR k
  have hU:=poly_comp (log ∘ f) T (hf.log fun x=>(hf0 x).ne') T.contDiff hR' (linear T k) T.lipschitzWith
  have hW:=poly_comp gaussLog P gaussLogAnalytic P.contDiff (gaussLog_jet k) (linear P k) P.lipschitzWith
  have hC:PolyJets (fun _:S=>log c) k 0:=by
    refine ⟨1,le_rfl,?_⟩
    intro j hj _ x
    rw [iteratedFDeriv_const_of_ne (by omega: j≠0),Pi.zero_apply,norm_zero]
    positivity
  obtain ⟨B,hB,hD⟩:=add_poly _ w (contDiff_const.add hu) hw (add_poly _ u contDiff_const hu hC hU) hW
  refine ⟨(k.factorial:ℝ)*B^k,by positivity,((0+r)+1)*k,?_⟩
  intro x
  rw [hg]
  exact exp_ratio G hG hB hD x
end
end ColdStartV13.VisitTerminalNativeImpulseEnvelope
#print axioms ColdStartV13.VisitTerminalNativeImpulseEnvelope.actual
