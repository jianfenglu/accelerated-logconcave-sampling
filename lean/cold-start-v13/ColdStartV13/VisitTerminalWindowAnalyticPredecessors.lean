import ColdStartV13.VisitTerminalExactMarkedTransport
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import ColdStartV13.VisitTerminalNativeWindowFields
import ColdStartV13.VisitTerminalSameLawMarkQuotient

/- Source component: VisitTerminalSpatialParamMeas -/
namespace ColdStartV13.VisitTerminalSpatialParamMeas
open Filter Set MeasureTheory ContinuousLinearMap
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 750000
variable {A X E:Type*} [MeasurableSpace A]
 [NormedAddCommGroup X][NormedSpace ℝ X][MeasurableSpace X][BorelSpace X]
 [NormedAddCommGroup E][NormedSpace ℝ E][MeasurableSpace E][BorelSpace E][SecondCountableTopology E]

/-- A finite coordinate derivative with an arbitrary measurable gain
or side parameter. Only the spatial sections must be differentiable.
This does not require differentiating the selected gain or choosing
jointly continuous conditional-law versions. -/
theorem direction (f:A→X→E)(hf:Measurable (Function.uncurry f))
    (hD:∀a,Differentiable ℝ (f a))(d:X):
    Measurable (fun q:A×X=>fderiv ℝ (f q.1) q.2 d):=by
  let t:=fun n:ℕ=>(1/2:ℝ)^n
  let J:=fun n (q:A×X)=>(t n)⁻¹ • (f q.1 (q.2+t n • d)-f q.1 q.2)
  have ht:Tendsto t atTop (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall fun n=>by change 0 < (1/2:ℝ)^n; positivity⟩
  refine measurable_of_tendsto_metrizable (f:=J) (fun n=>?_) ?_
  · have htX:Continuous (fun x:X=>x+t n • d):=continuous_id.add continuous_const
    exact measurable_const.smul ((hf.comp (measurable_fst.prodMk (htX.measurable.comp measurable_snd))).sub hf)
  · apply tendsto_pi_nhds.mpr
    intro q
    simpa only [J,Function.comp_def] using
      (((hD q.1 q.2).hasFDerivAt.hasLineDerivAt d).tendsto_slope_zero_right).comp ht

variable [FiniteDimensional ℝ X] [MeasurableSpace (X→L[ℝ]E)][BorelSpace (X→L[ℝ]E)]

/-- The exact Fréchet derivative follows from the finitely many measurable
directional derivatives on a basis of the original finite physical coordinate space. -/
theorem fderiv_joint (f:A→X→E)(hf:Measurable (Function.uncurry f))(hD:∀a,Differentiable ℝ (f a)):
    Measurable (fun q:A×X=>fderiv ℝ (f q.1) q.2):=by
  classical
  let b:=Module.finBasis ℝ X
  let T:=fun i:Fin (Module.finrank ℝ X)=>smulRightL ℝ X E ((b.coord i).toContinuousLinearMap)
  let M:=fun q:A×X=>∑i,T i (fderiv ℝ (f q.1) q.2 (b i))
  have hM:Measurable M:=by
    exact Finset.measurable_sum _ (fun i _=>(T i).continuous.measurable.comp (direction f hf hD (b i)))
  have e:M=(fun q:A×X=>fderiv ℝ (f q.1) q.2):=by
    funext q
    ext x
    change (∑i,T i (fderiv ℝ (f q.1) q.2 (b i))) x=(fderiv ℝ (f q.1) q.2) x
    calc
      _ = ∑i,(b.repr x) i • fderiv ℝ (f q.1) q.2 (b i) := by
        rw [_root_.sum_apply]
        apply Finset.sum_congr rfl
        intro i _
        change (b.coord i x) • fderiv ℝ (f q.1) q.2 (b i) = _
        rw [Module.Basis.coord_apply]
      _ = _ := by simpa only [map_sum,map_smul] using congrArg (fderiv ℝ (f q.1) q.2) (b.sum_repr x)
  exact e ▸ hM
end
end ColdStartV13.VisitTerminalSpatialParamMeas
#print axioms ColdStartV13.VisitTerminalSpatialParamMeas.direction
#print axioms ColdStartV13.VisitTerminalSpatialParamMeas.fderiv_joint

/- Source component: VisitTerminalWindowJetMeasurable -/
namespace ColdStartV13.VisitTerminalWindowJetMeasurable
open Set Real MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitRelativeScoreSlots (left right)
open ColdStartV13.VisitPositionMixedScore (siteGradient posScore momScore)
open ColdStartV13.VisitTerminalSpatialParamMeas (fderiv_joint)
open ColdStartV13.VisitHardCorrectionWindow (jac)
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 700000
set_option maxSynthPendingDepth 40
set_option synthInstance.maxSize 4096
variable {Q I:Type*}[MeasurableSpace Q][Fintype I][DecidableEq I]
local notation "X" => V I
local notation "S" => X×X

theorem mark (f:Q→S→X)(mF:Measurable (Function.uncurry f))(hF:∀q,Differentiable ℝ (f q)):
    Measurable (fun s:Q×S=>fderiv ℝ (f s.1) s.2) ∧
    Measurable (fun s:Q×S=>jac (fun o=>f s.1 (s.2.1,o)) s.2.2):=by
  have hD := fderiv_joint f mF hF
  let R:=ContinuousLinearMap.inr ℝ X X
  have H:Measurable (fun s:Q×S=>((fderiv ℝ (f s.1) s.2).comp R)):=
    ((compL ℝ X S X).flip R).continuous.measurable.comp hD
  refine ⟨hD,?_⟩
  have E(s:Q×S):fderiv ℝ (fun o=>f s.1 (s.2.1,o)) s.2.2=(fderiv ℝ (f s.1) s.2).comp R:=by
    have hs:HasFDerivAt (fun o:X=>(s.2.1,o)) R s.2.2:=
      (hasFDerivAt_const s.2.1 s.2.2).prodMk (hasFDerivAt_id s.2.2)
    exact ((hF s.1 s.2).hasFDerivAt.comp s.2.2 hs).fderiv
  simp_rw [jac,E]
  exact Finset.measurable_sum _ (fun i _=>
    (((ContinuousLinearMap.apply ℝ X (basisDir i)).continuous.measurable.comp H).norm.pow_const 2))

/-- Joint measurability of all actual #89 score fields needed for their
precision/fibre integrals, without differentiating the clip in precision. -/
theorem actual (L:Q→S→ℝ)(mL:Measurable (Function.uncurry L))(hL:∀q,ContDiff ℝ 4 (L q)):
    Measurable (fun q:Q×S=>momScore (L q.1) q.2) ∧
    Measurable (fun q:Q×S=>fderiv ℝ (momScore (L q.1)) q.2) ∧
    Measurable (fun q:Q×S=>fderiv ℝ (fderiv ℝ (momScore (L q.1))) q.2) ∧
    Measurable (fun q:Q×S=>fderiv ℝ (fderiv ℝ (fderiv ℝ (momScore (L q.1)))) q.2) ∧
    Measurable (fun q:Q×S=>posScore (L q.1) q.2) ∧
    Measurable (fun s:Q×S=>jac (fun o=>posScore (L s.1) (s.2.1,o)) s.2.2):=by
  let W:=fun q=>momScore (L q)
  let U:=fun q=>posScore (L q)
  let w₁:=fun q=>fderiv ℝ (W q)
  let w₂:=fun q=>fderiv ℝ (w₁ q)
  have mD:=fderiv_joint L mL (fun q=>(hL q).differentiable (by norm_num))
  have mW:Measurable (Function.uncurry W):=(siteGradient (right (P:=X))).continuous.measurable.comp mD
  have mU:Measurable (Function.uncurry U):=(siteGradient (left (M:=X))).continuous.measurable.comp mD
  have cD(q:Q):ContDiff ℝ 3 (fderiv ℝ (L q)):=(hL q).fderiv_right (m:=3) (by norm_num)
  have cW(q:Q):ContDiff ℝ 3 (W q):=(siteGradient (right (P:=X))).contDiff.comp (cD q)
  have cU(q:Q):ContDiff ℝ 3 (U q):=(siteGradient (left (M:=X))).contDiff.comp (cD q)
  have c₁(q:Q):ContDiff ℝ 2 (w₁ q):=(cW q).fderiv_right (m:=2) (by norm_num)
  have c₂(q:Q):ContDiff ℝ 1 (w₂ q):=(c₁ q).fderiv_right (m:=1) (by norm_num)
  have m₁:Measurable (Function.uncurry w₁):=fderiv_joint W mW (fun q=>(cW q).differentiable (by norm_num))
  have m₂:Measurable (Function.uncurry w₂):=fderiv_joint w₁ m₁ (fun q=>(c₁ q).differentiable (by norm_num))
  have m₃:=fderiv_joint w₂ m₂ (fun q=>(c₂ q).differentiable_one)
  exact ⟨mW,m₁,m₂,m₃,mU,(mark U mU (fun q=>(cU q).differentiable (by norm_num))).2⟩
end
end ColdStartV13.VisitTerminalWindowJetMeasurable
#print axioms ColdStartV13.VisitTerminalWindowJetMeasurable.actual

/- Source component: VisitTerminalWindowGaussianTail -/
namespace ColdStartV13.VisitTerminalWindowGaussianTail
open Set Real MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualGaussianScoreEnvelope (stdDensity)
open ColdStartV13.VisitHardActualLowerLaw (refLog)
open ColdStartV13.VisitHardSignedPosition (lowerLog)
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 650000

/-- Both the retained vector and omitted fibre are charged, while using the
literal product norm. No rank factor is forced into a quantitative bound. -/
theorem marginal {Q S K:Type*}[NormedAddCommGroup S]
    [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K]
    [MeasurableSpace K][BorelSpace K]
    (qs:Set Q)(f:Q→S×K→ℝ){A b:ℝ}(hA:0≤A)(hb:0<b)
    (hf:∀q∈qs,∀s,Continuous (fun k=>f q (s,k)))
    (hpos:∀q∈qs,∀z,0≤f q z)
    (hcap:∀q∈qs,∀z,f q z≤A*exp (-b*‖z‖^2)):
    ∃B≥0,∀q∈qs,∀s,(∫k:K,f q (s,k))≤B*exp (-(b/2)*‖s‖^2):=by
  let g:=fun k:K=>exp (-(b/2)*‖k‖^2)
  have hg:Integrable g volume:=PosteriorEntropyEnvelope.gaussian_volume_integrable (by linarith)
  have hg0:0≤∫k:K,g k:=integral_nonneg (fun k=>exp_nonneg _)
  refine ⟨A*(∫k:K,g k),mul_nonneg hA hg0,?_⟩
  intro q hq s
  let a:=A*exp (-(b/2)*‖s‖^2)
  have ha:0≤a:=by dsimp [a];positivity
  have h(s₀:S)(k:K):‖s₀‖^2+‖k‖^2≤2*‖(s₀,k)‖^2:=by
    have hs:=pow_le_pow_left₀ (norm_nonneg s₀) (norm_fst_le (s₀,k)) 2
    have hk:=pow_le_pow_left₀ (norm_nonneg k) (norm_snd_le (s₀,k)) 2
    linarith
  have hle(k:K):f q (s,k)≤a*g k:=(hcap q hq _).trans (by
    dsimp only [a,g];rw [mul_assoc,←exp_add]
    apply mul_le_mul_of_nonneg_left _ hA
    exact exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left (h s k) (show 0≤b/2 by positivity)]))
  have hF:Integrable (fun k:K=>f q (s,k)) volume:=
    (hg.const_mul a).mono' (hf q hq s).aestronglyMeasurable
      (ae_of_all _ fun k=>by rw [Real.norm_of_nonneg (hpos q hq (s,k))];exact hle k)
  refine (integral_mono hF (hg.const_mul a) hle).trans_eq ?_
  rw [integral_const_mul]
  dsimp [a]
  ring

variable {I:Type*}[Fintype I]
local notation "X" => V I
local notation "S" => X×X

/-- Same Haar log mass yields both the original tail goals in #89. This
does not assume a conditional fourth bound or uniformity in the retained
side value; only the already established Gaussian marginal tail is used. -/
theorem two_refs (J:X→ℝ)(L:S→ℝ)(m:S→ℝ)(c:ℝ)
    (hp:∀z,0<m z)(he:∀z,L z=log (m z)+J z.1+‖z.2‖^2/2+c):
    let k:=((sqrt (2*Real.pi))⁻¹^Module.finrank ℝ X)*exp c
    (∀z,exp (-J z.1)*(stdDensity z.2*exp (L z))=k*m z) ∧
    (∀z,exp (lowerLog J refLog L z)=k*m z):=by
  intro k
  have H(z:S):exp (-J z.1)*(stdDensity z.2*exp (L z))=k*m z:=by
    rw [he,exp_add,exp_add,exp_add,exp_log (hp z)]
    unfold stdDensity
    dsimp only [k]
    have hJ:exp (-J z.1)*exp (J z.1)=1:=by rw [←exp_add,neg_add_cancel,exp_zero]
    have he:exp (-‖z.2‖^2/2)*exp (‖z.2‖^2/2)=1:=by
      rw [←exp_add,show -‖z.2‖^2/2+‖z.2‖^2/2=0 by ring,exp_zero]
    calc
      _ = (exp (-J z.1)*exp (J z.1))*(exp (-‖z.2‖^2/2)*exp (‖z.2‖^2/2))*
          (((sqrt (2*Real.pi))⁻¹^Module.finrank ℝ X)*exp c*m z) := by ring
      _ = _ := by rw [hJ,he,one_mul,one_mul]
  refine ⟨H,?_⟩
  intro z
  rw [lowerLog,exp_add,exp_sub,refLog,exp_log (show 0<stdDensity z.2 by unfold stdDensity;positivity)]
  calc
    _ = exp (-J z.1)*(stdDensity z.2*exp (L z)) := by rw [exp_neg,div_eq_mul_inv];ring
    _ = _ := H z
end
end ColdStartV13.VisitTerminalWindowGaussianTail
#print axioms ColdStartV13.VisitTerminalWindowGaussianTail.marginal
#print axioms ColdStartV13.VisitTerminalWindowGaussianTail.two_refs

/- Source component: VisitTerminalWindowMomentumJets -/
namespace ColdStartV13.VisitTerminalWindowMomentumJets
open Set Real MeasureTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitRelativeScoreSlots (right)
open ColdStartV13.VisitPositionMixedScore (siteGradient momScore momScore_eq_gradient)
open scoped ContDiff RealInnerProductSpace Gradient
noncomputable section
set_option maxHeartbeats 700000
variable {I:Type*}[Fintype I]
local notation "X" => V I
local notation "S" => X×X

/-- The reference location potential, and precision-only normalization,
drop out of the exact observed momentum score before differentiating. -/
theorem match_momentum (G:S→ℝ)(hG:ContDiff ℝ 1 G)(J:X→ℝ)(hJ:ContDiff ℝ 1 J)
    (c:ℝ):
    momScore (fun z=>G z+J z.1+‖z.2‖^2/2+c)=(fun z=>momScore G z+z.2):=by
  funext z
  let L:=fun z:S=>G z+J z.1+‖z.2‖^2/2+c
  have hL:ContDiff ℝ 1 L:=by
    dsimp only [L]
    exact (((hG.add (hJ.comp contDiff_fst)).add ((contDiff_snd.norm_sq ℝ).div_const _)).add contDiff_const)
  change momScore L z=_
  rw [momScore_eq_gradient L z (hL.differentiable_one z),
    momScore_eq_gradient G z (hG.differentiable_one z)]
  have e:(fun o:X=>L (z.1,o))=(fun o:X=>(G (z.1,o)+‖o‖^2/2)+(J z.1+c)):=by
    funext o
    dsimp only [L]
    ring
  rw [e]
  have hS : HasFDerivAt (fun o:X => G (z.1,o)) (fderiv ℝ (fun o:X=>G (z.1,o)) z.2) z.2:=
    ((hG.comp (contDiff_const.prodMk contDiff_id)).differentiable_one z.2).hasFDerivAt
  have hO : HasFDerivAt (fun o:X=>‖o‖^2/2) (innerSL ℝ z.2) z.2:=by
    have e:(fun o:X=>‖o‖^2/2)=(fun o=>(1/2:ℝ)*‖o‖^2):=funext (fun _=>by ring)
    rw [e]
    convert (hasStrictFDerivAt_norm_sq z.2).hasFDerivAt.const_mul (1/2:ℝ) using 1
    ext x
    simp only [smul_apply,smul_eq_mul]
    ring
  unfold gradient
  have H:fderiv ℝ (fun o:X=>G (z.1,o)+‖o‖^2/2+(J z.1+c)) z.2=
      fderiv ℝ (fun o:X=>G (z.1,o)) z.2+innerSL ℝ z.2:=((hS.add hO).add_const (J z.1+c)).fderiv
  rw [H,map_add]
  congr 1
  change (toDual ℝ X).symm ((toDual ℝ X) z.2)=z.2
  exact (toDual ℝ X).symm_apply_apply z.2

theorem site_derivative (A:X→L[ℝ]S)(G:S→ℝ)(hG:ContDiff ℝ ∞ G)(k:ℕ)(z:S):
    ‖iteratedFDeriv ℝ k (fun w=>siteGradient A (fderiv ℝ G w)) z‖≤
      ‖siteGradient A‖*‖iteratedFDeriv ℝ (k+1) G z‖:=by
  have hR:ContDiff ℝ ∞ (fderiv ℝ G):=hG.fderiv_right (m:=∞) (by simp)
  have h: ‖iteratedFDeriv ℝ k (siteGradient A ∘ fderiv ℝ G) z‖≤
      ‖siteGradient A‖*‖iteratedFDeriv ℝ k (fderiv ℝ G) z‖:=
    (siteGradient A).norm_iteratedFDeriv_comp_left hR.contDiffAt (by simp)
  rwa [norm_iteratedFDeriv_fderiv] at h

private theorem proj_derivative (k:ℕ)(z:S):
    ‖iteratedFDeriv ℝ k (Prod.snd : S→X) z‖≤1+‖z‖:=by
  let P:=ContinuousLinearMap.snd ℝ X X
  change ‖iteratedFDeriv ℝ k (P:S→X) z‖≤_
  rcases k with _|k
  · rw [norm_iteratedFDeriv_zero]
    exact (norm_snd_le z).trans (by linarith)
  · rcases k with _|k
    · rw [norm_iteratedFDeriv_one,P.fderiv]
      refine (P.opNorm_le_bound zero_le_one (fun x=>?_)).trans ?_
      · rw [one_mul]
        change ‖x.2‖≤‖x‖
        exact norm_snd_le x
      · linarith [norm_nonneg z]
    · rw [←norm_iteratedFDeriv_fderiv,show fderiv ℝ (P:S→X)=fun _=>P from funext fun _=>P.fderiv,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
      simpa only [Pi.zero_apply,norm_zero] using (show 0≤1+‖z‖ by positivity)

theorem uniform {Q:Type*}(s:Set Q)(L G:Q→S→ℝ)(J:X→ℝ)(c:Q→ℝ)
    (hJ:ContDiff ℝ 1 J)(hG:∀q∈s,ContDiff ℝ ∞ (G q))
    (he:∀q∈s,∀z,L q z=G q z+J z.1+‖z.2‖^2/2+c q)
    (hr:∀k:ℕ,∃B≥0,∃d:ℕ,∀q∈s,∀z,‖iteratedFDeriv ℝ (k+1) (G q) z‖≤B*(1+‖z‖)^d):
    (∀q∈s,ContDiff ℝ ∞ (momScore (L q))) ∧
    ∀k:ℕ,∃B≥0,∃d:ℕ,∀q∈s,∀z,‖iteratedFDeriv ℝ k (momScore (L q)) z‖≤B*(1+‖z‖)^d:=by
  let R:=(siteGradient (right (P:=X)) : (S→L[ℝ]ℝ)→L[ℝ]X)
  have Eq(q:Q)(hq:q∈s):momScore (L q)=(fun z=>R (fderiv ℝ (G q) z))+Prod.snd:=by
    rw [funext (he q hq),match_momentum (G q) ((hG q hq).of_le (by simp)) J hJ]
    rfl
  have hC (q:Q)(hq:q∈s):ContDiff ℝ ∞ (fun z=>R (fderiv ℝ (G q) z)):=
    R.contDiff.comp ((hG q hq).fderiv_right (m:=∞) (by simp))
  refine ⟨fun q hq=>by rw [Eq q hq]; exact (hC q hq).add contDiff_snd,?_⟩
  intro k
  obtain ⟨B,hB,d,hd⟩:=hr k
  refine ⟨‖R‖*B+1,by positivity,d+1,?_⟩
  intro q hq z
  rw [Eq q hq,iteratedFDeriv_add_apply ((hC q hq).of_le (by simp)).contDiffAt contDiff_snd.contDiffAt]
  have base:∀n:ℕ,n≤d+1→(1+‖z‖)^n≤(1+‖z‖)^(d+1):=fun n hn=>
    pow_le_pow_right₀ (by linarith [norm_nonneg z]) hn
  have hR:‖iteratedFDeriv ℝ k (fun w=>R (fderiv ℝ (G q) w)) z‖≤
      ‖R‖*B*(1+‖z‖)^d:=
    (site_derivative (right (P:=X)) (G q) (hG q hq) k z).trans
      ((mul_le_mul_of_nonneg_left (hd q hq z) (norm_nonneg R)).trans_eq (by ring))
  have hS:‖iteratedFDeriv ℝ k (Prod.snd:S→X) z‖≤(1+‖z‖)^(d+1):=
    (proj_derivative k z).trans (by simpa only [pow_one] using base 1 (by omega))
  rw [add_mul,one_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (hR.trans (mul_le_mul_of_nonneg_left (base d (by omega)) (mul_nonneg (norm_nonneg R) hB))) hS)
end
end ColdStartV13.VisitTerminalWindowMomentumJets
#print axioms ColdStartV13.VisitTerminalWindowMomentumJets.match_momentum
#print axioms ColdStartV13.VisitTerminalWindowMomentumJets.uniform

/- Source component: VisitTerminalWindowPositionJets -/
namespace ColdStartV13.VisitTerminalWindowPositionJets
open Set Real MeasureTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitRelativeScoreSlots (left)
open ColdStartV13.VisitPositionMixedScore (siteGradient posScore)
open ColdStartV13.VisitHardPolynomialInputs
open scoped ContDiff RealInnerProductSpace Gradient
noncomputable section
set_option maxHeartbeats 650000

private theorem clm_poly {X Y:Type*}
    [NormedAddCommGroup X][NormedSpace ℝ X][NormedAddCommGroup Y][NormedSpace ℝ Y]
    (L:X→L[ℝ]Y):C1Poly (L:X→Y):=by
  refine ⟨L.contDiff,⟨‖L‖,norm_nonneg _,1,?_⟩,⟨‖L‖,norm_nonneg _,0,?_⟩⟩
  · intro x
    rw [pow_one]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg x]) (norm_nonneg _))
  · intro x
    rw [L.fderiv,pow_zero,mul_one]

private theorem add_poly {X Y:Type*}
    [NormedAddCommGroup X][NormedSpace ℝ X][NormedAddCommGroup Y][NormedSpace ℝ Y]
    {f g:X→Y}(hf:C1Poly f)(hg:C1Poly g):C1Poly (fun z=>f z+g z):=by
  refine ⟨hf.1.add hg.1,poly_add hf.2.1 hg.2.1,?_⟩
  have e:fderiv ℝ (fun z=>f z+g z)=(fun z=> fderiv ℝ f z+fderiv ℝ g z):=
    funext fun x=>((hf.1.differentiable_one x).hasFDerivAt.add (hg.1.differentiable_one x).hasFDerivAt).fderiv
  rw [e]
  exact poly_add hf.2.2 hg.2.2

variable {I:Type*}[Fintype I]
local notation "X" => V I
local notation "S" => X×X

/-- Fixed side analytic position and full relative log fields. The only
reference prices are its original first and second spatial derivatives;
no derivatives of it in the precision variable are used. -/
theorem actual (G:S→ℝ)(J:X→ℝ)(c:ℝ)
    (hG:ContDiff ℝ 3 G)(hJ:ContDiff ℝ 3 J)
    (gP:C1Poly (fderiv ℝ G))(jP:C1Poly (fderiv ℝ J)):
    let L:=fun z:S=>G z+J z.1+‖z.2‖^2/2+c
    ContDiff ℝ 3 L ∧ C1Poly (fderiv ℝ L) ∧
    ContDiff ℝ 2 (posScore L) ∧ C1Poly (posScore L):=by
  intro L
  let F:=ContinuousLinearMap.fst ℝ X X
  let O:=ContinuousLinearMap.snd ℝ X X
  let R:=(compL ℝ S X ℝ).flip F
  let T:=((compL ℝ S X ℝ).flip O).comp ((innerSL ℝ (E:=X)).comp O)
  have hL:ContDiff ℝ 3 L:=by
    dsimp only [L]
    exact (((hG.add (hJ.comp contDiff_fst)).add ((contDiff_snd.norm_sq ℝ).div_const _)).add contDiff_const)
  have hDL:fderiv ℝ L=(fun z=>fderiv ℝ G z+R (fderiv ℝ J z.1)+T z):=by
    funext z
    have h₁:=((hJ.differentiable (by norm_num) z.1).hasFDerivAt.comp z F.hasFDerivAt)
    have h₂:HasFDerivAt (fun o:X=>‖o‖^2/2) (innerSL ℝ z.2) z.2:=by
      have e:(fun o:X=>‖o‖^2/2)=(fun o=>(1/2:ℝ)*‖o‖^2):=funext (fun _=>by ring)
      rw [e]
      convert (hasStrictFDerivAt_norm_sq z.2).hasFDerivAt.const_mul (1/2:ℝ) using 1
      ext x
      simp only [smul_apply,smul_eq_mul]
      ring
    have h:=((((hG.differentiable (by norm_num) z).hasFDerivAt.add h₁).add
      (h₂.comp z O.hasFDerivAt)).add_const c).fderiv
    exact h
  have dP:C1Poly (fderiv ℝ L):=by
    rw [hDL]
    exact add_poly (add_poly gP (c1poly_linear R (c1poly_fst jP))) (clm_poly T)
  have ht:ContDiff ℝ 2 (fderiv ℝ L):=hL.fderiv_right (m:=2) (by norm_num)
  refine ⟨hL,dP,?_,?_⟩
  · exact (siteGradient (left (M:=X))).contDiff.comp ht
  · exact c1poly_linear (siteGradient (left (M:=X))) dP
end
end ColdStartV13.VisitTerminalWindowPositionJets
#print axioms ColdStartV13.VisitTerminalWindowPositionJets.actual

/- Source component: VisitTerminalWindowQuotientPoly -/
namespace ColdStartV13.VisitTerminalWindowQuotientPoly
open Set Real
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 500000
variable {X E:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][NormedAddCommGroup E][NormedSpace ℝ E]

omit [NormedSpace ℝ X] in
private theorem enlarge (K:ℝ)(hK:0≤K)(m n:ℕ)(hm:m≤n)(x:X):
    K*(1+‖x‖)^m≤K*(1+‖x‖)^n:=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [norm_nonneg x]) hm) hK

theorem uniform {S:Type*}(s:Set S)(f:S→X→E)(m:S→X→ℝ)
    (hfm:∀q∈s,ContDiff ℝ ∞ (f q) ∧ ContDiff ℝ ∞ (m q))
    (hpos:∀q∈s,∀x,0<m q x)
    (hf:∀k:ℕ,∃B≥0,∃d:ℕ,∀q∈s,∀x,‖iteratedFDeriv ℝ k (f q) x‖≤B*(1+‖x‖)^d*m q x)
    (hm:∃B≥0,∃d:ℕ,∀q∈s,∀x,‖iteratedFDeriv ℝ 1 (m q) x‖≤B*(1+‖x‖)^d*m q x):
    let φ:=fun q x=>(m q x)⁻¹ • f q x
    (∀q∈s,ContDiff ℝ ∞ (φ q)) ∧ ∃B≥0,∃d:ℕ,∀q∈s,∀x,
      ‖φ q x‖≤B*(1+‖x‖)^d ∧ ‖fderiv ℝ (φ q) x‖≤B*(1+‖x‖)^d:=by
  intro φ
  obtain ⟨A,hA,d₀,h₀⟩:=hf 0
  obtain ⟨B,hB,d₁,h₁⟩:=hf 1
  obtain ⟨C,hC,d₂,h₂⟩:=hm
  let d:=d₀+d₁+d₂
  have d0:d₀≤d:=by dsimp [d];omega
  have d1:d₁≤d:=by dsimp [d];omega
  have d2:d₂≤d:=by dsimp [d];omega
  have E(q:S)(hq:q∈s):ContDiff ℝ ∞ (φ q) ∧ ∀x,
      ‖φ q x‖≤A*(1+‖x‖)^d ∧ ‖fderiv ℝ (φ q) x‖≤(B+C*A)*(1+‖x‖)^(2*d):=by
    have f₀(x:X):‖f q x‖≤A*(1+‖x‖)^d*m q x:=by
      have h:=h₀ q hq x
      rw [norm_iteratedFDeriv_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_right (enlarge A hA d₀ d d0 x) (hpos q hq x).le)
    have f₁(x:X):‖fderiv ℝ (f q) x‖≤B*(1+‖x‖)^d*m q x:=by
      have h:=h₁ q hq x
      rw [norm_iteratedFDeriv_one] at h
      exact h.trans (mul_le_mul_of_nonneg_right (enlarge B hB d₁ d d1 x) (hpos q hq x).le)
    have m₁(x:X):‖fderiv ℝ (m q) x‖≤C*(1+‖x‖)^d*m q x:=by
      have h:=h₂ q hq x
      rw [norm_iteratedFDeriv_one] at h
      exact h.trans (mul_le_mul_of_nonneg_right (enlarge C hC d₂ d d2 x) (hpos q hq x).le)
    exact VisitTerminalNormalizedMarkQuotient.first (f q) (m q) (hfm q hq).1
      (hfm q hq).2 (hpos q hq) hB hC d f₀ f₁ m₁
  refine ⟨fun q hq=>(E q hq).1,A+(B+C*A),by positivity,2*d,?_⟩
  intro q hq x
  have h:0≤(1+‖x‖)^(2*d):=by positivity
  obtain ⟨q₀,q₁⟩:=(E q hq).2 x
  exact ⟨q₀.trans ((enlarge A hA d (2*d) (by omega) x).trans
    (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hC hA]) h)),
    q₁.trans (mul_le_mul_of_nonneg_right (by linarith) h)⟩
end
end ColdStartV13.VisitTerminalWindowQuotientPoly
#print axioms ColdStartV13.VisitTerminalWindowQuotientPoly.uniform
