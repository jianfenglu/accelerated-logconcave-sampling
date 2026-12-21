import ColdStartV13.VisitTerminalPhysicalScalarContinuity
import ColdStartV13.VisitCanonicalObservedSideBundle
import ColdStartV13.VisitTerminalFixedImpulseMix
import ColdStartV13.VisitGaussianChartTransport
import ColdStartV13.VisitAmbientGaussianBounds
import ColdStartV13.VisitRecoordinateMarginal
import ColdStartV13.VisitTerminalActualHIntegration
import ColdStartV13.VisitGaussianProjectionRatio
import ColdStartV13.VisitFiniteGaussianProjection
import ColdStartV13.PosteriorEntropyEnvelope
namespace ColdStartV13.VisitTerminalImpulseFiber
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitTerminalPaddedFrame
open ColdStartV13.VisitTerminalNativeLikelihood ColdStartV13.VisitTerminalOriginalRead ColdStartV13.VisitTerminalFrozenSide
noncomputable section
set_option maxHeartbeats 750000
variable {S T:Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
 [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
/-- A continuously split momentum observation r.  The last coordinates are a
genuine Euclidean space, so actual original fibres are integrated in Lebesgue volume. -/
def cut (r:S→L[ℝ]T) (b:T→L[ℝ]S) (hb:∀t,r (b t)=t):S≃L[ℝ](T×LinearMap.ker r.toLinearMap) :=
  ({toFun:=fun x=>(r x,⟨x-b (r x),by change r (x-b (r x))=0;rw [map_sub,hb,sub_self]⟩)
    invFun:=fun z=>b z.1+z.2
    left_inv:=fun x=>by dsimp;abel
    right_inv:=fun z=>by
      obtain ⟨t,k⟩:=z
      have hk:r (k:S)=0:=k.2
      apply Prod.ext
      · dsimp;rw [map_add,hb,hk,add_zero]
      · apply Subtype.ext;dsimp;rw [map_add,hb,hk,add_zero];abel
    map_add':=fun x y=>by apply Prod.ext (map_add _ _ _);apply Subtype.ext;dsimp;rw [map_add,map_add];abel
    map_smul':=fun a x=>by apply Prod.ext (map_smul _ _ _);apply Subtype.ext;dsimp;rw [map_smul,map_smul,smul_sub]}:S≃ₗ[ℝ](T×LinearMap.ker r.toLinearMap)).toContinuousLinearEquiv

def kerCoord (r:S→L[ℝ]T):
    LinearMap.ker r.toLinearMap≃L[ℝ]Space (Module.finrank ℝ (LinearMap.ker r.toLinearMap)) :=
  ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm

def split (r:S→L[ℝ]T) (b:T→L[ℝ]S) (hb:∀t,r (b t)=t):
    S≃L[ℝ](T×Space (Module.finrank ℝ (LinearMap.ker r.toLinearMap))) :=
  (cut r b hb).trans ((ContinuousLinearEquiv.refl ℝ T).prodCongr (kerCoord r))
omit [FiniteDimensional ℝ T] in
theorem split_read (r:S→L[ℝ]T) (b:T→L[ℝ]S) (hb:∀t,r (b t)=t) (x:S):
    (split r b hb x).1=r x :=rfl

def row {m d:ℕ} (n:C m):(C m→L[ℝ]Space d)→L[ℝ]Space d:=ContinuousLinearMap.apply ℝ (Space d) n

def fill {m d:ℕ} (n:C m):Space d→L[ℝ](C m→L[ℝ]Space d):=ContinuousLinearMap.smulRightL ℝ (C m) (Space d) (innerSL ℝ n)
theorem right {m d:ℕ} (n:C m) (hn:inner ℝ n n=1) (t:Space d):row n (fill n t)=t :=by
  change inner ℝ n n • t=t; rw [hn,one_smul]
abbrev rank {m:ℕ} (d:ℕ) (n:C m):=Module.finrank ℝ (LinearMap.ker (row (d:=d) n).toLinearMap)
def physical {m d:ℕ} (n:C m) (hn:inner ℝ n n=1):B m d≃L[ℝ]((Space d×Space d)×Space (rank d n)) :=
  (((ContinuousLinearEquiv.refl ℝ (Space d)).prodCongr (split (row n) (fill n) (right n hn))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ (Space d) (Space d) (Space (rank d n))).symm)
theorem fixed {m d:ℕ} (n:C m) (hn:inner ℝ n n=1) (z:B m d) (q:Space d):
    (physical n hn z).1=(z.1,z.2 n) ∧ physical (d:=d) n hn (q,0)=((q,0),0) := by
  refine ⟨rfl,?_⟩
  change ((q,(split (row n) (fill n) (right n hn) 0).1),(split (row n) (fill n) (right n hn) 0).2)=_
  rw [map_zero];rfl
/-- Actual N, all original axes (incl. untouched free Gaussian), and the true old
Y-direction, jointly on a single full-rank linear conditional chart. -/
theorem original {m d:ℕ} (η:Fin m→ℝ) (i:Fin m) (hη:∑j,(η j)^2≤1/128) (x:R m d) (q:Space d):
    let n:=ncol η i
    let hn:inner ℝ n n=1:=(dirs η i hη).2.2.2.2.2.1
    let A:=(bc m d).trans (physical n hn)
    (A x).1=(x.1.1,slot n x) ∧
      (physical (d:=d) n hn).symm ((q,0),0)=(q,0) := by
  intro n hn A
  exact ⟨rfl,(physical n hn).symm_apply_eq.2 (fixed n hn (bc m d x) q).2.symm⟩
end
end ColdStartV13.VisitTerminalImpulseFiber
#print axioms ColdStartV13.VisitTerminalImpulseFiber.original

namespace ColdStartV13.VisitTerminalFiberDensity
open MeasureTheory ProbabilityTheory MeasureTheory.Measure
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitTerminalPaddedFrame
open ColdStartV13.VisitTerminalNativeLikelihood ColdStartV13.VisitTerminalOriginalRead ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalImpulseFiber ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitFiniteGaussianProjection ColdStartV13.VisitGaussianChartTransport
open ColdStartV13.Reuse.Samplinglib.RadonNikodym
open private pair_bounds from ColdStartV13.VisitAmbientGaussianBounds
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 800000
theorem normed_pair_gradient {X E:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (p : X → ℝ) (hp : Differentiable ℝ p)
    (hP : ∀ x, 0 ≤ p x) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖fderiv ℝ p x‖ ≤ C*(1+‖x‖)*p x) (z : X×E) :
    ‖fderiv ℝ (pairDensity p) z‖ ≤ (C+1)*(1+‖z‖)*pairDensity p z := by
  let L := ContinuousLinearMap.fst ℝ X E
  let R := ContinuousLinearMap.snd ℝ X E
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound (by norm_num) (fun x => by
    change ‖x.1‖ ≤ 1*‖x‖
    rw [one_mul,Prod.norm_def]
    exact le_max_left _ _)
  have hR : ‖R‖ ≤ 1 := R.opNorm_le_bound (by norm_num) (fun x => by
    change ‖x.2‖ ≤ 1*‖x‖
    rw [one_mul,Prod.norm_def]
    exact le_max_right _ _)
  have hd := (((hp z.1).hasFDerivAt.comp z L.hasFDerivAt).mul
    (((stdDensity_contDiff (E:=E)).differentiable (by norm_num) z.2).hasFDerivAt.comp z R.hasFDerivAt)).fderiv
  change fderiv ℝ (pairDensity p) z = p z.1 • ((fderiv ℝ stdDensity z.2).comp R) +
    stdDensity z.2 • ((fderiv ℝ p z.1).comp L) at hd
  have hG := (stdDensity_pos z.2).le
  have h1 : ‖(fderiv ℝ stdDensity z.2).comp R‖ ≤ ‖z.2‖*stdDensity z.2 :=
    ((fderiv ℝ stdDensity z.2).opNorm_comp_le R).trans
      ((mul_le_mul_of_nonneg_left hR (norm_nonneg _)).trans
      (by simpa using stdDensity_gradient_ratio z.2))
  have h2 : ‖(fderiv ℝ p z.1).comp L‖ ≤ C*(1+‖z.1‖)*p z.1 :=
    ((fderiv ℝ p z.1).opNorm_comp_le L).trans
      ((mul_le_mul_of_nonneg_left hL (norm_nonneg _)).trans (by simpa using h z.1))
  have smulBound (a : ℝ) (M : X×E →L[ℝ] ℝ) : ‖a • M‖ ≤ ‖a‖*‖M‖ := by
    apply (a • M).opNorm_le_bound (by positivity)
    intro x
    change ‖a • M x‖ ≤ (‖a‖*‖M‖)*‖x‖
    rw [norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (M.le_opNorm x) (norm_nonneg _)
  rw [hd]
  refine (norm_add_le (p z.1 • ((fderiv ℝ stdDensity z.2).comp R))
    (stdDensity z.2 • ((fderiv ℝ p z.1).comp L))).trans ?_
  calc
    _ ≤ p z.1 * ‖(fderiv ℝ stdDensity z.2).comp R‖ +
      stdDensity z.2 * ‖(fderiv ℝ p z.1).comp L‖ := by
      exact add_le_add
        (by simpa only [Real.norm_of_nonneg (hP z.1)] using
          smulBound (p z.1) ((fderiv ℝ stdDensity z.2).comp R))
        (by simpa only [Real.norm_of_nonneg hG] using
          smulBound (stdDensity z.2) ((fderiv ℝ p z.1).comp L))
    _ ≤ p z.1*(‖z.2‖*stdDensity z.2) + stdDensity z.2*(C*(1+‖z.1‖)*p z.1) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (hP _)) (mul_le_mul_of_nonneg_left h2 hG)
    _ = (‖z.2‖+C*(1+‖z.1‖))*pairDensity p z := by unfold pairDensity; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hP _) hG)
      have hF : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
      have hS : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
      nlinarith only [hF,hS,mul_le_mul_of_nonneg_left hF hC]

/-- The actual independent G₀ is adjoined to the native terminal chart with its true
Gaussian density, including a polynomial bound on the complete absolute score. -/
theorem source {m d:ℕ} (f:State d (m+1)→ℝ) (ht:TameRatio f 1) :
    TameRatio (pairDensity (E:=Space d) f) 1 := by
  obtain ⟨hC,C,L,c,b,D,hC₀,hL,hc,hb,hD,hup,hlo,hd⟩:=ht
  have hpos(z:State d (m+1)):0≤f z:= (by positivity:0≤L*Real.exp (-b*‖z‖^2)).trans (hlo z)
  obtain ⟨Q,a,P,v,hQ,ha,hP,hv,htop,hmin⟩:=pair_bounds (E:=Space d) hC₀ hc hL hb hup hlo
  refine ⟨(hC.comp contDiff_fst).mul ((show ContDiff ℝ 1 (stdDensity (E:=Space d)) from stdDensity_contDiff.of_le (by norm_num)).comp contDiff_snd),Q,P,a,v,D+1,hQ,hP,ha,hv,by linarith,htop,hmin,?_⟩
  intro z
  simpa only [pow_one] using normed_pair_gradient (E:=Space d) f hC.differentiable_one hpos hD (by simpa only [pow_one] using hd) z

/-- Genuine finite linear coordinate change; the Haar Jacobian factor is constant in
all coordinates and therefore in retained Y and N as well. -/
theorem linear {S T:Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [MeasurableSpace S] [BorelSpace S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [MeasurableSpace T] [BorelSpace T] [FiniteDimensional ℝ T]
    (m:Measure S) [m.IsAddHaarMeasure] (m':Measure T) [m'.IsAddHaarMeasure]
    (J:S≃L[ℝ]T) (p:S→ℝ) {k:ℕ} (hp:TameRatio p k) :
    ∃c>0, let g:=fun x:T=>p (J.symm x)*c
          (densityLaw m p).map J=densityLaw m' g ∧ TameRatio g k := by
  let q:=m.map J
  let :q.IsAddHaarMeasure:=J.isAddHaarMeasure_map m
  let c:=addHaarScalarFactor q m'
  have hc:0<(c:ℝ):=by exact_mod_cast (addHaarScalarFactor_pos_of_isAddHaarMeasure q m')
  have hq:q=(c:ℝ≥0∞) • m':=isAddLeftInvariant_eq_smul _ _
  refine ⟨(c:ℝ),hc,?_,?_⟩
  · let g:=p ∘ J.symm
    have hg:Measurable g := hp.1.continuous.measurable.comp J.symm.continuous.measurable
    unfold densityLaw
    have he:(m.withDensity (ENNReal.ofReal ∘ p)).map J=q.withDensity (ENNReal.ofReal ∘ g):=by
      ext A hA
      rw [Measure.map_apply J.continuous.measurable hA,withDensity_apply _ (J.continuous.measurable hA),withDensity_apply _ hA]
      change _=∫⁻x in A,ENNReal.ofReal (g x) ∂m.map J
      rw [setLIntegral_map hA hg.ennreal_ofReal J.continuous.measurable]
      apply setLIntegral_congr_fun (J.continuous.measurable hA)
      intro x _
      change ENNReal.ofReal (p x)=ENNReal.ofReal (p (J.symm (J x)))
      rw [J.symm_apply_apply]
    change (m.withDensity (ENNReal.ofReal ∘ p)).map J = _
    rw [he]
    rw [hq,withDensity_smul_measure]
    refine (withDensity_smul (μ:=m') (c:ℝ≥0∞) (show Measurable (ENNReal.ofReal ∘ g) from hg.ennreal_ofReal)).symm.trans ?_
    apply congrArg m'.withDensity
    funext x
    change (c:ℝ≥0∞)*ENNReal.ofReal (p (J.symm x))=ENNReal.ofReal (p (J.symm x)*(c:ℝ))
    rw [show (c:ℝ≥0∞)=ENNReal.ofReal (c:ℝ) by simp,←ENNReal.ofReal_mul hc.le,mul_comm]
  · let A:=1+‖J.toContinuousLinearMap‖
    let E:=1+‖J.symm.toContinuousLinearMap‖
    apply tame_chart_pullback hp J.symm (fun _=>(c:ℝ)) J.symm.contDiff contDiff_const
      (A:=A) (B:=0) (E:=E) (M:=‖J.symm.toContinuousLinearMap‖) (G:=0)
      (by dsimp [A];positivity) (by dsimp [E];positivity) (norm_nonneg _) hc hc le_rfl
    · intro x;rw [add_zero]
      calc
        _ = ‖J (J.symm x)‖:=by rw [J.apply_symm_apply]
        _ ≤_:= (J.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
    · intro x;apply (J.symm.toContinuousLinearMap.le_opNorm _).trans
      dsimp [E];nlinarith only [norm_nonneg x,norm_nonneg J.symm.toContinuousLinearMap]
    · intro x;change ‖fderiv ℝ (J.symm.toContinuousLinearMap : T→S) x‖≤_;rw [J.symm.toContinuousLinearMap.hasFDerivAt.fderiv]
    · exact fun _=>⟨le_rfl,le_rfl⟩
    · simp

/-- The true joint law of (Y,N) and its remaining Euclidean momenta has a tame
strictly positive density relative to the product of Lebesgue volumes, not a
formal conditional kernel at arbitrary gain/precision. -/
theorem original {m d:ℕ} (η:Fin m→ℝ) (i:Fin m) (hη:∑j,(η j)^2≤1/128)
    (μ:Measure (State d (m+1))) (p:State d (m+1)→ℝ) (hμ:μ=densityLaw (vol d (m+1)) p)
    (hC:ContDiff ℝ 2 p) (ht:TameRatio p 1):
    let n:=ncol η i
    let hn:inner ℝ n n=1:=(dirs η i hη).2.2.2.2.2.1
    let A:=(bc m d).trans (physical n hn)
    let v:Measure ((Space d×Space d)×Space (rank d n)):=((volume:Measure (Space d)).prod volume).prod volume
    ∃c>0, let g:=fun x=>pairDensity p (A.symm x)*c
          (μ.prod (stdGaussian (Space d))).map A=densityLaw v g ∧ TameRatio g 1 ∧
          ∀x,(A x).1=(x.1.1,slot n x) := by
  intro n hn A v
  let M:=(vol d (m+1)).prod (volume:Measure (Space d))
  let :(vol d (m+1)).IsAddHaarMeasure:=by unfold vol;infer_instance
  let :M.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure (vol d (m+1)) (volume:Measure (Space d))
  let :v.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure ((volume:Measure (Space d)).prod (volume:Measure (Space d))) (volume:Measure (Space (rank d n)))
  have hP(z:State d (m+1)):0<p z:=by
    obtain ⟨_,_,L,_,b,_,_,hL,_,_,_,_,hl,_⟩:=ht
    exact lt_of_lt_of_le (by positivity) (hl z)
  have hB:μ.prod (stdGaussian (Space d))=densityLaw M (pairDensity p):=by
    rw [hμ,stdGaussian_eq_densityLaw]
    unfold densityLaw
    rw [prod_withDensity hC.continuous.measurable.ennreal_ofReal stdDensity_contDiff.continuous.measurable.ennreal_ofReal]
    exact withDensity_congr_ae (ae_of_all _ (fun z=>(ENNReal.ofReal_mul (hP z.1).le).symm))
  obtain ⟨c,hc,hL,hT⟩:=linear M v A (pairDensity p) (source p ht)
  exact ⟨c,hc,hB ▸ hL,hT,fun _=>rfl⟩
end
end ColdStartV13.VisitTerminalFiberDensity
#print axioms ColdStartV13.VisitTerminalFiberDensity.original

namespace ColdStartV13.VisitTerminalPositionCovariance
open MeasureTheory ProbabilityTheory Filter Set
open ColdStartV13.VisitTerminalRowLikelihood
open scoped Topology
noncomputable section
set_option maxHeartbeats 700000
variable {Y K:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup K] [NormedSpace ℝ K]
 [MeasurableSpace K] [BorelSpace K]
def num (m:Measure K) (p:Y×K→ℝ) (y:Y) (G:K→ℝ):=∫k,p (y,k)*G k ∂m
/-- Density and its Y-derivative have a single Gaussian times polynomial envelope in the
discarded k coordinates. The mark can have arbitrary k growth absorbed in that envelope,
and need not have any Y derivative (e.g. the physical affine impulse velocity). -/
theorem deriv_num (m:Measure K) (p:Y×K→ℝ) (hp:ContDiff ℝ 1 p) (G:K→ℝ) (hG:Measurable G)
    (b:K→ℝ) (hb:Integrable b m) (hd:∀y k,max ‖p (y,k)‖ ‖fderiv ℝ p (y,k)‖*|G k|≤b k)
    (y e:Y):
    let S:=fun u:ℝ=>y+u • e
    HasDerivAt (fun t=>num m p (S t) G) (∫k,fderiv ℝ p (y,k) (e,0)*G k ∂m) 0 := by
  intro S
  let A:=fun t:ℝ=>fun k:K=>p (S t,k)*G k
  let D:=fun t:ℝ=>fun k:K=>fderiv ℝ p (S t,k) (e,0)*G k
  have mc(t:ℝ):Measurable (A t):=(hp.continuous.comp (continuous_const.prodMk continuous_id)).measurable.mul hG
  have md(t:ℝ):Measurable (D t):=(((ContinuousLinearMap.apply ℝ ℝ (e,(0:K))).continuous.comp
    ((hp.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id))).measurable).mul hG
  have B(t:ℝ)(k:K):‖A t k‖≤b k:=by
    change ‖p _*G k‖≤b k;rw [norm_mul,Real.norm_eq_abs (G k)]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)).trans (hd _ _)
  have HD(t:ℝ)(k:K):‖D t k‖≤‖(e,(0:K))‖*b k:=by
    change ‖fderiv ℝ p _ (e,0)*G k‖≤_;rw [norm_mul,Real.norm_eq_abs (G k)]
    calc
      _ ≤(‖fderiv ℝ p (S t,k)‖*‖(e,(0:K))‖)*|G k|:=mul_le_mul_of_nonneg_right ((fderiv ℝ p _).le_opNorm _) (abs_nonneg _)
      _ = ‖(e,(0:K))‖*(‖fderiv ℝ p (S t,k)‖*|G k|):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)).trans (hd _ _)) (norm_nonneg _)
  have dh(t:ℝ)(k:K):HasDerivAt (fun s=>A s k) (D t k) t:=by
    have ht:HasDerivAt S e t:=by simpa only [S,id_eq,one_smul] using (((hasDerivAt_id t).smul_const e).const_add y)
    exact (((hp.differentiable_one (S t,k)).hasFDerivAt.comp_hasDerivAt t (ht.prodMk (hasDerivAt_const t k))).mul_const (G k))
  have H:=(hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=m) (F:=A) (F':=D) (s:=univ) (x₀:=(0:ℝ)) univ_mem
    (.of_forall fun t=>(mc t).aestronglyMeasurable) (hb.mono' (mc 0).aestronglyMeasurable (ae_of_all _ (B 0)))
    (md 0).aestronglyMeasurable (ae_of_all _ (fun k t _=>HD t k)) (hb.const_mul _) (ae_of_all _ (fun k t _=>dh t k))).2
  simpa only [D,S,A,num,zero_smul,add_zero] using H
/-- For any fixed old N and output O, the true Y-gradient of E[velocity|Y,N,O]
is a covariance with the original position score, not an assumed derivative of a
version of an abstract conditional expectation. W is the actual row likelihood. -/
theorem quotient (m:Measure K) (p:Y×K→ℝ) (hp:ContDiff ℝ 1 p) (hpos:∀z,0<p z)
    (W V:K→ℝ) (mW:Measurable W) (mV:Measurable V) (b₁ b₂:K→ℝ)
    (h₁:Integrable b₁ m) (h₂:Integrable b₂ m)
    (hD₁:∀y k,max ‖p (y,k)‖ ‖fderiv ℝ p (y,k)‖*|W k|≤b₁ k)
    (hD₂:∀y k,max ‖p (y,k)‖ ‖fderiv ℝ p (y,k)‖*|W k*V k|≤b₂ k)
    (y e:Y) (hN:0<num m p y W):
    let P:=fun F:K→ℝ=>num m p y (fun k=>W k*F k)/num m p y W
    let score:=fun a:K=>fderiv ℝ (Real.log ∘ p) (y,a) (e,0)
    HasDerivAt (fun t:ℝ=>num m p (y+t • e) (fun k=>W k*V k)/num m p (y+t • e) W)
      (P (fun a=>V a*score a)-P V*P score) 0 := by
  intro P score
  have h0:=deriv_num m p hp W mW b₁ h₁ hD₁ y e
  have hv:=deriv_num m p hp (fun k=>W k*V k) (mW.mul mV) b₂ h₂ hD₂ y e
  have hs(k:K):p (y,k)*score k=fderiv ℝ p (y,k) (e,0):=by
    change p (y,k)*fderiv ℝ (fun z=>Real.log (p z)) (y,k) (e,0)=_
    rw [((hp.differentiable_one _).hasFDerivAt.log (hpos _).ne').fderiv]
    change p (y,k)*((p (y,k))⁻¹ * fderiv ℝ p (y,k) (e,0)) = _
    field_simp [(hpos _).ne']
  have hn:(fun t:ℝ=>num m p (y+t • e) W) 0≠0:=by simpa using hN.ne'
  apply (hv.div h0 hn).congr_deriv
  have a:(∫k,fderiv ℝ p (y,k) (e,0)*W k ∂m)=num m p y (fun k=>W k*score k):=
    integral_congr_ae (ae_of_all _ (fun k=>by dsimp only;rw [←hs k];ring))
  have c:(∫k,fderiv ℝ p (y,k) (e,0)*(W k*V k) ∂m)=num m p y (fun k=>W k*(V k*score k)):=
    integral_congr_ae (ae_of_all _ (fun k=>by dsimp only;rw [←hs k];ring))
  dsimp only [P]
  simp only [zero_smul,add_zero]
  rw [a,c];field_simp [hN.ne']
end
end ColdStartV13.VisitTerminalPositionCovariance
#print axioms ColdStartV13.VisitTerminalPositionCovariance.quotient

namespace ColdStartV13.VisitTerminalPositionTame
open MeasureTheory Set
open ColdStartV13.VisitFiniteGaussianProjection ColdStartV13.VisitTerminalPositionCovariance
noncomputable section
set_option maxHeartbeats 750000
variable {Y K:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
 [MeasurableSpace K] [BorelSpace K] [FiniteDimensional ℝ K]
/-- Any polynomial mark of the discarded k coordinates, including Gaussian row
likelihood times the affine physical velocity, admits a derivative dominator from the
actual upper Gaussian envelope and the raw derivative-ratio bound alone. -/
theorem envelope (p:Y×K→ℝ) {j:ℕ} (ht:TameRatio p j) (G:K→ℝ) {D:ℝ} (hD:0≤D) (l:ℕ)
    (hg:∀k,|G k|≤D*(1+‖k‖)^l):
    ∃b:K→ℝ,Integrable b volume ∧ ∀y k,max ‖p (y,k)‖ ‖fderiv ℝ p (y,k)‖*|G k|≤b k := by
  obtain ⟨_,C,L,c,B,H,hC,hL,hc,_hB,hH,hu,hl,hd⟩:=ht
  have hp(z:Y×K):0<p z:=lt_of_lt_of_le (by positivity) (hl z)
  let M:=(1+H)*C*D
  have hM:0≤M:=by dsimp [M];positivity
  obtain ⟨A,hA,hAbs⟩:=SourceGaussianTails.polynomial_absorbed_in_gaussian hc (j+l)
  let bound:=fun k:K=>(M*A)*Real.exp (-(c/2)*‖k‖^2)
  refine ⟨bound,(PosteriorEntropyEnvelope.gaussian_volume_integrable (show 0<c/2 by positivity)).const_mul _,?_⟩
  intro y k
  let z:Y×K:=(y,k)
  let r:=1+‖z‖
  have hr:1≤r:=by dsimp [r];linarith [norm_nonneg z]
  have hkr:1+‖k‖≤r:=add_le_add_right (norm_snd_le z) _
  have hp':p z≤C*Real.exp (-c*‖z‖^2):=hu z
  have hi:max ‖p z‖ ‖fderiv ℝ p z‖≤(1+H)*r^j*p z:=by
    apply max_le
    · rw [Real.norm_of_nonneg (hp z).le]
      exact le_mul_of_one_le_left (hp z).le (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hr))
    · exact (hd z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith: H≤1+H) (by positivity)) (hp z).le)
  have hG:|G k|≤D*r^l:=(hg k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkr _) hD)
  have hn:Real.exp (-(c/2)*‖z‖^2)≤Real.exp (-(c/2)*‖k‖^2):=by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le z) _) (by linarith)
  calc
    _ ≤((1+H)*r^j*(C*Real.exp (-c*‖z‖^2)))*(D*r^l):=
      mul_le_mul (hi.trans (mul_le_mul_of_nonneg_left hp' (by positivity))) hG (abs_nonneg _) (by positivity)
    _ = M*(r^(j+l)*Real.exp (-c*‖z‖^2)):=by dsimp [M];rw [pow_add];ring
    _ ≤ M*(A*Real.exp (-(c/2)*‖z‖^2)):=mul_le_mul_of_nonneg_left (hAbs _ (norm_nonneg _)) hM
    _ ≤ _:=by
      change M*(A*Real.exp (-(c/2)*‖z‖^2)) ≤ (M*A)*Real.exp (-(c/2)*‖k‖^2)
      rw [←mul_assoc];exact mul_le_mul_of_nonneg_left hn (mul_nonneg hM hA.le)
/-- Native covariance formula at every retained position for polynomial row velocity,
with zero extra integrability assumptions or uniform-in-Y conditional-tail premise. -/
theorem physical (p:Y×K→ℝ) {j:ℕ} (ht:TameRatio p j) (W V:K→ℝ) (mW:Measurable W) (mV:Measurable V)
    (hw:∀k,|W k|≤1) {D:ℝ} (hD:0≤D) (l:ℕ) (hg:∀k,|V k|≤D*(1+‖k‖)^l)
    (y e:Y) (hN:0<num volume p y W):
    let P:=fun F:K→ℝ=>num volume p y (fun k=>W k*F k)/num volume p y W
    let S:=fun a:K=>fderiv ℝ (Real.log ∘ p) (y,a) (e,0)
    HasDerivAt (fun t:ℝ=>num volume p (y+t • e) (fun k=>W k*V k)/num volume p (y+t • e) W)
      (P (fun a=>V a*S a)-P V*P S) 0 := by
  obtain ⟨b₁,h₁,hd₁⟩:=envelope p ht W (D:=1) (by norm_num) 0 (fun k=>by simpa using hw k)
  obtain ⟨b₂,h₂,hd₂⟩:=envelope p ht (fun k=>W k*V k) hD l (fun k=>by
     rw [abs_mul];exact ((mul_le_mul_of_nonneg_right (hw k) (abs_nonneg _)).trans_eq (one_mul _)).trans (hg k))
  have hpos(z:Y×K):0<p z:=by
    obtain ⟨_,_,L,_,B,_,_,hL,_,_,_,_,hl,_⟩:=ht
    exact lt_of_lt_of_le (by positivity) (hl z)
  exact quotient volume p ht.1 hpos W V mW mV b₁ b₂ h₁ h₂ hd₁ hd₂ y e hN
end
end ColdStartV13.VisitTerminalPositionTame
#print axioms ColdStartV13.VisitTerminalPositionTame.physical

namespace ColdStartV13.VisitTerminalFixedSideKernel
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.VisitFiniteGaussianProjection ColdStartV13.VisitPositiveNormalizedFibre
open ColdStartV13.RelativeDeBruijn
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 850000
variable {Y K:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K] [MeasurableSpace K] [BorelSpace K]
omit [MeasurableSpace Y] [BorelSpace Y] in
theorem slice (p:Y×K→ℝ) {j:ℕ} (ht:TameRatio p j) (y:Y) :
    Integrable (fun k:K=>p (y,k)) volume ∧ 0<(∫k:K,p (y,k)) := by
  have hP(z:Y×K):0<p z:=by
    obtain ⟨_,_,L,_,B,_,_,hL,_,_,_,_,hl,_⟩:=ht
    exact lt_of_lt_of_le (by positivity) (hl z)
  have co:Continuous (fun k:K=>p (y,k)):=ht.1.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨B,hB,hB'⟩:=VisitTerminalPositionTame.envelope p ht (fun _=>1) (D:=1) (by norm_num) 0 (by simp)
  have hi:Integrable (fun k:K=>p (y,k)) volume:=hB.mono' co.aestronglyMeasurable (ae_of_all _ (fun k=>by
    have h:=hB' y k
    simp only [abs_one,mul_one] at h
    exact (le_max_left _ _).trans h))
  exact ⟨hi,integral_pos_of_integrable_nonneg_nonzero (x:=(0:K)) co hi (fun k=>(hP _).le) (hP _).ne'⟩
/-- Omitted raw momentum k at fixed (Y,N) really has the positive joint density
divided only by its local mass. This is the actual condKernel, not an independent
synthetic prior. Applies as well to the true linear physical impulse fibre chart. -/
theorem actual (m:Measure Y) [SFinite m] (p:Y×K→ℝ) {j:ℕ} (ht:TameRatio p j)
    (ν:Measure (Y×K)) [IsProbabilityMeasure ν] (hn:ν=densityLaw (m.prod volume) p):
    ∀ᵐy∂ν.fst,ν.condKernel y=densityLaw volume (fun k=>p (y,k)/(∫u:K,p (y,u))) := by
  let q:=ENNReal.ofReal ∘ p
  have hq:Measurable q:=ht.1.continuous.measurable.ennreal_ofReal
  have hP(z:Y×K):0<p z:=by
    obtain ⟨_,_,L,_,B,_,_,hL,_,_,_,_,hl,_⟩:=ht
    exact lt_of_lt_of_le (by positivity) (hl z)
  have hm(y:Y):mass volume q y=ENNReal.ofReal (∫k:K,p (y,k)) :=
    (ofReal_integral_eq_lintegral_ofReal (slice p ht y).1 (ae_of_all _ (fun k=>(hP _).le))).symm
  have h₀(y:Y):mass volume q y≠0:=by rw [hm];exact (ENNReal.ofReal_pos.mpr (slice p ht y).2).ne'
  have hfin(y:Y):mass volume q y≠∞:=by rw [hm];exact ENNReal.ofReal_ne_top
  have h:=actual_kernel m volume q hq h₀ hfin ν.fst ν.condKernel ((ν.disintegrate _).trans hn)
  filter_upwards [h.2] with y hy
  rw [hy,hm]
  unfold densityLaw
  congr 1
  funext k
  change (ENNReal.ofReal (∫u:K,p (y,u)))⁻¹*ENNReal.ofReal (p (y,k))=ENNReal.ofReal (p (y,k)/(∫u:K,p (y,u)))
  rw [←ENNReal.ofReal_inv_of_pos (slice p ht y).2,←ENNReal.ofReal_mul (inv_nonneg.mpr (slice p ht y).2.le),div_eq_mul_inv,mul_comm]
end
end ColdStartV13.VisitTerminalFixedSideKernel
#print axioms ColdStartV13.VisitTerminalFixedSideKernel.actual

namespace ColdStartV13.VisitTerminalMixedPhysicalFibre
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalPositionCovariance ColdStartV13.VisitTerminalPositionTame
open ColdStartV13.VisitTerminalFixedSideKernel ColdStartV13.VisitFiniteGaussianProjection
open ColdStartV13.VisitTerminalKernelContinuity ColdStartV13.VisitTerminalMarkedBayes
open ColdStartV13.VisitTerminalRowLikelihood (w var dvar)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitTerminalPaddedFrame
open ColdStartV13.VisitTerminalNativeLikelihood ColdStartV13.VisitTerminalImpulseFiber
noncomputable section
set_option maxHeartbeats 800000
variable {E K:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup K] [InnerProductSpace ℝ K] [MeasurableSpace K] [BorelSpace K] [FiniteDimensional ℝ K]
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace K] [BorelSpace K] [FiniteDimensional ℝ K] in
theorem affine_bound (R:(E×K)→L[ℝ]E) (N j:E) (c:ℝ):
    ∃D≥0,∀k:K,|inner ℝ j (R (N,k))+c|≤D*(1+‖k‖)^1:=by
  refine ⟨‖j‖*‖R‖*(1+‖N‖)+|c|,by positivity,fun k=>?_⟩
  have h₁:‖(N,k)‖≤(1+‖N‖)*(1+‖k‖):=by rw [Prod.norm_def];apply max_le <;> nlinarith only [norm_nonneg k,norm_nonneg N,mul_nonneg (norm_nonneg N) (norm_nonneg k)]
  have hN:‖R (N,k)‖≤‖R‖*((1+‖N‖)*(1+‖k‖)):=(R.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
  refine (abs_add_le _ _).trans ((add_le_add ((abs_real_inner_le_norm j _).trans (mul_le_mul_of_nonneg_left hN (norm_nonneg _))) le_rfl).trans ?_)
  rw [pow_one];nlinarith only [mul_nonneg (abs_nonneg c) (norm_nonneg k)]

/-- True retained-Y derivatives of the native affine physical velocity and Gaussian normal
score. This is the missing covariance-to-mixed-Jacobian equality at a fixed N. -/
theorem actual (g:(E×E)×K→ℝ){q:ℕ}(ht:TameRatio g q)
    (RW RD:(E×K)→L[ℝ] E)(Y N o i j:E){b χ p h:ℝ}(hv:0<var b χ p h):
    let R:=fun k:K=>(RW (N,k),RD (N,k))
    let W:=fun k=>w b χ p h (R k) o
    let U:=fun k:K=>fderiv ℝ (Real.log ∘ g) ((Y,N),k) ((i,0),0)
    let V:=fun k=>inner ℝ j (vel b χ p h (R k) o)
    let S:=fun k=>inner ℝ j (sp b χ p h (R k) o)
    let P:=fun y:E=>fun F:K→ℝ=>num volume g (y,N) (fun k=>W k*F k)/num volume g (y,N) W
    HasDerivAt (fun t:ℝ=>P (Y+t • i) V) (P Y (fun k=>V k*U k)-P Y V*P Y U) 0 ∧
    HasDerivAt (fun t:ℝ=>P (Y+t • i) S) (P Y (fun k=>S k*U k)-P Y S*P Y U) 0:=by
  intro R W U V S P
  let X:=b • (RW+h • RD)
  let c:=dvar b χ h/(2*var b χ p h)
  let v:=var b χ p h
  have mW:Measurable W:=by dsimp [W,w,R,VisitTerminalRowLikelihood.residual];fun_prop
  have hw:∀k,|W k|≤1:=fun k=>by rw [abs_of_pos (VisitTerminalRowLikelihood.pos _ _ _ _ _ _)];exact VisitTerminalRowLikelihood.le_one hv _ _
  have hpositive:∀z,0<g z:=by
    obtain ⟨_,_,L,_,B,_,_,hL,_,_,_,_,hl,_⟩:=ht
    exact fun z=>lt_of_lt_of_le (by positivity) (hl z)
  have co:Continuous (fun k=>g ((Y,N),k)*W k):=by
    have hg:Continuous (fun k:K=>g ((Y,N),k)):=ht.1.continuous.comp (continuous_const.prodMk continuous_id)
    apply hg.mul
    dsimp [W,w,R,VisitTerminalRowLikelihood.residual];fun_prop
  obtain ⟨B,hB,hB'⟩:=envelope g ht W (D:=1) (by norm_num) 0 (by simpa using hw)
  have hI:Integrable (fun k=>g ((Y,N),k)*W k) volume:=hB.mono' co.aestronglyMeasurable (ae_of_all _ (fun k=>by
    rw [norm_mul,Real.norm_eq_abs (W k)]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)).trans (hB' _ k)))
  have pos(k:K):0<g ((Y,N),k)*W k:=mul_pos (hpositive _) (VisitTerminalRowLikelihood.pos _ _ _ _ _ _)
  have hN:0<num volume g (Y,N) W:=integral_pos_of_integrable_nonneg_nonzero (x:=(0:K)) co hI (fun k=>(pos k).le) (pos _).ne'
  have base (V:K→ℝ)(mV:Measurable V)(hV:∃D≥0,∀k,|V k|≤D*(1+‖k‖)^1):
      HasDerivAt (fun t:ℝ=>P (Y+t • i) V) (P Y (fun k=>V k*U k)-P Y V*P Y U) 0:=by
    obtain ⟨D,hD,hG⟩:=hV
    have H:=VisitTerminalPositionTame.physical g ht W V mW mV hw hD 1 hG (Y,N) (i,0) hN
    simpa only [P,U,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero] using H
  constructor
  · apply base V (by dsimp [V,vel,R,center];fun_prop)
    have e(k:K):V k=inner ℝ j (((b • RD)-c • X) (N,k))+c*inner ℝ j o:=by
      change inner ℝ j (b • RD (N,k)+c • (o-X (N,k)))=
        inner ℝ j (b • RD (N,k)-c • X (N,k))+c*inner ℝ j o
      simp only [inner_add_right,inner_sub_right,real_inner_smul_right];ring
    simpa only [e] using affine_bound ((b • RD)-c • X) N j (c*inner ℝ j o)
  · apply base S (by dsimp [S,VisitTerminalKernelContinuity.sp,R,VisitTerminalRowLikelihood.residual];fun_prop)
    have e(k:K):S k=inner ℝ j ((v⁻¹ • X) (N,k))+(-v⁻¹*inner ℝ j o):=by
      change inner ℝ j (v⁻¹ • (X (N,k)-o))=inner ℝ j (v⁻¹ • X (N,k))+(-v⁻¹*inner ℝ j o)
      simp only [inner_sub_right,real_inner_smul_right];ring
    simpa only [e] using affine_bound (v⁻¹ • X) N j (-v⁻¹*inner ℝ j o)
end
end ColdStartV13.VisitTerminalMixedPhysicalFibre
#print axioms ColdStartV13.VisitTerminalMixedPhysicalFibre.actual
