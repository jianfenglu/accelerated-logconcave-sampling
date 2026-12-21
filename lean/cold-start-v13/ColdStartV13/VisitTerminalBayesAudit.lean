import ColdStartV13.VisitTerminalNoisyAudit
import Mathlib.Analysis.Calculus.ParametricIntegral
import ColdStartV13.HeatMarkCoupling
import ColdStartV13.OUJointMark
namespace ColdStartV13.VisitTerminalTrueContinuity
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open ColdStartV13.VisitTerminalReadGeometry ColdStartV13.VisitTerminalSpatialMotion ColdStartV13.VisitTerminalRankLift
open ColdStartV13.VisitTerminalNativeMarks ColdStartV13.ExponentialSquareMoment
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
noncomputable section
set_option maxHeartbeats 700000
variable {S C E:Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
 [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] [FiniteDimensional ℝ C] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cost (k:C×ℝ) (x:Tape S C E) : ‖line k x‖≤(‖k.1‖+|k.2|)*‖x‖ := by
  change ‖x.2.1 k.1+k.2 • x.2.2‖≤_
  have h1:=norm_snd_le x
  have hb:= (norm_fst_le x.2).trans h1
  have hg:= (norm_snd_le x.2).trans h1
  have ha: ‖x.2.1 k.1‖≤‖x‖*‖k.1‖ := (x.2.1.le_opNorm k.1).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hs: ‖k.2 • x.2.2‖≤|k.2| * ‖x‖ := by rw [norm_smul,Real.norm_eq_abs];exact mul_le_mul_of_nonneg_left hg (abs_nonneg _)
  exact ((norm_add_le _ _).trans (add_le_add ha hs)).trans_eq (by ring)
theorem weak (μ:Measure (Tape S C E)) [IsProbabilityMeasure μ] (hM:HasMoment μ)
    (l e n:C) {χ p h:ℝ} (hN:0<1/p-χ*h^2)
    (φ:S×(E×E)→ℝ) (hφ:ContDiff ℝ 1 φ) (K:ℝ) (hK:∀x,‖φ x‖≤K ∧ ‖fderiv ℝ φ x‖≤K) :
    let T:=fun t:ℝ=>read (S:=S) (E:=E) n (path l e χ p t)
    let V:=fun t:ℝ=>line (S:=S) (E:=E) (speed l e χ p t)
    HasDerivAt (fun t=>∫x,φ (T t x) ∂μ) (∫x,fderiv ℝ φ (T h x) (0,(0,V h x)) ∂μ) h := by
  intro T V
  let k:=fun t:ℝ=>speed l e χ p t
  let B:=fun t:ℝ=>‖(k t).1‖+|(k t).2|
  have hKn:0≤K := (norm_nonneg (φ 0)).trans (hK 0).1
  have hk:ContinuousAt B h := by
    dsimp [B,k,speed]
    have ha:Real.sqrt (1/p-χ*h^2)≠0 := (Real.sqrt_pos.2 hN).ne'
    fun_prop (disch := assumption)
  let D:={t:ℝ|0<1/p-χ*t^2 ∧ B t<B h+1}
  have hD:D∈𝓝 h :=
    ((show Continuous (fun t:ℝ=>1/p-χ*t^2) from by fun_prop).continuousAt.tendsto.eventually_const_lt hN).and
    (hk.tendsto.eventually_lt_const (by linarith))
  let F:=fun t:ℝ=>fun x:Tape S C E=>φ (T t x)
  let R:=fun t:ℝ=>fun x:Tape S C E=>fderiv ℝ φ (T t x) (0,(0,V t x))
  have hf (t:ℝ):Continuous (F t):=hφ.continuous.comp (T t).continuous
  have hR (t:ℝ):Continuous (R t) := by
    apply ((hφ.continuous_fderiv (by norm_num)).comp (T t).continuous).clm_apply
    exact continuous_const.prodMk (continuous_const.prodMk (V t).continuous)
  have hfi:Integrable (F h) μ := memLp_one_iff_integrable.mp (MemLp.of_bound (hf h).aestronglyMeasurable K (ae_of_all _ (fun x=>(hK _).1)))
  have hW : Integrable (fun x:Tape S C E=>K*(B h+1)*‖x‖) μ := (first hM).norm.const_mul _
  have bound (x:Tape S C E) (t:ℝ) (ht:t∈D) : ‖R t x‖≤K*(B h+1)*‖x‖ := by
    have hZ:‖((0,(0,V t x)):S×(E×E))‖=‖V t x‖ := by simp [Prod.norm_def]
    have hd:= (fderiv ℝ φ (T t x)).le_opNorm (0,(0,V t x))
    rw [hZ] at hd
    have hv: ‖V t x‖≤(B h+1)*‖x‖ := (cost (k t) x).trans (mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg x))
    exact (hd.trans (mul_le_mul (hK _).2 hv (norm_nonneg _) hKn)).trans_eq (mul_assoc _ _ _).symm
  have hder (t:ℝ) (ht:t∈D) (x:Tape S C E):HasDerivAt (fun t=>F t x) (R t x) t := by
    have hv:=dot l e ht.1 x
    have H:= (hasDerivAt_const t x.1).prodMk ((hasDerivAt_const t (line (n,0) x)).prodMk hv)
    exact ((hφ.differentiable (by norm_num) (T t x)).hasFDerivAt.comp_hasDerivAt t H)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=F) (F':=R) hD
    (Filter.Eventually.of_forall fun t=>(hf t).aestronglyMeasurable) hfi (hR h).aestronglyMeasurable
    (ae_of_all _ bound) hW (ae_of_all _ fun x t ht=>hder t ht x)).2
end
end ColdStartV13.VisitTerminalTrueContinuity
#print axioms ColdStartV13.VisitTerminalTrueContinuity.weak

namespace ColdStartV13.VisitTerminalRowLikelihood
open Set Filter MeasureTheory Real
open scoped Topology
open ColdStartV13.VisitTerminalRankLift
noncomputable section
set_option maxHeartbeats 720000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def var (b χ p t:ℝ):=b^2*(1/p-χ*t^2)
def dvar (b χ t:ℝ):=b^2*(-2*χ*t)
def residual (b t:ℝ) (z:E×E) (o:E):=b • (z.1+t • z.2)-o
def w (b χ p t:ℝ) (z:E×E) (o:E):=exp (-‖residual b t z o‖^2/(2*var b χ p t))
def score (b χ p t:ℝ) (z:E×E) (o:E):=
  -inner ℝ (residual b t z o) (b • z.2)/(var b χ p t)+‖residual b t z o‖^2*dvar b χ t/(2*(var b χ p t)^2)
theorem dot {b χ p t:ℝ} (hv:var b χ p t≠0) (z:E×E) (o:E) :
  HasDerivAt (fun h=>w b χ p h z o) (w b χ p t z o*score b χ p t z o) t := by
  have hR:HasDerivAt (fun h=>residual b h z o) (b • z.2) t := by
    simpa only [residual,one_smul,Pi.smul_apply,id_eq] using (((((hasDerivAt_id t).smul_const z.2).const_add z.1).const_smul b).sub_const o)
  have hQ:=hR.norm_sq
  have hV:HasDerivAt (var b χ p) (dvar b χ t) t := by
    apply (((((hasDerivAt_id t).pow 2).const_mul χ).const_sub (1/p)).const_mul (b^2)).congr_deriv
    dsimp [dvar];ring
  have h:= (hQ.neg.div (hV.const_mul 2) (mul_ne_zero (by norm_num) hv)).exp
  convert h using 1
  · funext s; rfl
  · unfold w score
    dsimp only [Pi.div_apply,Pi.neg_apply,Function.comp_apply]
    field_simp [hv];ring
theorem pos (b χ p t:ℝ) (z:E×E) (o:E):0<w b χ p t z o:=exp_pos _
theorem le_one {b χ p t:ℝ} (hv:0<var b χ p t) (z:E×E) (o:E):w b χ p t z o≤1 := by
  apply exp_le_one_iff.2
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
variable {A:Type*} [MeasurableSpace A]
def num (μ:Measure A) (R:A→E×E) (b χ p t:ℝ) (o:E) (Z:A→ℝ):=∫ z,w b χ p t (R z) o*Z z ∂μ
def post (μ:Measure A) (R:A→E×E) (b χ p t:ℝ) (o:E) (Z:A→ℝ):=
  num μ R b χ p t o Z/num μ R b χ p t o (fun _=>1)
theorem bound {b χ p t:ℝ} (hv:0<var b χ p t) (z:E×E) (o:E) :
    |score b χ p t z o|≤
      |b| * (2+|t|)^2*(1+‖o‖+|b|)^2*(1+‖z‖)^2 / var b χ p t +
      (2+|t|)^2*(1+‖o‖+|b|)^2*(1+‖z‖)^2*|dvar b χ t| /(2*(var b χ p t)^2) := by
  let M:=(2+|t|)*(1+‖o‖+|b|)*(1+‖z‖)
  have hM:0≤M:=by dsimp [M];positivity
  have hM' : ‖z.2‖≤M := by
    have h1:1≤(2+|t|)*(1+‖o‖+|b|):=one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg t]) (by linarith [norm_nonneg o,abs_nonneg b])
    exact (norm_snd_le z).trans ((by linarith:‖z‖≤1+‖z‖).trans (le_mul_of_one_le_left (by positivity) h1))
  have hR : ‖residual b t z o‖≤M := by
    have hh:=norm_sub_le (b • (z.1+t • z.2)) o
    rw [norm_smul,Real.norm_eq_abs] at hh
    have h1:=norm_add_le z.1 (t • z.2)
    rw [norm_smul,Real.norm_eq_abs] at h1
    have h2:=h1.trans (add_le_add (norm_fst_le z) (mul_le_mul_of_nonneg_left (norm_snd_le z) (abs_nonneg t)))
    refine hh.trans ((add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg b)) le_rfl).trans ?_)
    dsimp [M]; apply sub_nonneg.mp; ring_nf; positivity
  have hA:|inner ℝ (residual b t z o) (b • z.2)|≤|b| * M^2 := by
    have h:=abs_real_inner_le_norm (residual b t z o) (b • z.2)
    rw [norm_smul,Real.norm_eq_abs] at h
    exact h.trans ((mul_le_mul hR (mul_le_mul_of_nonneg_left hM' (abs_nonneg b)) (by positivity) hM).trans_eq (by ring))
  have hm2:M^2=(2+|t|)^2*(1+‖o‖+|b|)^2*(1+‖z‖)^2:=by dsimp [M];ring
  unfold score
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_neg,abs_of_pos hv]
    apply div_le_div_of_nonneg_right _ hv.le
    exact hA.trans_eq (by rw [hm2];ring)
  · rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos (by positivity:0<2*(var b χ p t)^2),←hm2]
    gcongr
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
theorem denom {μ:Measure A} [IsProbabilityMeasure μ] (R:A→E×E) (hR:Measurable R) {b χ p t:ℝ} (hv:0<var b χ p t) (o:E) :
    0<num μ R b χ p t o (fun _=>1) := by
  have hm:Measurable (fun z=>w b χ p t (R z) o) := by unfold w residual;fun_prop
  have hi:Integrable (fun z=>w b χ p t (R z) o) μ:=
    memLp_one_iff_integrable.mp (MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ (fun z=>by rw [Real.norm_of_nonneg (pos _ _ _ _ _ _).le];exact le_one hv _ _)))
  simpa only [num,mul_one,w] using (integral_exp_pos (μ:=μ) (f:=fun z=> -‖residual b t (R z) o‖^2/(2*var b χ p t)) hi)
def coeff (b χ p t:ℝ) (o:E) :=
    |b| * (2+|t|)^2*(1+‖o‖+|b|)^2/var b χ p t+
    (2+|t|)^2*(1+‖o‖+|b|)^2*|dvar b χ t|/(2*(var b χ p t)^2)
def point (R:A→E×E) (b χ p t:ℝ) (o:E) (Z:A→ℝ) (z:A):=(w b χ p t (R z) o*score b χ p t (R z) o)*Z z
theorem num_deriv {μ:Measure A} (R:A→E×E) (hRmeas:Measurable R) {b χ p t:ℝ} (hv:0<var b χ p t) (o:E)
    (Z:A→ℝ) (hm:Measurable Z)
    (hi:Integrable (fun z=>(1+‖R z‖)^2*|Z z|) μ) :
    HasDerivAt (fun h=>num μ R b χ p h o Z) (∫z,point R b χ p t o Z z ∂μ) t := by
  let C:=fun s=>coeff b χ p s o
  let D:={s:ℝ | 0<var b χ p s ∧ C s<C t+1}
  have hcv:ContinuousAt (var b χ p) t := by unfold var;fun_prop
  have hC:ContinuousAt C t := by unfold C coeff dvar;fun_prop (disch := positivity)
  have hD:D∈𝓝 t :=
    ((show Continuous (var b χ p) from by unfold var;fun_prop).continuousAt.tendsto.eventually_const_lt hv).and
      (hC.tendsto.eventually_lt_const (by linarith))
  have hW (s:ℝ):Measurable (fun z:A=>w b χ p s (R z) o) := by unfold w residual;fun_prop
  have hR (s:ℝ):Measurable (fun z:A=>score b χ p s (R z) o) := by unfold score residual;fun_prop
  have hF (s:ℝ):Measurable (fun z=>w b χ p s (R z) o*Z z) := (hW s).mul hm
  have hI:Integrable (fun z=>w b χ p t (R z) o*Z z) μ := by
    apply hi.mono' (hF t).aestronglyMeasurable (ae_of_all _ (fun z=>?_))
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pos b χ p t (R z) o)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (le_one hv (R z) o).trans (one_le_pow₀ (by linarith [norm_nonneg (R z)]))
  have hder(s:ℝ)(hs:s∈D)(z:A):HasDerivAt (fun u=>w b χ p u (R z) o*Z z) (point R b χ p s o Z z) s :=
    (dot hs.1.ne' (R z) o).mul_const (Z z)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=fun s z=>w b χ p s (R z) o*Z z)
    (F':=fun s=>point R b χ p s o Z) hD
    (.of_forall fun s=>(hF s).aestronglyMeasurable) hI (((hW t).mul (hR t)).mul hm).aestronglyMeasurable
    _ (hi.const_mul (C t+1)) (ae_of_all _ (fun z s hs=>hder s hs z))).2
  exact ae_of_all _ (fun z s hs=>by
    have hc: |score b χ p s (R z) o|≤C s*(1+‖R z‖)^2:=(bound hs.1 (R z) o).trans_eq (by unfold C coeff;ring)
    have hw: |w b χ p s (R z) o|≤1 := by rw [abs_of_pos (pos _ _ _ _ _ _)];exact le_one hs.1 (R z) o
    unfold point
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    calc _ ≤ |score b χ p s (R z) o| * |Z z| := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hw) (abs_nonneg _)
         _ ≤ (C t+1)*(1+‖R z‖)^2*|Z z| := by gcongr; exact hc.trans (mul_le_mul_of_nonneg_right hs.2.le (sq_nonneg _))
         _ = _ := by ring)
theorem post_deriv {μ:Measure A} [IsProbabilityMeasure μ] (R:A→E×E) (hRmeas:Measurable R) {b χ p t:ℝ} (hv:0<var b χ p t) (o:E)
    (Z:A→ℝ) (hm:Measurable Z) (hi:Integrable (fun z=>(1+‖R z‖)^2*|Z z|) μ)
    (h0:Integrable (fun z:A=>(1+‖R z‖)^2) μ) :
    let D:=num μ R b χ p t o (fun _=>1)
    let Z₀:=post μ R b χ p t o Z
    let dZ:=∫z,point R b χ p t o Z z ∂μ
    let d₁:=∫z,point R b χ p t o (fun _=>1) z ∂μ
    HasDerivAt (fun h=>post μ R b χ p h o Z) (dZ/D-Z₀*(d₁/D)) t := by
  intro D Z₀ dZ d₁
  have hD:D≠0 := (denom R hRmeas hv o).ne'
  have H:= (num_deriv R hRmeas hv o Z hm hi).div (num_deriv R hRmeas hv o (fun _=>1) measurable_const (by simpa using h0)) hD
  apply H.congr_deriv
  dsimp [D,Z₀,dZ,d₁,post]; field_simp [show num μ R b χ p t o (fun _=>1)≠0 from hD]

end
end ColdStartV13.VisitTerminalRowLikelihood
#print axioms ColdStartV13.VisitTerminalRowLikelihood.dot

#print axioms ColdStartV13.VisitTerminalRowLikelihood.post_deriv
namespace ColdStartV13.VisitTerminalMarkedBayes
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.GaussianPosterior
open ColdStartV13.GaussianConvolution (posterior)
open ColdStartV13.VisitTerminalConditionalRMS
open scoped ProbabilityTheory MeasureTheory
noncomputable section
set_option maxHeartbeats 880000
variable {E A:Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
def center (b h:ℝ) (z:E×E) := b • (z.1+h • z.2)
theorem reweight (μ:Measure A) [IsProbabilityMeasure μ] (R:A→E×E) (hR:Measurable R)
    {b χ p t:ℝ} (hv:0<var b χ p t) (F:A→ℝ) (_hF:Measurable F) (hI:Integrable F μ) :
    let X:=fun a=>center b t (R a)
    let Y:=fun z:A×E=>X z.1+Real.sqrt (var b χ p t) • z.2
    let law₀:=μ.prod (stdGaussian E)
    law₀[fun z=>F z.1 | (inferInstance:MeasurableSpace E).comap Y] =ᵐ[law₀] fun z=>post μ R b χ p t (Y z) F := by
  intro X Y law
  let m:=μ.map X
  have hX:Measurable X:=by dsimp [X,center];fun_prop
  let Q:=condDistrib F X μ
  let H:=fun x:E=>∫r,r ∂Q x
  have hH:StronglyMeasurable H:=stronglyMeasurable_id.integral_kernel
  have hProj:μ[F | (inferInstance:MeasurableSpace E).comap X] =ᵐ[μ] fun a=>H (X a):=
    condExp_ae_eq_integral_condDistrib' hX hI
  have hHX:Integrable (fun a=>H (X a)) μ:=integrable_condExp.congr hProj
  have hHI: Integrable H m:=(integrable_map_measure hH.aestronglyMeasurable hX.aemeasurable).2 hHX
  let : IsProbabilityMeasure m := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have hY:Measurable Y := by dsimp [Y];fun_prop
  let Y':=fun z:E×E=>z.1+Real.sqrt (var b χ p t) • z.2
  have hy':Measurable Y' := by dsimp [Y'];fun_prop
  have hQ:=projection μ (stdGaussian E) X Y' hX hy' F hI
  have hp: (fun z:A×E=>μ[F | (inferInstance:MeasurableSpace E).comap X] z.1)=ᵐ[law] (fun z=>H (X z.1)):=
    measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp hProj
  have hJ:law.map (fun z=>(Y z,X z.1))=observationJoint m (Real.sqrt (var b χ p t)) := by
    have hpr:=Measure.map_prod_map μ (stdGaussian E) hX (measurable_id:Measurable (id:E→E))
    rw [Measure.map_id] at hpr
    rw [observationJoint,hpr,Measure.map_map (by fun_prop) (hX.prodMap measurable_id)]
    rfl
  have heat:=HeatMarkCoupling.condExp_eq_posterior_of_joint law m (hX.comp measurable_fst) hY
    (Real.sqrt_pos.2 hv) hJ hH hHI
  have hE (o:E) : (∫ s,H s ∂posterior m (Real.sqrt (var b χ p t)) o)=post μ R b χ p t o F := by
    let k:=fun s:E=>HeatEquation.weight (var b χ p t) o s
    have hk:Measurable k:=by dsimp [k,HeatEquation.weight];fun_prop
    have hke(a:A):k (X a)=w b χ p t (R a) o:=rfl
    have hKZ:Integrable (fun a=>k (X a)*F a) μ:=hI.bdd_mul (hk.comp hX).aestronglyMeasurable
      (ae_of_all _ (fun a=>by rw [hke,Real.norm_of_nonneg (VisitTerminalRowLikelihood.pos _ _ _ _ _ _).le];exact le_one hv _ _))
    have hKH: (∫a,k (X a)*F a ∂μ)=(∫a,k (X a)*H (X a) ∂μ) := by
      have hs:StronglyMeasurable[(inferInstance:MeasurableSpace E).comap X] (k ∘ X):=
        hk.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
      have h := integral_congr_ae (condExp_smul_of_aestronglyMeasurable_left hs.aestronglyMeasurable hKZ hI)
      rw [integral_condExp hX.comap_le] at h
      exact h.trans (integral_congr_ae (hProj.mono (fun a ha=>congrArg (k (X a)*·) ha)))
    have hN: (∫a,k (X a)*H (X a) ∂μ)=num μ R b χ p t o F :=hKH.symm
    have hD: HeatEquation.normalizer m (var b χ p t) o=num μ R b χ p t o (fun _=>1) := by
      unfold HeatEquation.normalizer num
      rw [integral_map hX.aemeasurable hk.aestronglyMeasurable];simp only [mul_one];rfl
    have hn: (∫s,k s*H s ∂m)=num μ R b χ p t o F := by
      exact (integral_map (f:=fun s:E=>k s*H s) hX.aemeasurable
        (show AEStronglyMeasurable (fun s:E=>k s*H s) m from (hk.mul hH.measurable).aestronglyMeasurable)).trans hN
    rw [posterior,Real.sq_sqrt hv.le,integral_tilted]
    unfold post
    change (∫x,(k x/HeatEquation.normalizer m (var b χ p t) o) • H x ∂m)=_
    rw [←hn,←hD,←integral_div]
    apply integral_congr_ae (ae_of_all _ (fun x=>?_))
    rw [smul_eq_mul];ring
  exact hQ.trans ((condExp_congr_ae hp).trans (heat.trans (.of_forall fun z=>hE (Y z))))
end
end ColdStartV13.VisitTerminalMarkedBayes
#print axioms ColdStartV13.VisitTerminalMarkedBayes.reweight
namespace ColdStartV13.VisitTerminalPairedRow
open Set Filter MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalMarkedBayes
open ColdStartV13.HeatEquation (prefactor density)
open private prefactor_time_hasDerivAt from ColdStartV13.HeatEquation
noncomputable section
variable {A E:Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
def dens (μ:Measure A) (R:A→E×E) (b χ p h:ℝ) (o:E) :=
  prefactor E (var b χ p h)*num μ R b χ p h o (fun _=>1)
def weightedPair (μ:Measure A) (R:A→E×E) (b χ p h:ℝ) (o:E) (U Z F:A→ℝ) :=
  dens μ R b χ p h o*(post μ R b χ p h o U*(post μ R b χ p h o Z+(1+h)*post μ R b χ p h o F))
def dnum (μ:Measure A) (R:A→E×E) (b χ p h:ℝ) (o:E) (Z:A→ℝ) := ∫z,point R b χ p h o Z z ∂μ
def dpost (μ:Measure A) (R:A→E×E) (b χ p h:ℝ) (o:E) (Z:A→ℝ) :=
  let N:=num μ R b χ p h o (fun _=>1)
  dnum μ R b χ p h o Z/N-post μ R b χ p h o Z*(dnum μ R b χ p h o (fun _=>1)/N)
theorem variance_deriv (b χ p h:ℝ): HasDerivAt (var b χ p) (dvar b χ h) h := by
  apply (((((hasDerivAt_id h).pow 2).const_mul χ).const_sub (1/p)).const_mul (b^2)).congr_deriv
  dsimp [dvar];ring
theorem actual {μ:Measure A} [IsProbabilityMeasure μ] (R:A→E×E) (hR:Measurable R)
    {b χ p h:ℝ} (hv:0<var b χ p h) (o:E) (U Z F:A→ℝ) (hmU:Measurable U) (hmZ:Measurable Z) (hmF:Measurable F)
    (h0:Integrable (fun z:A=>(1+‖R z‖)^2) μ)
    (hU:Integrable (fun z=>(1+‖R z‖)^2*|U z|) μ)
    (hZ:Integrable (fun z=>(1+‖R z‖)^2*|Z z|) μ)
    (hF:Integrable (fun z=>(1+‖R z‖)^2*|F z|) μ) :
    let v:=var b χ p h
    let r:=prefactor E v
    let ρ:=dens μ R b χ p h o
    let N:=num μ R b χ p h o (fun _=>1)
    let md:=dnum μ R b χ p h o (fun _=>1)
    let u:=post μ R b χ p h o U
    let f:=post μ R b χ p h o F
    let z:=post μ R b χ p h o Z+(1+h)*f
    let du:=dpost μ R b χ p h o U
    let dz:=dpost μ R b χ p h o Z+f+(1+h)*dpost μ R b χ p h o F
    HasDerivAt (fun t=>weightedPair μ R b χ p t o U Z F)
      (((-(Module.finrank ℝ E:ℝ)/(2*v)*r)*dvar b χ h*N+r*md)*(u*z)+ρ*(du*z+u*dz)) h := by
  intro v r ρ N md u f z du dz
  have hnorm:=num_deriv R hR hv o (fun _=>1) measurable_const (by simpa using h0)
  have hr: HasDerivAt (fun t=>prefactor E (var b χ p t)) ((-(Module.finrank ℝ E:ℝ)/(2*v)*r)*dvar b χ h) h :=
    (prefactor_time_hasDerivAt (E:=E) hv).comp h (variance_deriv b χ p h)
  have hρ:=hr.mul hnorm
  have hu:=post_deriv R hR hv o U hmU hU h0
  have hz:=post_deriv R hR hv o Z hmZ hZ h0
  have hf:=post_deriv R hR hv o F hmF hF h0
  have hT:=hρ.mul (hu.mul (hz.add (((hasDerivAt_id h).const_add 1).mul hf)))
  apply hT.congr_deriv
  dsimp [v,r,ρ,N,md,u,z,f,du,dz,dpost,dnum,dens,post];ring
/-- Actual output marginal (not a made-up Gaussian row law). -/
theorem marginal {μ:Measure A} [IsProbabilityMeasure μ] (R:A→E×E) (hR:Measurable R)
    {b χ p h:ℝ} (hv:0<var b χ p h) :
    let X:=fun a=>center b h (R a)
    let Y:=fun z:A×E=>X z.1+Real.sqrt (var b χ p h) • z.2
    (μ.prod (stdGaussian E)).map Y=volume.withDensity (fun o=>ENNReal.ofReal (dens μ R b χ p h o)) := by
  intro X Y
  have hX:Measurable X := by dsimp [X,VisitTerminalMarkedBayes.center];fun_prop
  let ν:=μ.map X
  let : IsProbabilityMeasure ν:=(Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have he:=HeatEquation.gaussian_observation_density ν hv
  have hpr:=Measure.map_prod_map μ (stdGaussian E) hX (measurable_id:Measurable (id:E→E))
  rw [Measure.map_id] at hpr
  have hY: (μ.prod (stdGaussian E)).map Y=(ν.prod (stdGaussian E)).map (fun z:E×E=>z.1+Real.sqrt (var b χ p h) • z.2) := by
    rw [hpr,Measure.map_map (by fun_prop) (hX.prodMap measurable_id)];rfl
  rw [hY,he]
  apply withDensity_congr_ae
  exact ae_of_all _ (fun o=>by
    dsimp only
    unfold dens density HeatEquation.normalizer num
    simp only [mul_one]
    have hm : Measurable (HeatEquation.weight (var b χ p h) o: E→ℝ) := by unfold HeatEquation.weight;fun_prop
    exact congrArg (fun x:ℝ=>ENNReal.ofReal (prefactor E (var b χ p h)*x)) (integral_map hX.aemeasurable hm.aestronglyMeasurable))
end
end ColdStartV13.VisitTerminalPairedRow
#print axioms ColdStartV13.VisitTerminalPairedRow.actual
#print axioms ColdStartV13.VisitTerminalPairedRow.marginal
