import ColdStartV13.VisitGaussianCubeAndFejer
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
open Set Finset Filter MeasureTheory ProbabilityTheory
open ColdStartV13.QuadratureTensor ColdStartV13.QuadratureError ColdStartV13.GaussianSobolev
open ColdStartV13.VisitGaussianSliceEnvelope ColdStartV13.VisitGaussianClockInterpolate
open scoped ContDiff Topology
namespace ColdStartV13.VisitGaussianVectorCertificate
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
variable {Ω:Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]

theorem actual (μ:Measure Ω) [SFinite μ] (J:ℕ→ℝ→Ω→E) (k:ℕ)
    (hc:∀j,ContinuousOn (fun p:ℝ×Ω=>J j p.1 p.2) (unit ×ˢ univ))
    (hd:∀ j t,t∈unit→∀z,HasDerivAt (fun s=>J j s z) (J (j+1) t z) t)
    (A B:ℝ) (hA:∀i t,t∈unit→MemLp (fun z=>J (k+4) t z i) 2 μ ∧ (∫z,(J (k+4) t z i)^2 ∂μ)≤A)
    (hB:∀i t,t∈unit→MemLp (fun z=>J (k+4+1) t z i) 2 μ ∧ (∫z,(J (k+4+1) t z i)^2 ∂μ)≤B):
    ∃H:Ω→ℝ,(∀z,0≤H z) ∧ Integrable H μ ∧ (∫z,H z ∂μ)≤(Fintype.card ι:ℝ)*(2*A+B) ∧
      ∀z,Nonempty (SliceCertificate k (fun t=>J 0 t z) (Real.sqrt (H z))):=by
  let F:=fun i (t:ℝ) z=>J (k+4) t z i
  let G:=fun i (t:ℝ) z=>J (k+4+1) t z i
  let H:=fun z=>∑i:ι,cap (F i) (G i) z
  have hc'(n)(z):ContinuousOn (fun t=>J n t z) unit:=(hc _).comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h=>⟨h,trivial⟩)
  have hci(i:ι)(n):ContinuousOn (fun y:ℝ×Ω=>J n y.1 y.2 i) (unit ×ˢ univ):=(EuclideanSpace.proj i).continuous.comp_continuousOn (hc _)
  have hpi(i:ι):Integrable (cap (F i) (G i)) μ ∧ (∫z,cap (F i) (G i) z ∂μ)≤2*A+B:=
    energy μ _ _ (restricted_meas (((hci i (k+4)).pow 2).add ((hci i (k+4+1)).pow 2))) A B (hA i) (hB i)
  have hi:Integrable H μ:=integrable_finsetSum univ (fun i _=>(hpi i).1)
  refine ⟨H,fun z=>sum_nonneg (fun i _=>cap_nonneg _ _ z),hi,?_,?_⟩
  · change (∫z,∑i:ι,cap (F i) (G i) z ∂μ)≤_
    rw [integral_finsetSum univ (fun i _=>(hpi i).1)]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _=>(hpi i).2)
  · intro z
    refine ⟨⟨fun n t=>J n t z,rfl,fun n _ =>hc' n z,fun n _ t ht=>hd n t ht z,?_⟩⟩
    intro t ht
    apply Real.le_sqrt_of_sq_le
    rw [EuclideanSpace.real_norm_sq_eq]
    apply sum_le_sum
    intro i _
    let π:E→L[ℝ]ℝ:=EuclideanSpace.proj i
    have hF:ContinuousOn (fun v=>F i v z) unit:=π.continuous.comp_continuousOn (hc' (k+4) z)
    have hG:ContinuousOn (fun v=>G i v z) unit:=π.continuous.comp_continuousOn (hc' (k+4+1) z)
    have he:=pathwise (fun v=>F i v z) (fun v=>G i v z) hF hG
      (fun v hv=>π.hasFDerivAt.comp_hasDerivAt v (hd (k+4) v ⟨hv.1.le,hv.2.le⟩ z)) ht
    exact he
end
end ColdStartV13.VisitGaussianVectorCertificate
#print axioms ColdStartV13.VisitGaussianVectorCertificate.actual

open Set Finset Filter MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.Quadrature ColdStartV13.QuadratureFit ColdStartV13.QuadratureFitTransfer
open ColdStartV13.QuadratureError ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail
open ColdStartV13.VisitGaussianInitialMismatch ColdStartV13.ComparisonTableTree ColdStartV13.ImplicitRowMap
open ColdStartV13.VisitInitialMarkedReadWeights ColdStartV13.VisitGaussianInitialScalarReduction
open scoped NNReal Topology BigOperators
namespace ColdStartV13.VisitGaussianRootPathwise
noncomputable section
variable {ι:Type} [Fintype ι] {p:ℕ} {q L:ℝ}
local notation "E"=>V ι

theorem qprice (F:Frame p q L E) (x z:E) (Y:Clock p→E→E) {e:ℝ} (he:0≤e)
    (hn:∀i,‖nodeError F x Y i z‖≤e):
    ∀i,‖qdelta F x Y i z‖≤(F.lip:ℝ)*(e/(1-(F.lip:ℝ)*F.rootBound)):=by
  let y:=fun j=>Y j z
  let f:=fun i=>F.force (rootRadius p i)
  let M:=rootMatrix p
  let b:=rootRight p x z
  have hp:0<1-(F.lip:ℝ)*F.rootBound:=by
    apply sub_pos.mpr;exact_mod_cast F.root_contract
  have h:‖b-residual M f y‖≤e:=by
    apply (pi_norm_le_iff_of_nonneg he).2
    intro i
    have eq:(b-residual M f y) i=nodeError F x Y i z:=by
      change b i-(Y i z-∑j,M i j • f j (Y j z))=(b i+∑j,M i j • f j (Y j z))-Y i z
      abel
    rw [eq];exact hn i
  have H:=solve_dist_bound M f F.root_force_lip F.root_row F.root_contract b (residual M f y)
  rw [solve_residual] at H
  change ‖F.rootSolve x z-y‖≤_ at H
  intro i
  apply ((F.root_force_lip i).norm_sub_le _ _).trans
  apply mul_le_mul_of_nonneg_left _ F.lip.coe_nonneg
  exact ((norm_le_pi_norm (F.rootSolve x z-y) i).trans H).trans (div_le_div_of_nonneg_right h hp.le)

theorem readprice (F:Frame p q L E) (x z:E) (Y:Clock p→E→E) {e h:ℝ} (he:0≤e)
    (hn:∀i,‖nodeError F x Y i z‖≤e) (t:ℝ) (b:Bool) (S:E→E)
    (hread:‖readError F Y t b S z‖≤h):
    ‖readout F t x b z-S z‖≤h+(∑j,|weights p t b j|)*((F.lip:ℝ)*(e/(1-(F.lip:ℝ)*F.rootBound))):=by
  rw [readout_eq F t x Y b S z]
  apply (norm_add_le _ _).trans
  apply add_le_add hread
  apply (norm_sum_le _ _).trans
  rw [sum_mul]
  apply sum_le_sum;intro j _
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (qprice F x z Y he hn j) (abs_nonneg _)

/-- The only genuine smallness input here is a single high-order
certificate for the true force at the original seed. No random solved
rows or residuals have to be measurable a priori. -/
theorem bare (F:Frame p q L E) (hp:1≤p) (x z:E) (S dS:ℝ→E→E) (f:ℝ→E)
    {k:ℕ} (hfreq:2*(k+4)≤2^p) {Z:ℝ} (hZ:0≤Z) (cert:SliceCertificate k f Z)
    (H:∀v∈unit,
      let Y:=trueCenter p x S
      let P:=fitFunction (gridN p) (2^p) (fun i=>f (Quadrature.node (order (gridN p)) i))
      readError F Y (v/2) false (S (v/2)) z=(1/2:ℝ) • ((∫t in (0:ℝ)..v,f t)-(∫t in (0:ℝ)..v,P t)) ∧
      readError F Y (v/2) true (dS (v/2)) z=f v-P v)
    (v:ℝ) (hv:v∈unit) (b:Bool):
    let M:ℕ:=2^p
    let eta:=(1+8*(M:ℝ)^2)*baseError M k Z
    let ref:=if b then dS (v/2) z else S (v/2) z
    ‖readout F (v/2) x b z-ref‖≤eta+(∑j,|weights p (v/2) b j|)*((F.lip:ℝ)*((eta/4)/(1-(F.lip:ℝ)*F.rootBound))):=by
  intro M eta ref
  let Y:=trueCenter p x S
  have hM:2≤M:=by simpa only [M,pow_one] using Nat.pow_le_pow_right (by decide:0<2) hp
  have hη:0≤eta:=by dsimp [eta,baseError];positivity
  have hp'(t)(ht:t∈unit):‖readError F Y (t/2) false (S (t/2)) z‖≤eta/2:=by
    rw [(H t ht).1,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num:0≤(1/2:ℝ))]
    have e:=fit_primitive_error hM (order_gridN p hp) hfreq hZ cert ht
    have e':‖(∫s in (0:ℝ)..t,f s)-(∫s in (0:ℝ)..t,fitFunction (gridN p) M (fun i=>f (Quadrature.node (order (gridN p)) i)) s)‖≤eta:=
      e.trans (mul_le_of_le_one_left hη ht.2)
    linarith only [e']
  have hq(t)(ht:t∈unit):‖readError F Y (t/2) true (dS (t/2)) z‖≤eta:=by
    rw [(H t ht).2]
    exact (fit_rates_from_derivatives hM (order_gridN p hp) hfreq hZ cert ht).1
  have hrow(i:Clock p):‖nodeError F x Y i z‖≤eta/4:=by
    let w:=Quadrature.node (M^2) i
    have hw:w∈unit:=node_mem_unitInterval _ _
    have hg:=node F x S i z
    change nodeError F x Y i z=(w/2) • readError F Y (w/2) false (S (w/2)) z at hg
    rw [hg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hw.1 (by norm_num))]
    calc (w/2)*‖readError F Y (w/2) false (S (w/2)) z‖≤(1/2)*(eta/2):=by gcongr;exact hw.2;exact hp' w hw
         _=eta/4:=by ring
  cases b with
  | true=>exact readprice F x z Y (by positivity) hrow (v/2) true (dS (v/2)) (hq v hv)
  | false=>exact readprice F x z Y (by positivity) hrow (v/2) false (S (v/2)) ((hp' v hv).trans (by linarith))
end
end ColdStartV13.VisitGaussianRootPathwise
#print axioms ColdStartV13.VisitGaussianRootPathwise.bare

namespace ColdStartV13.VisitGaussianRootSolved
open Set Finset Filter MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.Quadrature
open ColdStartV13.QuadratureError ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail
open ColdStartV13.VisitGaussianInitialMismatch ColdStartV13.ComparisonTableTree ColdStartV13.ImplicitRowMap
open ColdStartV13.VisitInitialMarkedReadWeights ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.VisitInitialLieForce ColdStartV13.VisitGaussianInitialScalarReduction ColdStartV13.VisitGaussianRootPathwise
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.GainFieldLipschitz
open ColdStartV13.ForceMixing ColdStartV13.CurvatureBridge
open scoped NNReal Topology ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] {p:ℕ} {q L:ℝ}
local notation "E"=>V ι

theorem continuous_read (F:Frame p q L E) (x:E) (t:ℝ)(b:Bool):
    Continuous (readout F t x b):=by
  let f:=fun i=>F.force (rootRadius p i)
  let M:=rootMatrix p
  let Sol:=solve M f F.root_force_lip F.root_row F.root_contract
  have hc₀:(F.lip:ℝ)*F.rootBound<1:=by exact_mod_cast F.root_contract
  let K:NNReal:=⟨(1-(F.lip:ℝ)*F.rootBound)⁻¹,inv_nonneg.mpr (sub_nonneg.mpr hc₀.le)⟩
  have hSol:LipschitzWith K Sol:=by
    apply LipschitzWith.of_dist_le_mul
    intro y z;rw [dist_eq_norm,dist_eq_norm]
    exact (solve_dist_bound M f F.root_force_lip F.root_row F.root_contract y z).trans_eq (by change ‖y-z‖/(1-(F.lip:ℝ)*F.rootBound)=(1-(F.lip:ℝ)*F.rootBound)⁻¹*‖y-z‖;ring)
  have hc:Continuous (fun z=>F.rootSolve x z):=by
    apply hSol.continuous.comp
    apply continuous_pi;intro i
    change Continuous (fun z:E=>x+(Quadrature.node ((2^p)^2) i/2) • z)
    fun_prop
  have hsum(b':Bool):Continuous (fun z=>∑j,weights p t b' j • F.force (rootRadius p j) (F.rootSolve x z j)):=by
    apply continuous_finsetSum;intro j _
    have hconst:Continuous (fun _:E=>weights p t b' j):=continuous_const
    have hfj:Continuous (fun z:E=>F.force (rootRadius p j) (F.rootSolve x z j)):=(F.root_force_lip j).continuous.comp ((continuous_apply j).comp hc)
    exact hconst.smul hfj
  cases b with
  | false=>exact continuous_id.add (hsum false)
  | true=>
    have e:readout F t x true=(fun z=>∑j,weights p t true j • F.force (rootRadius p j) (F.rootSolve x z j)):=by
      funext z;exact (initialB_time_derivative F x z t).deriv
    rw [e];exact hsum true

theorem price {U:E→ℝ} {κ a:ℝ} (hk:1≤κ) (ha:0<a) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (x:E) (F:Frame p q L E) (hp:1≤p)
    (hforce:∀η,0<η→η≤1→F.force η=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) η):
    let f:=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
    ∃ A:ℝ→E→E,(∀z,A 0 z=z) ∧ (∀v∈unit,∀z,HasDerivAt (fun s=>A s z) ((-1/2:ℝ) • raw f x (v,A v z)) v) ∧
      let J:=fun n t z=>jet f x n (t,A t z)
      ∀k:ℕ,2*(k+4)≤2^p→∀ c₀ c₁:ℝ,
      (∀i t,t∈unit→MemLp (fun z=>J (k+4) t z i) 2 (stdGaussian E) ∧ (∫z,(J (k+4) t z i)^2 ∂stdGaussian E)≤c₀)→
      (∀i t,t∈unit→MemLp (fun z=>J (k+4+1) t z i) 2 (stdGaussian E) ∧ (∫z,(J (k+4+1) t z i)^2 ∂stdGaussian E)≤c₁)→
      ∀v∈unit,∀b:Bool,
      let S:=fun (t:ℝ) z=>A (2*t) z
      let V:=fun z=>readout F (v/2) x b z-(if b then deriv (fun t=>S t z) (v/2) else S (v/2) z)
      let M:ℕ:=2^p
      let dct:=(1+8*(M:ℝ)^2)*(2/((M-1:ℕ):ℝ)^(k+1))
      let C:=dct+(∑j,|weights p (v/2) b j|)*((F.lip:ℝ)*((dct/4)/(1-(F.lip:ℝ)*F.rootBound)))
      MemLp V 2 (stdGaussian E) ∧ (∫z,‖V z‖^2 ∂stdGaussian E)≤C^2*((Fintype.card ι:ℝ)*(2*c₀+c₁)):=by
  intro f
  obtain ⟨A,hc,h₀,hD,hJ,hder,hreads⟩:=VisitGaussianInitialPhysicalFejer.actual hk ha hU hsc hLip x₀ hmode x F hp hforce
  refine ⟨A,h₀,hD,?_⟩
  intro J k hfreq c₀ c₁ hA hB v hv b S V M dct C
  let dS:=fun t z=>deriv (fun t'=>S t' z) t
  obtain ⟨H,hH,hI,hPrice,hcert⟩:=VisitGaussianVectorCertificate.actual (stdGaussian E) J k hJ hder c₀ c₁ hA hB
  have hden:0<1-(F.lip:ℝ)*F.rootBound:=by apply sub_pos.mpr;exact_mod_cast F.root_contract
  have hC:0≤C:=by dsimp [C,dct];positivity
  have hpt(z):‖V z‖^2≤C^2*H z:=by
    let Z:=Real.sqrt (H z)
    let fq:=fun w=>J 0 w z
    obtain ⟨cert⟩:=hcert z
    have H₀:=bare F hp x z S dS fq hfreq (Real.sqrt_nonneg _) cert (fun w hw=>hreads w hw z) v hv b
    have H₁:‖V z‖≤C*Z:=H₀.trans_eq (by dsimp [C,dct,Z,baseError];ring)
    apply ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (Real.sqrt_nonneg _))).2 H₁).trans_eq
    rw [mul_pow,show Z^2=H z from Real.sq_sqrt (hH z)]
  have hv2:2*(v/2)=v:=by ring
  have hS:Continuous (S (v/2)):=by change Continuous (A (2*(v/2)));rw [hv2];exact hc v hv
  have hs'(z):deriv (fun t=>S t z) (v/2)= -J 0 v z:=by
    have htime:2*(v/2)∈unit:=by rwa [hv2]
    have hfast:HasDerivAt (fun t:ℝ=>2*t) 2 (v/2):=by simpa using (hasDerivAt_id (v/2)).const_mul (2:ℝ)
    have Hg:=(hD (2*(v/2)) htime z).scomp (v/2) hfast
    change HasDerivAt (fun t=>S t z) ((2:ℝ) • ((-1/2:ℝ) • raw f x (2*(v/2),A (2*(v/2)) z))) (v/2) at Hg
    rw [hv2] at Hg
    rw [Hg.deriv];change (2:ℝ) • ((-1/2:ℝ) • J 0 v z) = _;module
  have hSc:Continuous (fun z=>deriv (fun t=>S t z) (v/2)):=by
    simp_rw [hs']
    exact ((hJ 0).comp_continuous (continuous_const.prodMk continuous_id) (fun _=>⟨hv,trivial⟩)).neg
  have hVc:Continuous V:=by cases b with
                             | false=>exact (continuous_read F x _ false).sub hS
                             | true=>exact (continuous_read F x _ true).sub hSc
  have hInt:Integrable (fun z=>‖V z‖^2) (stdGaussian E):=by
    apply (hI.const_mul (C^2)).mono' (hVc.norm.pow 2).aestronglyMeasurable
    apply ae_of_all;intro z
    change ‖‖V z‖^2‖≤C^2*H z
    rw [Real.norm_of_nonneg (sq_nonneg _)];exact hpt z
  refine ⟨(memLp_two_iff_integrable_sq_norm hVc.aestronglyMeasurable).2 hInt,?_⟩
  have he:=integral_mono hInt (hI.const_mul (C^2)) hpt
  rw [integral_const_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left hPrice (sq_nonneg C))
end
end ColdStartV13.VisitGaussianRootSolved
#print axioms ColdStartV13.VisitGaussianRootSolved.price

