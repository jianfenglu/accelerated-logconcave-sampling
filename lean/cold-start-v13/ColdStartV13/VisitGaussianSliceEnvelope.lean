import ColdStartV13.QuadratureTensor
import ColdStartV13.QuadratureFitTransfer
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
namespace ColdStartV13.VisitGaussianSliceEnvelope
open Set Filter Finset MeasureTheory
open ColdStartV13.QuadratureTensor ColdStartV13.QuadratureFitTransfer
open ColdStartV13.Quadrature ColdStartV13.QuadratureError ColdStartV13.QuadratureTail
noncomputable section
variable {Ω:Type} [MeasurableSpace Ω]

def unitLaw:Measure ℝ:=volume.restrict (Ioc 0 1)
instance: IsProbabilityMeasure unitLaw:=⟨by simp [unitLaw,Real.volume_Ioc]⟩
theorem ae_unit:∀ᵐ t ∂unitLaw,t∈Icc (0:ℝ) 1:=by
  filter_upwards [show ∀ᵐ t ∂unitLaw,t∈Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc] with t ht
  exact Ioc_subset_Icc_self ht

/-- A per-tape supremum in the deterministic quadrature certificate costs
just the two neighboring fixed-time Gaussian RMS estimates. No supremum
is moved inside a fixed-time Gaussian bound. The FTC uses the derivative
of the square, avoiding an integrable supremum hypothesis. -/
theorem pathwise (f g:ℝ→ℝ) (hf:ContinuousOn f unit) (hg:ContinuousOn g unit)
    (hd:∀t∈Ioo (0:ℝ) 1,HasDerivAt f (g t) t) {t:ℝ} (ht:t∈unit):
    (f t)^2≤(f 0)^2+∫ v,((f v)^2+(g v)^2) ∂unitLaw:=by
  let D:=fun v=>2*f v*g v
  let H:=fun v=>(f v)^2+(g v)^2
  have Dcont:ContinuousOn D unit:=(continuousOn_const.mul hf).mul hg
  have Hcont:ContinuousOn H unit:=(hf.pow 2).add (hg.pow 2)
  have hsub:Icc (0:ℝ) t⊆unit:=Icc_subset_Icc_right ht.2
  have hd'(v)(hv:v∈Ioo (0:ℝ) t):HasDerivAt (fun a=>(f a)^2) (D v) v:=by
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,D] using
      (hd v ⟨hv.1,hv.2.trans_le ht.2⟩).fun_pow 2
  have hft:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((hf.pow 2).mono hsub) hd' ((Dcont.mono hsub).intervalIntegrable_of_Icc ht.1)
  have hab:(∫ v in (0:ℝ)..t,D v)≤∫ v in (0:ℝ)..t,H v:=by
    apply intervalIntegral.integral_mono ht.1 ((Dcont.mono hsub).intervalIntegrable_of_Icc ht.1) ((Hcont.mono hsub).intervalIntegrable_of_Icc ht.1)
    intro v;dsimp [D,H];nlinarith only [sq_nonneg (f v-g v)]
  have hbig:(∫ v in (0:ℝ)..t,H v)≤∫ v in (0:ℝ)..1,H v:=
    intervalIntegral.integral_mono_interval (le_refl 0) ht.1 ht.2
      (ae_of_all _ (fun v=>add_nonneg (sq_nonneg _) (sq_nonneg _))) (Hcont.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one] at hbig
  change (f t)^2≤(f 0)^2+∫ v in Ioc (0:ℝ) 1,H v
  simp only [Pi.pow_apply] at hft
  linarith only [hab.trans hbig,hft]

def cap (F G:ℝ→Ω→ℝ) (z:Ω):ℝ:=(F 0 z)^2+∫ t,((F t z)^2+(G t z)^2) ∂unitLaw
omit [MeasurableSpace Ω] in
theorem cap_nonneg (F G:ℝ→Ω→ℝ) (z:Ω):0≤cap F G z:=
  add_nonneg (sq_nonneg _) (integral_nonneg (fun _=>add_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- Gaussian Fubini for the envelope of one top coefficient; F and G
only need square-integrability at each physical time on [0,1]. -/
theorem energy (μ:Measure Ω) [SFinite μ] (F G:ℝ→Ω→ℝ)
    (hFG:AEStronglyMeasurable (fun p:ℝ×Ω=>(F p.1 p.2)^2+(G p.1 p.2)^2) (unitLaw.prod μ))
    (A B:ℝ) (hf:∀t∈unit,MemLp (F t) 2 μ ∧ (∫z,(F t z)^2 ∂μ)≤A)
    (hg:∀t∈unit,MemLp (G t) 2 μ ∧ (∫z,(G t z)^2 ∂μ)≤B):
    Integrable (cap F G) μ ∧ (∫z,cap F G z ∂μ)≤2*A+B:=by
  let H:=fun p:ℝ×Ω=>(F p.1 p.2)^2+(G p.1 p.2)^2
  have hpos(p:ℝ×Ω):0≤H p:=add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hI(t)(ht:t∈unit):Integrable (fun z=>H (t,z)) μ:=((hf t ht).1.integrable_sq).add (hg t ht).1.integrable_sq
  have hB(t)(ht:t∈unit):(∫z,H (t,z) ∂μ)≤A+B:=by
    change (∫ z,(F t z)^2+(G t z)^2 ∂μ)≤_
    rw [integral_add (hf t ht).1.integrable_sq (hg t ht).1.integrable_sq];exact add_le_add (hf t ht).2 (hg t ht).2
  have hbase:=hf 0 (show (0:ℝ)∈unit by constructor <;> norm_num)
  have hProd:Integrable H (unitLaw.prod μ):=by
    apply (integrable_prod_iff hFG).2
    refine ⟨ae_unit.mono hI, (integrable_const (μ:=unitLaw) (A+B)).mono' hFG.norm.integral_prod_right' ?_⟩
    filter_upwards [ae_unit] with t ht
    change ‖∫ z,‖H (t,z)‖ ∂μ‖≤A+B
    simp only [Real.norm_of_nonneg (hpos _)]
    rw [Real.norm_of_nonneg (integral_nonneg (fun z=>hpos (t,z)))]
    exact hB t ht
  have hCap:Integrable (cap F G) μ:=hbase.1.integrable_sq.add hProd.integral_prod_right
  refine ⟨hCap,?_⟩
  unfold cap
  rw [integral_add hbase.1.integrable_sq hProd.integral_prod_right]
  change (∫z,(F 0 z)^2 ∂μ)+(∫ z,∫t,H (t,z) ∂unitLaw ∂μ)≤2*A+B
  rw [← integral_prod_symm H hProd,integral_prod H hProd]
  have hi: (∫ t,∫z,H (t,z) ∂μ ∂unitLaw) ≤ ∫ _:ℝ,A+B ∂unitLaw:=
    integral_mono_ae hProd.integral_prod_left (integrable_const _) (ae_unit.mono hB)
  have hi':(∫ t,∫z,H (t,z) ∂μ ∂unitLaw)≤A+B:=by simpa using hi
  linarith only [hi',hbase.2]

/-- Deterministic pathwise Chebyshev approximation in Gaussian mean square.
One additional TRUE derivative beyond the order used by the existing rate
is all that is spent; there is no a priori pathwise uniform derivative input. -/
theorem interpolate (μ:Measure Ω) [SFinite μ] (J:ℕ→ℝ→Ω→ℝ)
    (k p M:ℕ) (hp:0<p) (hM:M≤p+1) (hfreq:2*(k+4)≤M)
    (hc:∀n z,ContinuousOn (fun t=>J n t z) unit)
    (hd:∀n t,t∈unit→∀ z,HasDerivAt (fun v=>J n v z) (J (n+1) t z) t)
    (hFG:AEStronglyMeasurable (fun y:ℝ×Ω=>(J (k+4) y.1 y.2)^2+(J (k+4+1) y.1 y.2)^2) (unitLaw.prod μ))
    (A B:ℝ) (hf:∀t∈unit,MemLp (J (k+4) t) 2 μ ∧ (∫z,(J (k+4) t z)^2 ∂μ)≤A)
    (hg:∀t∈unit,MemLp (J (k+4+1) t) 2 μ ∧ (∫z,(J (k+4+1) t z)^2 ∂μ)≤B)
    {x:ℝ} (hx:x∈unit)
    (hm:AEStronglyMeasurable (fun z=>J 0 x z-QuadratureTensor.interpolate p (fun t=>J 0 t z) x) μ):
    let D:=fun z=>J 0 x z-QuadratureTensor.interpolate p (fun t=>J 0 t z) x
    let C:=(1+valueNorm p)*(2/((M-1:ℕ):ℝ)^(k+1))
    MemLp D 2 μ ∧ (∫ z,(D z)^2 ∂μ)≤C^2*(2*A+B):=by
  intro D C
  let Z:=cap (J (k+4)) (J (k+4+1))
  have HC:0≤C:=by unfold C valueNorm;positivity
  have hZ(z:Ω):0≤Z z:=cap_nonneg _ _ z
  have H:=energy μ (J (k+4)) (J (k+4+1)) hFG A B hf hg
  have he(z:Ω):(D z)^2≤C^2*Z z:=by
    let K:=Real.sqrt (Z z)
    have cert:SliceCertificate k (fun t=>J 0 t z) K:=by
      refine ⟨fun n t=>J n t z,rfl,fun n _=>hc n z,fun n _ t ht=>hd n t ht z,?_⟩
      intro t ht
      rw [Real.norm_eq_abs]
      apply Real.le_sqrt_of_sq_le
      simpa only [sq_abs,Z,cap] using pathwise (fun t=>J (k+4) t z) (fun t=>J (k+4+1) t z)
        (hc _ z) (hc _ z) (fun y hy=>hd _ y ⟨hy.1.le,hy.2.le⟩ z) ht
    have h:|D z|≤C*K:=by
      have e:=(interpolate_rates hp hM hfreq (Real.sqrt_nonneg _) cert hx).1
      change |D z|≤(1+valueNorm p)*baseError M k K at e
      exact e.trans_eq (by unfold C baseError;ring)
    calc (D z)^2=|D z|^2:=(sq_abs _).symm
         _≤(C*K)^2:=(sq_le_sq₀ (abs_nonneg _) (mul_nonneg HC (Real.sqrt_nonneg _))).2 h
         _=C^2*Z z:=by rw [mul_pow,Real.sq_sqrt (hZ z)]
  have hInt:Integrable (fun z=>(D z)^2) μ:=by
    apply (H.1.const_mul (C^2)).mono' (hm.pow 2)
    apply ae_of_all;intro z
    change ‖(D z)^2‖≤C^2*Z z
    rw [Real.norm_of_nonneg (sq_nonneg _)];exact he z
  refine ⟨(memLp_two_iff_integrable_sq hm).2 hInt,?_⟩
  have hI:=integral_mono hInt (H.1.const_mul (C^2)) he
  rw [integral_const_mul] at hI
  exact hI.trans (mul_le_mul_of_nonneg_left H.2 (sq_nonneg _))
end
end ColdStartV13.VisitGaussianSliceEnvelope
#print axioms ColdStartV13.VisitGaussianSliceEnvelope.interpolate
