import ColdStartV13.VisitGaussianInteriorTrueForce
import ColdStartV13.VisitGaussianSliceEnvelope
import ColdStartV13.VisitRMS
import ColdStartV13.VisitCoefficients
import Mathlib.Analysis.Calculus.ParametricIntegral
open Set Filter MeasureTheory
open scoped Topology
namespace ColdStartV13.VisitGaussianCompactSlopeIntegral
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Interchange the signed angular derivative and the actual compact
horizontal graded integral on each original tape. The continuity
hypotheses are literal local joint regularity, not Gaussian costs. -/
theorem actual (F D:ℝ→ℝ→E) (c ε:ℝ) (he:0<ε)
    (hF:ContinuousOn (fun p:ℝ×ℝ=>F p.1 p.2) (Icc (c-ε) (c+ε) ×ˢ Icc (0:ℝ) 1))
    (hD:ContinuousOn (fun p:ℝ×ℝ=>D p.1 p.2) (Icc (c-ε) (c+ε) ×ˢ Icc (0:ℝ) 1))
    (hd:∀z∈Ioo (c-ε) (c+ε),∀t∈Icc (0:ℝ) 1,HasDerivAt (F · t) (D z t) z):
    HasDerivAt (fun z=>∫t in (0:ℝ)..1,F z t) (∫t in (0:ℝ)..1,D c t) c:=by
  let S:=Icc (c-ε) (c+ε) ×ˢ Icc (0:ℝ) 1
  let N:=Ioo (c-ε) (c+ε)
  let μ:=volume.restrict (Ioc (0:ℝ) 1)
  have hc:c∈N:=⟨sub_lt_self _ he,lt_add_of_pos_right _ he⟩
  have hN:N∈𝓝 c:=Ioo_mem_nhds hc.1 hc.2
  have hFc(z)(hz:z∈N):ContinuousOn (F z) (Icc (0:ℝ) 1):=by
    let m:=fun t:ℝ=>(z,t)
    have hm:Continuous m:=continuous_const.prodMk continuous_id
    exact hF.comp hm.continuousOn (fun t ht=>⟨Ioo_subset_Icc_self hz,ht⟩)
  have hDc:ContinuousOn (D c) (Icc (0:ℝ) 1):=by
    let m:=fun t:ℝ=>(c,t)
    have hm:Continuous m:=continuous_const.prodMk continuous_id
    exact hD.comp hm.continuousOn (fun t ht=>⟨Ioo_subset_Icc_self hc,ht⟩)
  have hme(z)(hz:z∈N):AEStronglyMeasurable (F z) μ:=
    ((hFc z hz).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hdme:AEStronglyMeasurable (D c) μ:=(hDc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hInt:Integrable (F c) μ:=(hFc c hc).integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  have hS:IsCompact S:=isCompact_Icc.prod isCompact_Icc
  obtain ⟨p,hp,C⟩:=hS.exists_isMaxOn (show S.Nonempty from ⟨(c,0),Ioo_subset_Icc_self hc,by norm_num⟩) hD.norm
  have hae:∀ᵐ t ∂μ,t∈Icc (0:ℝ) 1:=(ae_restrict_mem measurableSet_Ioc).mono Ioc_subset_Icc_self
  have hbound:∀ᵐ t ∂μ,∀z∈N,‖D z t‖≤‖D p.1 p.2‖:=
    hae.mono (fun t ht z hz=>C (show (z,t)∈S from ⟨Ioo_subset_Icc_self hz,ht⟩))
  have h:= (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=F) (F':=D) hN
    ((show ∀ᶠ z in 𝓝 c,z∈N from hN).mono hme) hInt hdme hbound (integrable_const _) (hae.mono (fun t ht z hz=>hd z hz t ht))).2
  simpa only [intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1),μ] using h
end
end ColdStartV13.VisitGaussianCompactSlopeIntegral
#print axioms ColdStartV13.VisitGaussianCompactSlopeIntegral.actual

open Set Finset MeasureTheory Filter
open ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail ColdStartV13.Quadrature
open ColdStartV13.VisitCoefficients
namespace ColdStartV13.VisitGaussianTensorRMS
noncomputable section
variable {Ω E:Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

def Weight (p:ℕ) (c:ℕ→ℝ):ℝ:=∑ i ∈ Finset.range (p+1),|datumWeight p c i|
theorem nonnegWeight (p:ℕ) (c:ℕ→ℝ):0≤Weight p c:=by unfold Weight;positivity

theorem read {p:ℕ} (c:ℕ→ℝ) (f:ℝ→Ω→E) (μ:Measure Ω) (C:ℝ)
    (hf:∀i≤p,MemLp (f (node p i)) 2 μ ∧ VisitRMS.rms μ (f (node p i))≤C):
    let V:=fun z=>gridRead p c (fun t=>f t z)
    MemLp V 2 μ ∧ VisitRMS.rms μ V≤Weight p c*C:=by
  intro V
  have e:V=(fun z=>∑ i ∈ Finset.range (p+1),datumWeight p c i • f (node p i) z):=
    funext (fun z=>gridRead_eq p c (fun t=>f t z))
  rw [e]
  have hp(i)(hi:i∈range (p+1)):=hf i (Nat.le_of_lt_succ (mem_range.1 hi))
  refine ⟨memLp_finsetSum _ (fun i hi=>(hp i hi).1.const_smul _),?_⟩
  have H:=VisitRMS.rms_sum_le μ (range (p+1)) (fun i z=>datumWeight p c i • f (node p i) z)
    (fun i hi=>(hp i hi).1.const_smul _)
  apply H.trans
  unfold Weight
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  change VisitRMS.rms μ ((datumWeight p c i) • f (node p i))≤_
  rw [VisitRMS.rms_smul]
  exact mul_le_mul_of_nonneg_left (hp i hi).2 (abs_nonneg _)

theorem two_axis (μ:Measure Ω) (p q:ℕ) (cu cv:ℕ→ℝ) (F:ℝ→ℝ→Ω→E)
    (u v:ℝ) (B C:ℝ)
    (hU:let U:=fun z=>F u v z-gridRead p cu (fun x=>F x v z)
        MemLp U 2 μ ∧ VisitRMS.rms μ U≤B)
    (hV:∀i≤p,let V:=fun z=>F (node p i) v z-gridRead q cv (fun y=>F (node p i) y z)
        MemLp V 2 μ ∧ VisitRMS.rms μ V≤C):
    let D:=fun z=>F u v z-gridRead p cu (fun x=>gridRead q cv (fun y=>F x y z))
    MemLp D 2 μ ∧ VisitRMS.rms μ D≤B+Weight p cu*C:=by
  intro D
  let U:=fun z=>F u v z-gridRead p cu (fun x=>F x v z)
  let V:=fun x z=>F x v z-gridRead q cv (fun y=>F x y z)
  let R:=fun z=>gridRead p cu (fun x=>V x z)
  have hR:=read cu V μ C hV
  have he:D=U+R:=by
    funext z
    change F u v z - gridRead p cu (fun x=>gridRead q cv (fun y=>F x y z)) =
      F u v z-gridRead p cu (fun x=>F x v z)+gridRead p cu (fun x=>F x v z-gridRead q cv (fun y=>F x y z))
    rw [gridRead_sub];abel
  rw [he]
  refine ⟨hU.1.add hR.1,?_⟩
  exact (VisitRMS.rms_add_le μ hU.1 hR.1).trans (add_le_add hU.2 hR.2)

/- No mixed derivatives or jointly bounded random top derivative required.
The third read can be evaluation or signed slope, without changing the
two inner value-error assumptions. -/
theorem three_axis (μ:Measure Ω) (p q m:ℕ) (cu cv cw:ℕ→ℝ) (F:ℝ→ℝ→ℝ→Ω→E) (u v:ℝ) (D:Ω→E)
    (B C H:ℝ)
    (hZ:let Z:=fun z=>D z-gridRead m cw (fun s=>F u v s z)
      MemLp Z 2 μ ∧ VisitRMS.rms μ Z≤H)
    (hU:∀j≤m,let U:=fun z=>F u v (node m j) z-gridRead p cu (fun x=>F x v (node m j) z)
      MemLp U 2 μ ∧ VisitRMS.rms μ U≤B)
    (hV:∀j≤m,∀i≤p,let V:=fun z=>F (node p i) v (node m j) z-gridRead q cv (fun y=>F (node p i) y (node m j) z)
      MemLp V 2 μ ∧ VisitRMS.rms μ V≤C):
    let R:=fun z=>D z-gridRead m cw (fun s=>gridRead p cu (fun x=>gridRead q cv (fun y=>F x y s z)))
    MemLp R 2 μ ∧ VisitRMS.rms μ R≤H+Weight m cw*(B+Weight p cu*C):=by
  intro R
  let Z:=fun z=>D z-gridRead m cw (fun s=>F u v s z)
  let V:=fun s z=>F u v s z-gridRead p cu (fun x=>gridRead q cv (fun y=>F x y s z))
  let T:=fun z=>gridRead m cw (fun s=>V s z)
  have hT:=read cw V μ (B+Weight p cu*C)
    (fun j hj=>two_axis μ p q cu cv (fun x y z=>F x y (node m j) z) u v B C (hU j hj) (hV j hj))
  have he:R=Z+T:=by
    funext z
    change D z-gridRead m cw (fun s=>gridRead p cu (fun x=>gridRead q cv (fun y=>F x y s z))) =
      D z-gridRead m cw (fun s=>F u v s z)+gridRead m cw (fun s=>F u v s z-gridRead p cu (fun x=>gridRead q cv (fun y=>F x y s z)))
    rw [gridRead_sub];abel
  rw [he]
  exact ⟨hZ.1.add hT.1,(VisitRMS.rms_add_le μ hZ.1 hT.1).trans (add_le_add hZ.2 hT.2)⟩
end
end ColdStartV13.VisitGaussianTensorRMS
#print axioms ColdStartV13.VisitGaussianTensorRMS.three_axis

open Set Filter Finset MeasureTheory
open ColdStartV13.QuadratureTensor ColdStartV13.QuadratureFitTransfer
open ColdStartV13.Quadrature ColdStartV13.QuadratureError ColdStartV13.QuadratureTail
open ColdStartV13.VisitGaussianSliceEnvelope
namespace ColdStartV13.VisitGaussianSliceEnvelopeSlope
noncomputable section
variable {Ω:Type} [MeasurableSpace Ω]
theorem slope (μ:Measure Ω) [SFinite μ] (J:ℕ→ℝ→Ω→ℝ)
    (k p M:ℕ) (hp:0<p) (hM:M≤p+1) (hfreq:2*(k+4)≤M)
    (hc:∀n z,ContinuousOn (fun t=>J n t z) unit)
    (hd:∀n t,t∈unit→∀ z,HasDerivAt (fun v=>J n v z) (J (n+1) t z) t)
    (hFG:AEStronglyMeasurable (fun y:ℝ×Ω=>(J (k+4) y.1 y.2)^2+(J (k+4+1) y.1 y.2)^2) (unitLaw.prod μ))
    (A B:ℝ) (hf:∀t∈unit,MemLp (J (k+4) t) 2 μ ∧ (∫z,(J (k+4) t z)^2 ∂μ)≤A)
    (hg:∀t∈unit,MemLp (J (k+4+1) t) 2 μ ∧ (∫z,(J (k+4+1) t z)^2 ∂μ)≤B)
    {x:ℝ} (hx:x∈unit)
    (hm:AEStronglyMeasurable (fun z=>J 1 x z-QuadratureTensor.interpolateSlope p (fun t=>J 0 t z) x) μ):
    let D:=fun z=>J 1 x z-QuadratureTensor.interpolateSlope p (fun t=>J 0 t z) x
    let C:=(2+slopeNorm p)*(2/((M-1:ℕ):ℝ)^(k+1))
    MemLp D 2 μ ∧ (∫ z,(D z)^2 ∂μ)≤C^2*(2*A+B):=by
  intro D C
  let Z:=cap (J (k+4)) (J (k+4+1))
  have HC:0≤C:=by unfold C slopeNorm;positivity
  have hZ(z:Ω):0≤Z z:=cap_nonneg _ _ z
  have H:=energy μ (J (k+4)) (J (k+4+1)) hFG A B hf hg
  have he(z:Ω):(D z)^2≤C^2*Z z:=by
    let K:=Real.sqrt (Z z)
    let cert:SliceCertificate k (fun t=>J 0 t z) K:=by
      refine ⟨fun n t=>J n t z,rfl,fun n _=>hc n z,fun n _ t ht=>hd n t ht z,?_⟩
      intro t ht
      rw [Real.norm_eq_abs]
      apply Real.le_sqrt_of_sq_le
      simpa only [sq_abs,Z,cap] using pathwise (fun t=>J (k+4) t z) (fun t=>J (k+4+1) t z)
        (hc _ z) (hc _ z) (fun y hy=>hd _ y ⟨hy.1.le,hy.2.le⟩ z) ht
    have h:|D z|≤C*K:=by
      have e:=(interpolate_rates hp hM hfreq (Real.sqrt_nonneg _) cert hx).2
      rw [show cert.profiles 1 x=J 1 x z from rfl,Real.norm_eq_abs] at e
      change |D z|≤(2+slopeNorm p)*baseError M k K at e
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
end ColdStartV13.VisitGaussianSliceEnvelopeSlope
#print axioms ColdStartV13.VisitGaussianSliceEnvelopeSlope.slope

namespace ColdStartV13.VisitGaussianTensorRMS
open Set Finset MeasureTheory
open ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail ColdStartV13.Quadrature
open ColdStartV13.VisitCoefficients
noncomputable section

private theorem endpoint_range (p i:ℕ):0≤endpointFactor p i ∧ endpointFactor p i≤1:=by unfold endpointFactor;split <;> norm_num

theorem weight_bound {p:ℕ} (hp:0<p) (c:ℕ→ℝ) {b:ℝ} (hb:0≤b)
    (hc:∀j≤p,|c j|≤b):Weight p c≤8*(p:ℝ)*b:=by
  have hp':0<(p:ℝ):=by exact_mod_cast hp
  have hsmall:((p:ℝ)+1)≤2*p:=by have h:p≥1:=hp;exact_mod_cast (show p+1≤2*p by omega)
  have H(i:ℕ):|datumWeight p c i|≤4*b:=by
    unfold datumWeight
    apply (abs_sum_le_sum_abs _ _).trans
    calc _≤∑ j∈range (p+1), b*(2/(p:ℝ)):=by
           apply sum_le_sum;intro j hj
           obtain ⟨hj₀,hj₁⟩:=endpoint_range p j
           obtain ⟨hi₀,hi₁⟩:=endpoint_range p i
           have hd:|2*endpointFactor p j/(p:ℝ)|≤2/(p:ℝ):=by
             rw [abs_of_nonneg (by positivity)]
             exact div_le_div_of_nonneg_right (by linarith only [hj₁]) hp'.le
           have he:|endpointFactor p i * Real.cos ((j:ℝ)*angle p i)|≤1:=by
             rw [abs_mul,abs_of_nonneg hi₀]
             exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hi₀).trans (by simpa only [mul_one] using hi₁)
           rw [abs_mul,abs_mul]
           calc _≤ b*((2/(p:ℝ))*1):=mul_le_mul (hc j (Nat.le_of_lt_succ (mem_range.1 hj)))
                      (mul_le_mul hd he (abs_nonneg _) (by positivity)) (by positivity) hb
                _=_:=by ring
         _=((p:ℝ)+1)*(b*(2/(p:ℝ))):=by simp [nsmul_eq_mul]
         _≤(2*(p:ℝ))*(b*(2/(p:ℝ))):=mul_le_mul_of_nonneg_right hsmall (by positivity)
         _=4*b:=by field_simp;ring
  unfold Weight
  calc _≤ ∑ i∈range (p+1),4*b:=sum_le_sum (fun i _=>H i)
       _=((p:ℝ)+1)*(4*b):=by simp [nsmul_eq_mul]
       _≤8*(p:ℝ)*b:= (mul_le_mul_of_nonneg_right hsmall (mul_nonneg (by norm_num) hb)).trans_eq (by ring)

theorem value_weight {p:ℕ} (hp:0<p) {x:ℝ} (hx:x∈unit):Weight p (fun j=>mode j x)≤8*(p:ℝ):=by
  simpa only [mul_one] using weight_bound hp (fun j=>mode j x) (show (0:ℝ)≤1 by norm_num) (fun j _=>abs_mode_le_one j hx)

theorem slope_mid_weight {p:ℕ} (hp:0<p):Weight p (fun j=>modeSlope j (1/2))≤16*(p:ℝ)^2:=by
  have h:=weight_bound hp (fun j=>modeSlope j (1/2)) (show 0≤2*(p:ℝ) by positivity)
    (fun j hj=>(mid_slope j).trans (by gcongr))
  exact h.trans_eq (by ring)
end
end ColdStartV13.VisitGaussianTensorRMS
#print axioms ColdStartV13.VisitGaussianTensorRMS.value_weight
#print axioms ColdStartV13.VisitGaussianTensorRMS.slope_mid_weight

open Set Finset MeasureTheory
open ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail ColdStartV13.Quadrature
open ColdStartV13.VisitCoefficients
namespace ColdStartV13.VisitGaussianGridIntegral
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem read (n:ℕ) (f:ℝ→E) (w:ℝ→ℝ) (hw:Continuous w) (v:ℝ):
    (∫ x in (0:ℝ)..v,w x • interpolate n f x)=gridRead n (moments w v) f:=by
  let C:=fun j:ℕ=>(2*endpointFactor n j/(n:ℝ)) •
    (∑ i ∈ range (n+1),(endpointFactor n i*Real.cos ((j:ℝ)*angle n i)) • f (node n i))
  change (∫ x in (0:ℝ)..v,w x • (∑ j ∈ range (n+1),mode j x • C j))=
    ∑ j ∈ range (n+1),moments w v j • C j
  simp_rw [Finset.smul_sum,smul_smul]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_smul_const,moments]
  · intro j hj
    have hm:Continuous (mode j):=by
      change Continuous (fun x:ℝ=>(Polynomial.Chebyshev.T ℝ (j:ℤ)).eval (1-2*x))
      exact (Polynomial.continuous _).comp (show Continuous (fun x:ℝ=>1-2*x) by fun_prop)
    exact ((hw.mul hm).smul continuous_const).intervalIntegrable _ _

theorem row (n:ℕ) (f:ℝ→E) (w:ℝ→ℝ) (hw:Continuous w) (v:ℝ):
    (∫ x in (0:ℝ)..v,w x • interpolate n f x)=
      ∑ i:Fin (n+1),integ n w v i • f (node n i):=by
  rw [read n f w hw v,gridRead_eq]
  exact (Fin.sum_univ_eq_sum_range (fun i=>datumWeight n (moments w v) i • f (node n i)) (n+1)).symm
end
end ColdStartV13.VisitGaussianGridIntegral
#print axioms ColdStartV13.VisitGaussianGridIntegral.read
#print axioms ColdStartV13.VisitGaussianGridIntegral.row

