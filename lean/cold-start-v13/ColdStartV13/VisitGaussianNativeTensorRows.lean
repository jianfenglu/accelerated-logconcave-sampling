import ColdStartV13.VisitGaussianTensorRMS
import ColdStartV13.VisitCoefficientGaussianPrimitive
open Set Finset MeasureTheory
open ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail ColdStartV13.Quadrature
open ColdStartV13.VisitCoefficients ColdStartV13.VisitGrid
namespace ColdStartV13.VisitGaussianNativeTensorRows
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem grid_fin (n:ℕ) (c:ℕ→ℝ) (f:ℝ→E):
    gridRead n c f=∑i:Fin (n+1),readRow n c i • f (node n i):=by
  rw [gridRead_eq]
  exact (Fin.sum_univ_eq_sum_range (fun i=>datumWeight n c i • f (node n i)) (n+1)).symm

omit [CompleteSpace E] in
theorem sample (p:ℕ) (F:ℝ→ℝ→ℝ→E) (a b c:ℕ→ℝ) :
    let m:ℕ:=2^p
    ∑j:Cube p,tensor p (readRow (m^2) a) (readRow m b) (readRow m c) j •
      F (node (m^2) j.1) (node m j.2.1) (node m j.2.2)=
      gridRead (m^2) a (fun u=>gridRead m b (fun v=>gridRead m c (fun z=>F u v z))) :=by
  intro m
  simp only [grid_fin,tensor,Cube,Fintype.sum_prod_type,Finset.smul_sum,smul_smul,mul_assoc]
  rfl

omit [CompleteSpace E] in
theorem permute (p q m:ℕ) (a b c:ℕ→ℝ) (F:ℝ→ℝ→ℝ→E):
    gridRead p a (fun u=>gridRead q b (fun v=>gridRead m c (fun z=>F u v z)))=
      gridRead m c (fun z=>gridRead p a (fun u=>gridRead q b (fun v=>F u v z))) :=by
  have e(u:ℝ):gridRead q b (fun v=>gridRead m c (fun z=>F u v z))=
      gridRead m c (fun z=>gridRead q b (fun v=>F u v z)):=gridRead_comm q m b c (F u)
  simp only [e]
  exact gridRead_comm p m a c (fun u z=>gridRead q b (fun v=>F u v z))

theorem horizontal (p:ℕ) (F:ℝ→ℝ→ℝ→E) (R u v z:ℝ):
    let m:ℕ:=2^p
    let T:=fun j:Cube p=>F (node (m^2) j.1) (node m j.2.1) (node m j.2.2)
    ∑j,dRow p R u v z j • T j=
      ∫x in (0:ℝ)..v,gradeWeight p R x • interpolateCube (m^2) m m F u x z:=by
  intro m T
  let a:=fun j=>mode j u
  let b:=moments (gradeWeight p R) v
  let c:=fun j=>mode j z
  change ∑j:Cube p,tensor p (readRow (m^2) a) (readRow m b) (readRow m c) j • T j=_
  rw [sample p F a b c]
  rw [gridRead_comm (m^2) m a b]
  rw [←VisitGaussianGridIntegral.read m _ _ (grade_cont p R) v]
  apply intervalIntegral.integral_congr
  intro x hx
  have e:=permute (m^2) m m a (fun j=>mode j x) c F
  exact congrArg (fun y:E=>gradeWeight p R x • y)
    ((gridRead_comm (m^2) m a (fun j=>mode j x)
      (fun u v=>gridRead m c (fun z=>F u v z))).symm.trans e)

theorem midpoint_slope (p:ℕ) (F:ℝ→ℝ→ℝ→E) (R u:ℝ):
    let m:ℕ:=2^p
    let T:=fun j:Cube p=>F (node (m^2) j.1) (node m j.2.1) (node m j.2.2)
    ∑j,zdRow p R u j • T j=
      ∫t in (0:ℝ)..u,∫x in (0:ℝ)..1,gradeWeight p R x •
        interpolateCubeSlopeZ (m^2) m m F t x (1/2):=by
  intro m T
  let a:=moments (fun (_:ℝ)=>(1:ℝ)) u
  let b:=moments (gradeWeight p R) 1
  let c:=fun j=>modeSlope j (1/2)
  change ∑j:Cube p,tensor p (readRow (m^2) a) (readRow m b) (readRow m c) j • T j=_
  rw [sample p F a b c]
  rw [←VisitGaussianGridIntegral.read (m^2) _ _ continuous_const u]
  simp only [one_smul]
  apply intervalIntegral.integral_congr
  intro t ht
  simp_rw [interpolate]
  rw [gridRead_comm (m^2) m (fun j=>mode j t) b]
  rw [←VisitGaussianGridIntegral.read m _ _ (grade_cont p R) 1]
  apply intervalIntegral.integral_congr
  intro x hx
  simp_rw [interpolate]
  have e:=permute (m^2) m m (fun j=>mode j t) (fun j=>mode j x) c F
  exact congrArg (fun y:E=>gradeWeight p R x • y)
    ((gridRead_comm (m^2) m (fun j=>mode j t) (fun j=>mode j x)
      (fun u v=>gridRead m c (fun z=>F u v z))).symm.trans e)

theorem spare (p:ℕ) (F:ℝ→ℝ→ℝ→E) (u:ℝ):
    let m:ℕ:=2^p
    let T:=fun j:Cube p=>F (node (m^2) j.1) (node m j.2.1) (node m j.2.2)
    ∑j,gRow p u j • T j=
      (∫t in (0:ℝ)..u,interpolateCube (m^2) m m F t 0 (1/2))-
      ∫t in (0:ℝ)..u,interpolateCube (m^2) m m F t 1 (1/2):=by
  intro m T
  have H (v:ℝ):
      ∑j:Cube p,tensor p (readRow (m^2) (moments (fun _=>1) u)) (readRow m (fun j=>mode j v))
        (readRow m (fun j=>mode j (1/2))) j • T j=(∫t in (0:ℝ)..u,interpolateCube (m^2) m m F t v (1/2)):=by
    rw [sample p F]
    rw [←VisitGaussianGridIntegral.read (m^2) _ _ continuous_const u]
    simp only [one_smul]
    apply intervalIntegral.integral_congr
    intro t ht
    exact permute (m^2) m m (fun j=>mode j t) (fun j=>mode j v) (fun j=>mode j (1/2)) F
  simp only [gRow,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
  exact congrArg₂ Sub.sub (H 0) (H 1)

theorem vertical (p:ℕ) (F:ℝ→ℝ→ℝ→E) (u z:ℝ):
    let m:ℕ:=2^p
    let T:=fun j:Cube p=>F (node (m^2) j.1) (node m j.2.1) (node m j.2.2)
    ∑j,zRow p u z j • T j=
      (∫x in (0:ℝ)..z,interpolateCube (m^2) m m F u 0 x)-
      ∫x in (0:ℝ)..(1/2),interpolateCube (m^2) m m F u 0 x :=by
  intro m T
  have H (v:ℝ):
      ∑j:Cube p,tensor p (readRow (m^2) (fun j=>mode j u)) (readRow m (fun j=>mode j 0))
        (readRow m (moments (fun _=>1) v)) j • T j=(∫t in (0:ℝ)..v,interpolateCube (m^2) m m F u 0 t):=by
    rw [sample p F,permute]
    rw [←VisitGaussianGridIntegral.read m _ _ continuous_const v]
    simp only [one_smul]
    rfl
  simp only [zRow,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
  exact congrArg₂ Sub.sub (H z) (H (1/2))
end
end ColdStartV13.VisitGaussianNativeTensorRows
#print axioms ColdStartV13.VisitGaussianNativeTensorRows.horizontal
#print axioms ColdStartV13.VisitGaussianNativeTensorRows.midpoint_slope
#print axioms ColdStartV13.VisitGaussianNativeTensorRows.spare
#print axioms ColdStartV13.VisitGaussianNativeTensorRows.vertical

open Set Finset MeasureTheory
open ColdStartV13.QuadratureTensor
namespace ColdStartV13.VisitGaussianLocalFitSchedule
noncomputable section

/-- Absorb the polynomial-size tensor and row prefactors using the
original dyadic precision. It is not an asymptotic fit claim. -/
theorem tail {m k s L B d:ℕ} (hm:2≤m) (hpow:k≤2*s) (hdepth:L≤2*(2*s-k))
    (hd:(d:ℝ)≤(2:ℝ)^L) {c C J:ℝ} (hc:0≤c) (hC:0≤C) (hJ:0≤J)
    (hconstant:c≤(2:ℝ)^L)
    (hamp:C≤c/((m-1:ℕ):ℝ)^s)
    (hjet:J≤((m-1:ℕ):ℝ)^k)
    (hscale:(2:ℝ)^(2*(B+3))≤((m-1:ℕ):ℝ)):
    C^2*((d:ℝ)*J)≤((2:ℝ)^L)⁻¹^B:=by
  let b:ℝ:=((m-1:ℕ):ℝ)
  let j:ℕ:=2*s-k
  have hb:1≤b:=by dsimp only [b];exact_mod_cast (show 1≤m-1 by omega)
  have hb':0<b:=zero_lt_one.trans_le hb
  have he:k+j=2*s:=by dsimp only [j];omega
  have H:C^2*((d:ℝ)*J)≤c^2*(d:ℝ)/b^j:=by
    calc _≤(c/b^s)^2*((d:ℝ)*b^k):=
           mul_le_mul (pow_le_pow_left₀ hC hamp 2) (mul_le_mul_of_nonneg_left hjet (by positivity))
             (mul_nonneg (by positivity) hJ) (by positivity)
         _=c^2*(d:ℝ)/b^j:=by
           rw [div_pow,←pow_mul,show s*2=k+j by omega,pow_add]
           field_simp
  have hs:((2:ℝ)^L)^(B+3)≤b^j:=by
    calc _=(2:ℝ)^(L*(B+3)):=(pow_mul _ _ _).symm
         _≤(2:ℝ)^((2*j)*(B+3)):=pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hdepth)
         _=((2:ℝ)^(2*(B+3)))^j:=by rw [←pow_mul];congr 1;ring
         _≤b^j:=pow_le_pow_left₀ (by positivity) hscale _
  apply H.trans
  rw [inv_pow,←one_div]
  apply (div_le_div_iff₀ (pow_pos hb' _) (by positivity)).2
  calc (c^2*(d:ℝ))*((2:ℝ)^L)^B≤((((2:ℝ)^L)^2)*(2:ℝ)^L)*((2:ℝ)^L)^B:=by gcongr
       _=((2:ℝ)^L)^(B+3):=by rw [pow_add];ring
       _≤1*b^j:=by simpa using hs

theorem clocks {m k:ℕ} (hm:2≤m) (hk:4≤k):
    let b:=((m-1:ℕ):ℝ)
    let eU:=(1+valueNorm (m^2))*(2/b^(k+1))
    let eV:=(1+valueNorm m)*(2/b^(k+1))
    let eθ:=(2+slopeNorm m)*(2/b^(k+1))
    (8*(m:ℝ))*(eU+(8*(m:ℝ)^2)*eV)+eV≤22000/b^(k-4) ∧
    (16*(m:ℝ)^2)*(eU+(8*(m:ℝ)^2)*eV)+eθ≤22000/b^(k-4):=by
  intro b eU eV eθ
  have hb:1≤b:=by dsimp only [b];exact_mod_cast (show 1≤m-1 by omega)
  have hb':0<b:=zero_lt_one.trans_le hb
  have hm':(m:ℝ)≤2*b:=by
    have h:(2:ℝ)≤m:=by exact_mod_cast hm
    dsimp only [b];rw [Nat.cast_sub (by omega),Nat.cast_one];linarith
  have hu:1+2*(m:ℝ)^2≤9*b^2:=by
    have h:=pow_le_pow_left₀ (show 0≤(m:ℝ) by positivity) hm' 2
    nlinarith only [h,one_le_pow₀ hb (n:=2)]
  have hv:1+2*(m:ℝ)≤5*b:=by linarith only [hm',hb]
  have hθ:2+4*(m:ℝ)^3≤34*b^3:=by
    have h:=pow_le_pow_left₀ (show 0≤(m:ℝ) by positivity) hm' 3
    nlinarith only [h,one_le_pow₀ hb (n:=3)]
  let N:=b^(k+1)
  have hN:0<N:=by dsimp [N];positivity
  have hU:eU≤18*b^2/N:=by
    dsimp only [eU,valueNorm]
    rw [Nat.cast_pow]
    calc _≤(9*b^2)*(2/b^(k+1)):=by gcongr
         _=_:=by ring
  have hV:eV≤10*b/N:=by
    dsimp only [eV,valueNorm,N]
    calc _≤(5*b)*(2/b^(k+1)):=by gcongr
         _=_:=by ring
  have hθ':eθ≤68*b^3/N:=by
    dsimp only [eθ,slopeNorm,N]
    calc _≤(34*b^3)*(2/b^(k+1)):=by gcongr
         _=_:=by ring
  have hW:(8*(m:ℝ)^2)≤32*b^2:=by
    have h:=pow_le_pow_left₀ (show 0≤(m:ℝ) by positivity) hm' 2
    nlinarith only [h]
  have hW':(16*(m:ℝ)^2)≤64*b^2:=by linarith
  have hD:eU+(8*(m:ℝ)^2)*eV≤338*b^3/N:=by
    have hVn:0≤eV:=by dsimp only [eV,valueNorm];positivity
    calc _≤18*b^2/N+(32*b^2)*(10*b/N):=add_le_add hU (mul_le_mul hW hV hVn (by positivity))
         _=(18*b^2+320*b^3)/N:=by ring
         _≤_:=div_le_div_of_nonneg_right (by have hh:b^2≤b^3:=pow_le_pow_right₀ hb (by decide);linarith only [hh]) hN.le
  have hcN:22000*b^5/N=22000/b^(k-4):=by
    dsimp only [N];rw [show k+1=(k-4)+5 by omega,pow_add];field_simp
  have he:eV≤eθ:=by
    dsimp [eV,eθ,valueNorm,slopeNorm,N]
    have hm₀:1≤(m:ℝ):=by exact_mod_cast (show 1≤m by omega)
    have h:=pow_le_pow_right₀ hm₀ (show 1≤(3:ℕ) by decide)
    rw [pow_one] at h
    exact mul_le_mul_of_nonneg_right (by linarith only [h,hm₀]) (by positivity)
  have hUV:0≤eU+(8*(m:ℝ)^2)*eV:=by dsimp only [eU,eV,valueNorm];positivity
  have eq:(8*(m:ℝ))≤16*(m:ℝ)^2:=by
    have S:(m:ℝ)≤(m:ℝ)^2:=by
      simpa only [pow_one] using pow_le_pow_right₀ (by exact_mod_cast (show 1≤m by omega)) (show 1≤(2:ℕ) by decide)
    nlinarith only [S,show 0≤(m:ℝ) by positivity]
  have main:(16*(m:ℝ)^2)*(eU+(8*(m:ℝ)^2)*eV)+eθ≤22000/b^(k-4):=by
    calc _≤(64*b^2)*(338*b^3/N)+68*b^3/N:=by gcongr
         _=(21632*b^5+68*b^3)/N:=by ring
         _≤22000*b^5/N:=by
           exact div_le_div_of_nonneg_right (by
             have hh:b^3≤b^5:=pow_le_pow_right₀ hb (by decide)
             linarith only [hh,pow_nonneg hb'.le 5]) hN.le
         _=_:=hcN
  exact ⟨(add_le_add (mul_le_mul_of_nonneg_right eq hUV) he).trans main, main⟩
end
end ColdStartV13.VisitGaussianLocalFitSchedule
#print axioms ColdStartV13.VisitGaussianLocalFitSchedule.tail
#print axioms ColdStartV13.VisitGaussianLocalFitSchedule.clocks

open Set Filter MeasureTheory
open scoped Topology
open ColdStartV13.QuadratureTensor ColdStartV13.VisitCoefficientGaussianPrimitive
namespace ColdStartV13.VisitGaussianIntegratedError
noncomputable section
variable {Ω E:Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

/- Integrating a weighted pure-slice error keeps its Gaussian L² scale.
No uniform supremum over individual Gaussian paths is needed. -/
theorem weighted (μ:Measure Ω) [SFinite μ] (V:ℝ→Ω→E) (w:ℝ→ℝ) (wcap B:ℝ)
    (hB:0≤B) (hwcap:0≤wcap) (hw:ContinuousOn w unit) (hwB:∀t∈unit,|w t|≤wcap)
    (hV:∀t∈unit,MemLp (V t) 2 μ ∧ VisitRMS.rms μ (V t)≤B)
    (hVc:∀z,ContinuousOn (fun v=>V v z) unit) (hVm:∀v∈unit,Measurable (V v))
    (u:ℝ) (hu:u∈unit):
    let P:=fun z=>∫t in (0:ℝ)..u,w t • V t z
    MemLp P 2 μ ∧ VisitRMS.rms μ P≤u*(wcap*B):=by
  intro P
  let T:=fun s:ℝ=>(clip s:ℝ)
  have hT:Continuous T:=continuous_subtype_val.comp (continuous_projIcc (h:=show (0:ℝ)≤1 by norm_num))
  have hTI(t):T t∈unit:=(clip t).property
  have hTE(t)(ht:t∈unit):T t=t:=by simp [T,clip,projIcc_of_mem zero_le_one ht]
  let F:=fun t z=>w (T t) • V (T t) z
  let Q:=fun s z=>∫t in (0:ℝ)..s,F t z
  have hF(z:Ω):Continuous (fun t=>F t z):=(hw.comp_continuous hT hTI).smul ((hVc z).comp_continuous hT hTI)
  have hM(t:ℝ):Measurable (F t):=(hVm _ (hTI t)).const_smul _
  have hJoint:Measurable (Function.uncurry F):=measurable_uncurry_of_continuous_of_measurable hF hM
  have hQ(t)(ht:t∈unit):Measurable (Q t):=by
    have h:=hJoint.stronglyMeasurable.integral_prod_left' (μ:=volume.restrict (Ioc (0:ℝ) t))
    change Measurable (fun z=>∫x in (0:ℝ)..t,F x z)
    rw [show (fun z=>∫x in (0:ℝ)..t,F x z)=(fun z=>∫x,F x z ∂(volume.restrict (Ioc 0 t))) from
       funext (fun _=>intervalIntegral.integral_of_le ht.1)]
    exact h.measurable
  have dQ(t)(_ht:t∈unit)(z):HasDerivAt (fun s=>Q s z) (F t z) t:=by
    exact intervalIntegral.integral_hasDerivAt_right ((hF z).intervalIntegrable _ _)
      ((hF z).stronglyMeasurable.stronglyMeasurableAtFilter) (hF z).continuousAt
  have H(t)(ht:t∈unit):MemLp (F t) 2 μ ∧ ColdStartV13.VisitGaussianInitialMismatch.rms μ (F t)≤wcap*B:=by
    have h:=hV (T t) (hTI t)
    refine ⟨h.1.const_smul _,?_⟩
    change VisitRMS.rms μ (w (T t) • V (T t))≤_
    rw [VisitRMS.rms_smul]
    exact mul_le_mul (hwB _ (hTI t)) h.2 (VisitRMS.rms_nonneg _ _) hwcap
  have H₀:=VisitCoefficientGaussianPrimitive.actual μ Q F (wcap*B) (mul_nonneg hwcap hB) (by simp [Q])
    dQ (fun z=>(hF z).continuousOn) (fun t _=>hM t) hQ H u hu
  have he:P=Q u:=by
    funext z
    apply intervalIntegral.integral_congr
    intro t ht
    have ht':t∈unit:=by rw [uIcc_of_le hu.1] at ht;exact Icc_subset_Icc_right hu.2 ht
    simp only [F,hTE t ht']
  rw [he]
  exact H₀
end
end ColdStartV13.VisitGaussianIntegratedError
#print axioms ColdStartV13.VisitGaussianIntegratedError.weighted

