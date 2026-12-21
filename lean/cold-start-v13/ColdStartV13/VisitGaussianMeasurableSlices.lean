import ColdStartV13.VisitGaussianTensorRMS
import ColdStartV13.VisitCoefficientGaussianPrimitive
import ColdStartV13.VisitGaussianPhysicalStencilRegularity
open Set Filter Finset MeasureTheory
open scoped Topology
open ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail ColdStartV13.Quadrature
open ColdStartV13.VisitGaussianSliceEnvelope ColdStartV13.VisitCoefficientGaussianPrimitive
namespace ColdStartV13.VisitGaussianMeasurableSlices
noncomputable section
variable {Ω:Type} [MeasurableSpace Ω]

/- Joint measurability of the genuine jet on the compact time slab. The
physical orbit need only be measurable in the original Gaussian seed. -/
theorem joint (μ:Measure Ω) [SFinite μ] (J:ℕ→ℝ→Ω→ℝ)
    (hc:∀n z,ContinuousOn (fun t=>J n t z) unit)
    (hm:∀n t,t∈unit→Measurable (J n t)) (k l:ℕ):
    AEStronglyMeasurable (fun y:ℝ×Ω=>(J k y.1 y.2)^2+(J l y.1 y.2)^2) (unitLaw.prod μ):=by
  let T:=fun t:ℝ=>(clip t:ℝ)
  have hT(t):T t∈unit:=(clip t).property
  have ht:Continuous T:=continuous_subtype_val.comp (continuous_projIcc (h:=show (0:ℝ)≤1 by norm_num))
  have hTe(t)(hs:t∈unit):T t=t:=by simp [T,clip,projIcc_of_mem zero_le_one hs]
  have hM(n):Measurable (fun y:ℝ×Ω=>J n (T y.1) y.2):=
    measurable_uncurry_of_continuous_of_measurable (fun z=>(hc n z).comp_continuous ht hT) (fun t=>hm n (T t) (hT t))
  have hf:Measurable (fun y:ℝ×Ω=>(J k (T y.1) y.2)^2+(J l (T y.1) y.2)^2):=(hM k).pow_const 2 |>.add ((hM l).pow_const 2)
  apply hf.aestronglyMeasurable.congr
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=unitLaw) (ν:=μ)).ae ae_unit] with p hp
  simp only [hTe _ hp]

theorem grid_error (J:ℕ→ℝ→Ω→ℝ) (hm:∀n t,t∈unit→Measurable (J n t)) (n p:ℕ) (c:ℕ→ℝ) (t:ℝ) (ht:t∈unit):
    Measurable (fun z=>J n t z-gridRead p c (fun v=>J 0 v z)):=by
  exact (hm n t ht).sub (VisitGaussianDCTErrorRegularity.gridM p c (J 0) (fun v hv=>hm 0 v hv))

theorem prices (μ:Measure Ω) [SFinite μ] (J:ℕ→ℝ→Ω→ℝ)
    (k p M:ℕ) (hp:0<p) (hM:M≤p+1) (hfreq:2*(k+4)≤M)
    (hc:∀n z,ContinuousOn (fun t=>J n t z) unit)
    (hd:∀n t,t∈unit→∀z,HasDerivAt (fun s=>J n s z) (J (n+1) t z) t)
    (hm:∀n t,t∈unit→Measurable (J n t))
    (A B:ℝ)
    (hA:∀t∈unit,MemLp (J (k+4) t) 2 μ ∧ (∫z,(J (k+4) t z)^2 ∂μ)≤A)
    (hB:∀t∈unit,MemLp (J (k+5) t) 2 μ ∧ (∫z,(J (k+5) t z)^2 ∂μ)≤B)
    (t:ℝ) (ht:t∈unit):
    let D:=fun z=>J 0 t z-interpolate p (fun s=>J 0 s z) t
    let S:=fun z=>J 1 t z-interpolateSlope p (fun s=>J 0 s z) t
    let C:=(1+valueNorm p)*(2/((M-1:ℕ):ℝ)^(k+1))
    let P:=(2+slopeNorm p)*(2/((M-1:ℕ):ℝ)^(k+1))
    (MemLp D 2 μ ∧ (∫z,(D z)^2 ∂μ)≤C^2*(2*A+B)) ∧
      MemLp S 2 μ ∧ (∫z,(S z)^2 ∂μ)≤P^2*(2*A+B):=by
  intro D S C P
  have e:k+4+1=k+5:=by omega
  have hB':∀t∈unit,MemLp (J (k+4+1) t) 2 μ ∧ (∫z,(J (k+4+1) t z)^2 ∂μ)≤B:=by simpa only [e] using hB
  have hME:AEStronglyMeasurable D μ:=(grid_error J hm 0 p (fun j=>mode j t) t ht).aestronglyMeasurable
  have hSE:AEStronglyMeasurable S μ:=(grid_error J hm 1 p (fun j=>modeSlope j t) t ht).aestronglyMeasurable
  have hV:=VisitGaussianSliceEnvelope.interpolate (Ω:=Ω) μ J k p M hp hM hfreq hc hd
    (joint μ J hc hm (k+4) (k+4+1)) A B hA hB' (x:=t) ht hME
  have hS:=VisitGaussianSliceEnvelopeSlope.slope (Ω:=Ω) μ J k p M hp hM hfreq hc hd
    (joint μ J hc hm (k+4) (k+4+1)) A B hA hB' (x:=t) ht hSE
  exact ⟨hV,hS⟩
end
end ColdStartV13.VisitGaussianMeasurableSlices
#print axioms ColdStartV13.VisitGaussianMeasurableSlices.prices

