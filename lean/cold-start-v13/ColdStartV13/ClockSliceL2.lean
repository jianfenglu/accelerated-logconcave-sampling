import ColdStartV13.QuadratureTensor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The L² quotient derivative does not follow from an a priori bound
on the norm of a pointwise derivative. These lemmas isolate the actual
representative convergence needed to pass from raw profiles to a slice
certificate, and prove the exact coordinate √d scaling. -/
namespace ColdStartV13.ClockSliceL2
open Filter Set MeasureTheory InnerProductSpace Finset
open scoped Topology ENNReal
open ColdStartV13.QuadratureTensor
noncomputable section
variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem l2_norm_sq_toLp (f : Ω→E) (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem memLp_l2_convergence_from_dominated_difference {I : Type*}
    {l : Filter I} [l.IsCountablyGenerated] {f : I→Ω→E} {g : Ω→E}
    (hf : ∀ i,MemLp (f i) 2 μ) (hg : MemLp g 2 μ)
    (bound : Ω→ℝ) (hi : Integrable bound μ)
    (hb : ∀ᶠ i in l,∀ᵐ x ∂μ, ‖f i x-g x‖^2≤bound x)
    (hlim : ∀ᵐ x ∂μ,Tendsto (fun i=>f i x) l (𝓝 (g x))) :
    Tendsto (fun i=>(hf i).toLp (f i)) l (𝓝 (hg.toLp g)) := by
  let H := fun i x=>‖f i x-g x‖^2
  have hm : ∀ i,AEStronglyMeasurable (H i) μ :=
    fun i=>(((hf i).sub hg).aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hzero : ∀ᵐ x ∂μ,Tendsto (fun i=>H i x) l (𝓝 (0:ℝ)) := by
    filter_upwards [hlim] with x hx
    simpa only [H,sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] using
      ((hx.sub (tendsto_const_nhds : Tendsto (fun _ : I=>g x) l (𝓝 (g x)))).norm.pow 2)
  have hb' : ∀ᶠ i in l,∀ᵐ x ∂μ,‖H i x‖≤bound x := by
    filter_upwards [hb] with i hi
    filter_upwards [hi] with x hx
    simpa only [H,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖f i x-g x‖)] using hx
  have hd := tendsto_integral_filter_of_dominated_convergence (μ:=μ)
    (f:=fun _ : Ω=>(0:ℝ)) bound (Eventually.of_forall hm) hb' hi hzero
  have hSq (i : I) : ‖(hf i).toLp (f i)-hg.toLp g‖^2=∫ x,H i x ∂μ := by
    rw [← MemLp.toLp_sub,l2_norm_sq_toLp]
    rfl
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (Real.continuous_sqrt.tendsto (0:ℝ)).comp
    (show Tendsto (fun i=>∫ x,H i x ∂μ) l (𝓝 0) by simpa using hd)
  have he (i : I) : Real.sqrt (∫ x,H i x ∂μ)=dist ((hf i).toLp (f i)) (hg.toLp g) := by
    rw [← hSq,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _),dist_eq_norm]
  change Tendsto (fun i=>Real.sqrt (∫ x,H i x ∂μ)) l (𝓝 (Real.sqrt 0)) at ht
  rw [Real.sqrt_zero,funext he] at ht
  exact ht

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- Full two-sided derivative on an open time neighborhood, not the
weaker within-set derivative at an endpoint. -/
theorem toLp_hasDerivWithinAt_of_dominated_slope {f : ℝ→Ω→E} {f' : Ω→E} {t : ℝ} {s : Set ℝ}
    (hf : ∀ u,MemLp (f u) 2 μ) (hd : MemLp f' 2 μ) (b : Ω→ℝ)
    (hi : Integrable b μ)
    (hb : ∀ᶠ u in 𝓝[s \ {t}] t,∀ᵐ x ∂μ,‖slope (fun u=>f u x) t u-f' x‖^2≤b x)
    (hp : ∀ᵐ x ∂μ,HasDerivWithinAt (fun u=>f u x) (f' x) s t) :
    HasDerivWithinAt (fun u=>(hf u).toLp (f u)) (hd.toLp f') s t := by
  let v := fun u x=>slope (fun v=>f v x) t u
  have hv (u : ℝ) : MemLp (v u) 2 μ := by
    change MemLp (((u-t)⁻¹ : ℝ) • (f u - f t)) 2 μ
    exact ((hf u).sub (hf t)).const_smul ((u-t)⁻¹)
  have hvLp (u : ℝ) : (hv u).toLp (v u)=slope (fun s=>(hf s).toLp (f s)) t u := by
    apply Lp.ext
    rw [slope_def_module]
    filter_upwards [(hv u).coeFn_toLp,
      Lp.coeFn_smul ((u-t)⁻¹) ((hf u).toLp (f u)-(hf t).toLp (f t)),
      Lp.coeFn_sub ((hf u).toLp (f u)) ((hf t).toLp (f t)),
      (hf u).coeFn_toLp,(hf t).coeFn_toLp] with x hx hsm hsub hu ht
    rw [hx,hsm]
    change v u x = (u-t)⁻¹ • ((hf u).toLp (f u)-(hf t).toLp (f t)) x
    rw [hsub]
    change v u x = (u-t)⁻¹ • ((hf u).toLp (f u) x-(hf t).toLp (f t) x)
    rw [hu,ht]
    rfl
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have H := memLp_l2_convergence_from_dominated_difference hv hd b hi hb
    (by filter_upwards [hp] with x hx; exact hasDerivWithinAt_iff_tendsto_slope.mp hx)
  simpa only [hvLp] using H

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem toLp_hasDerivAt_of_dominated_slope {f : ℝ→Ω→E} {f' : Ω→E} {t : ℝ}
    (hf : ∀ u,MemLp (f u) 2 μ) (hd : MemLp f' 2 μ) (b : Ω→ℝ)
    (hi : Integrable b μ)
    (hb : ∀ᶠ u in 𝓝[≠] t,∀ᵐ x ∂μ,‖slope (fun u=>f u x) t u-f' x‖^2≤b x)
    (hp : ∀ᵐ x ∂μ,HasDerivAt (fun u=>f u x) (f' x) t) :
    HasDerivAt (fun u=>(hf u).toLp (f u)) (hd.toLp f') t := by
  have H := toLp_hasDerivWithinAt_of_dominated_slope (s:=Set.univ) hf hd b hi
    (by
      have he : (Set.univ : Set ℝ) \ {t} = ({t} : Set ℝ)ᶜ := by
        ext x
        simp
      rwa [he]) (hp.mono fun _ hx=>hx.hasDerivWithinAt)
  exact H.hasDerivAt Filter.univ_mem

section Coordinates
variable {I : Type} [Fintype I]
local notation "V" => EuclideanSpace ℝ I

theorem memLp_of_coordinate_memLp (f : Ω→V) (hf : AEStronglyMeasurable f μ)
    (hc : ∀ i,MemLp (fun x=>f x i) 2 μ) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm hf]
  simpa only [EuclideanSpace.real_norm_sq_eq] using
    integrable_finsetSum (univ : Finset I) (fun i _=>(hc i).integrable_sq)

theorem coordinate_L2_sqrt_card (f : Ω→V) (hf : AEStronglyMeasurable f μ)
    (hc : ∀ i,MemLp (fun x=>f x i) 2 μ) {B : ℝ} (hB : 0≤B)
    (h : ∀ i,(∫ x,(f x i)^2 ∂μ)≤B^2) :
    ‖(memLp_of_coordinate_memLp f hf hc).toLp f‖≤Real.sqrt (Fintype.card I:ℝ)*B := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB)]
  rw [l2_norm_sq_toLp,mul_pow,Real.sq_sqrt (by positivity)]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _=>(hc i).integrable_sq)]
  exact (sum_le_sum (fun i _=>h i)).trans_eq (by simp)

end Coordinates

omit [MeasurableSpace E] [BorelSpace E] in
/-- Conditional lifting of a whole tower. Raw regularity and a square
envelope for each profile and difference quotient are explicit. The
identified Banach derivative uses the same raw next representative. -/
def certificate_of_dominated_profiles {k : ℕ} (g : ℕ→ℝ→Ω→E)
    (hG : ∀ j t,MemLp (g j t) 2 μ)
    (hcont : ∀ j≤k+4,∀ t∈unit,
      ∀ᵐ x ∂μ,Tendsto (fun u=>g j u x) (𝓝[unit] t) (𝓝 (g j t x)))
    (hdom : ∀ j≤k+4,∀ t∈unit,∃ b : Ω→ℝ,Integrable b μ ∧
      ∀ᶠ u in 𝓝[unit] t,∀ᵐ x ∂μ,‖g j u x-g j t x‖^2≤b x)
    (hder : ∀ j<k+4,∀ t∈unit,∀ᵐ x ∂μ,HasDerivAt (fun u=>g j u x) (g (j+1) t x) t)
    (hslope : ∀ j<k+4,∀ t∈unit,∃ b : Ω→ℝ,Integrable b μ ∧
      ∀ᶠ u in 𝓝[≠] t,∀ᵐ x ∂μ,‖slope (fun u=>g j u x) t u-g (j+1) t x‖^2≤b x)
    {B : ℝ} (hB : ∀ t∈unit,‖(hG (k+4) t).toLp (g (k+4) t)‖≤B) :
    SliceCertificate k (fun t=>(hG 0 t).toLp (g 0 t)) B := by
  refine ⟨fun j t=>(hG j t).toLp (g j t),rfl,fun j hj t ht=>?_ ,
    fun j hj t ht=>?_,hB⟩
  · obtain ⟨b,hi,hb⟩ := hdom j hj t ht
    exact memLp_l2_convergence_from_dominated_difference (hG j) (hG j t) b hi hb (hcont j hj t ht)
  · obtain ⟨b,hi,hb⟩ := hslope j hj t ht
    exact toLp_hasDerivAt_of_dominated_slope (hG j) (hG (j+1) t) b hi hb (hder j hj t ht)

end
end ColdStartV13.ClockSliceL2
#print axioms ColdStartV13.ClockSliceL2.coordinate_L2_sqrt_card
#print axioms ColdStartV13.ClockSliceL2.toLp_hasDerivWithinAt_of_dominated_slope
#print axioms ColdStartV13.ClockSliceL2.toLp_hasDerivAt_of_dominated_slope
#print axioms ColdStartV13.ClockSliceL2.certificate_of_dominated_profiles
