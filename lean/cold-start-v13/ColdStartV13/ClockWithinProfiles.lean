import ColdStartV13.ClockSliceL2
import Mathlib.Analysis.Calculus.MeanValue

/-! The compact-interval MVT turns a common L² profile envelope into
the exact dominated difference quotients, with no endpoint extrapolation. -/
namespace ColdStartV13.ClockWithinProfiles
open MeasureTheory Set Filter Finset
open scoped Topology
open ColdStartV13.QuadratureTensor ColdStartV13.ClockSliceL2
noncomputable section
variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

structure WithinSliceCertificate (k : ℕ) (f : ℝ→E) (B : ℝ) where
  profiles : ℕ→ℝ→E
  value_eq : profiles 0=f
  continuous : ∀ j≤k+4,ContinuousOn (profiles j) unit
  derive : ∀ j<k+4,∀ t∈unit,HasDerivWithinAt (profiles j) (profiles (j+1) t) unit t
  top_bound : ∀ t∈unit,‖profiles (k+4) t‖≤B

omit [CompleteSpace E] [MeasurableSpace Ω] in
theorem slope_difference_bound {g : ℕ→ℝ→Ω→E} {j : ℕ} {u t : ℝ} {x : Ω}
    (ht : t∈unit) (hu : u∈unit) (hUT : u≠t) (A : ℝ)
    (hD : ∀ v∈unit,HasDerivWithinAt (fun w=>g j w x) (g (j+1) v x) unit v)
    (hA : ∀ v∈unit,‖g (j+1) v x‖≤A) :
    ‖slope (fun w=>g j w x) t u-g (j+1) t x‖≤2*A := by
  have hM := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hD hA ht hu
  have hinv : 0<‖u-t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hUT)
  have H : ‖slope (fun w=>g j w x) t u‖≤A := by
    rw [slope_def_module,norm_smul,norm_inv]
    exact (mul_le_mul_of_nonneg_left hM (inv_nonneg.mpr hinv.le)).trans_eq
      (by rw [mul_left_comm,inv_mul_cancel₀ hinv.ne',mul_one])
  exact (norm_sub_le _ _).trans ((add_le_add H (hA t ht)).trans_eq (by ring))

set_option maxHeartbeats 750000 in
/-- Raw derivative profiles on the exact unit interval and its
uniform L² envelopes produce a matched quotient-valued certificate.
The two-sided derivative is not silently assumed at the endpoints. -/
def withinCertificate_of_profile_envelopes {k : ℕ} (g : ℕ→ℝ→Ω→E)
    (hG : ∀ j t,MemLp (g j t) 2 μ)
    (hCont : ∀ j≤k+4,∀ x,ContinuousOn (fun t=>g j t x) unit)
    (hDer : ∀ j<k+4,∀ t∈unit,∀ x,
      HasDerivWithinAt (fun u=>g j u x) (g (j+1) t x) unit t)
    (hEnv : ∀ j≤k+4,∃ A : Ω→ℝ,MemLp A 2 μ ∧
      ∀ t∈unit,∀ x,‖g j t x‖≤A x)
    {B : ℝ} (hB : ∀ t∈unit,‖(hG (k+4) t).toLp (g (k+4) t)‖≤B) :
    WithinSliceCertificate k (fun t=>(hG 0 t).toLp (g 0 t)) B := by
  refine ⟨fun j t=>(hG j t).toLp (g j t),rfl,fun j hj t ht=>?_,fun j hj t ht=>?_,hB⟩
  · obtain ⟨A,hA,hA'⟩ := hEnv j hj
    let b := fun x=>((2:ℝ)*A x)^2
    have hi : Integrable b μ := (hA.const_mul 2).integrable_sq
    have hb : ∀ᶠ u in 𝓝[unit] t,∀ᵐ x ∂μ,‖g j u x-g j t x‖^2≤b x := by
      refine eventually_mem_nhdsWithin.mono (fun u hu=>ae_of_all _ (fun x=>?_))
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans ((add_le_add (hA' u hu x) (hA' t ht x)).trans_eq (by ring))) 2
    exact memLp_l2_convergence_from_dominated_difference (hG j) (hG j t) b hi hb
      (ae_of_all _ (fun x=>hCont j hj x t ht))
  · obtain ⟨A,hA,hA'⟩ := hEnv (j+1) (by omega)
    let b := fun x=>((2:ℝ)*A x)^2
    have hi : Integrable b μ := (hA.const_mul 2).integrable_sq
    have hb : ∀ᶠ u in 𝓝[unit \ {t}] t,∀ᵐ x ∂μ,
        ‖slope (fun u=>g j u x) t u-g (j+1) t x‖^2≤b x := by
      refine eventually_mem_nhdsWithin.mono (fun u hu=>ae_of_all _ (fun x=>?_))
      exact pow_le_pow_left₀ (norm_nonneg _)
        (slope_difference_bound ht hu.1 (fun he=>hu.2 (by simpa only [mem_singleton_iff] using he))
          (A x) (fun v hv=>hDer j hj v hv x) (fun v hv=>hA' v hv x)) 2
    exact toLp_hasDerivWithinAt_of_dominated_slope (hG j) (hG (j+1) t) b hi hb
      (ae_of_all _ (hDer j hj t ht))

end
end ColdStartV13.ClockWithinProfiles
#print axioms ColdStartV13.ClockWithinProfiles.withinCertificate_of_profile_envelopes
