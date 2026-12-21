import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectCurvatureYoung

/-! An integrated real scalar absorption for the literal Hessian Young
comparison: unlike a signed-after-average estimate, it controls the integral
of the absolute value, and therefore feeds the native pre-bracket contraction. -/
namespace ColdStartV13.V0808DirectYoungL1
open MeasureTheory
open scoped ENNReal
noncomputable section

theorem scalar {A : Type*} [MeasurableSpace A] (μ : Measure A) (f g h : A→ℝ)
    (K R T P : ℝ) (hK : 0≤K) (hR : 0≤R) (hT : 0≤T) (hP : 0≤P)
    (hf : AEStronglyMeasurable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (hdom : ∀ᵐ x ∂μ,2*|f x|≤K*(g x+h x))
    (h1 : (∫ x,g x ∂μ)≤32*R) (h2 : (∫ x,h x ∂μ)≤P*T) :
    Integrable f μ ∧ (∫ x,|f x| ∂μ)≤max P 32*K*(T+R) := by
  let F := fun x=>(K/2)*(g x+h x)
  have hFi : Integrable F μ := (hg.add hh).const_mul _
  have hp : ∀ᵐ x ∂μ,|f x|≤F x := by
    filter_upwards [hdom] with x hx
    change |f x|≤K/2*(g x+h x)
    linarith only [hx]
  have hI : Integrable f μ := hFi.mono' hf (by simpa only [Real.norm_eq_abs] using hp)
  refine ⟨hI,(integral_mono_ae hI.abs hFi hp).trans ?_⟩
  have hge : 0≤max P 32 := hP.trans (le_max_left _ _)
  calc
    (∫ x,F x ∂μ) = K/2*((∫ x,g x ∂μ)+(∫ x,h x ∂μ)) := by
      rw [show (∫ x,F x ∂μ)=K/2*(∫ x,g x+h x ∂μ) from integral_const_mul _ _,integral_add hg hh]
    _ ≤ K/2*(max P 32*R+max P 32*T) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hR))
        (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hT))) (by positivity)
    _ = K/2*(max P 32*(T+R)) := by ring
    _ ≤ K*(max P 32*(T+R)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hK]) (mul_nonneg hge (add_nonneg hT hR))
    _ = _ := by ring

end
end ColdStartV13.V0808DirectYoungL1
#assert_standard_axioms ColdStartV13.V0808DirectYoungL1.scalar
#print axioms ColdStartV13.V0808DirectYoungL1.scalar
