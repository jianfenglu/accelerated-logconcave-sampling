import ColdStartV13.RelativeDeBruijn
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ColdStartV13.VisitTerminalBetaEntropyDCT
open Real Filter MeasureTheory InformationTheory
open ColdStartV13.RelativeDeBruijn
open scoped Topology
noncomputable section

theorem tangent {k : ℝ→ℝ} {b r g : ℝ} (hk : HasDerivAt k r b)
    (hp : 0<k b) :
    HasDerivAt (fun t=>k t*(log (k t)-log g)-k t+g)
      (r*(log (k b)-log g)) b := by
  have h := ((hk.mul ((hk.log hp.ne').sub_const (log g))).sub hk).add_const g
  convert h using 1
  rw [show k b*(r/k b)=r by rw [mul_comm (k b),div_mul_cancel₀ _ hp.ne'],add_sub_cancel_right]

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- Differentiation of the true relative entropy against a stationary
reference, with no heat-flow hypothesis on the moving density. This
receives the actual Gaussian density derivative and its uniform local
Gaussian-times-polynomial KL tangent; integration by parts remains
a distinct equation on the same moving observation. -/
theorem actual (μ : Measure E) [μ.IsAddHaarMeasure]
    (f f' : ℝ→E→ℝ) (g : E→ℝ)
    (hg : Continuous g) (hgp : ∀x,0<g x) (hgI : Integrable g μ)
    {b : ℝ} {D : Set ℝ} (hD : D∈𝓝 b)
    (hf : ∀t∈D,Continuous (f t)) (hp : ∀t∈D,∀ x,0<f t x)
    (hfI : ∀t∈D,Integrable (f t) μ)
    (h0 : Integrable (entropyDensity (f b) g) μ)
    (hm : Measurable (f' b)) (B : E→ℝ) (hB : Integrable B μ)
    (hDer : ∀ x t,t∈D → HasDerivAt (fun u=>f u x) (f' t x) t)
    (hBound : ∀ᵐ x ∂μ,∀t∈D,‖f' t x*(log (f t x)-log (g x))‖≤B x) :
    HasDerivAt (fun t=>(klDiv (densityLaw μ (f t)) (densityLaw μ g)).toReal)
      (∫ x,f' b x*(log (f b x)-log (g x)) ∂μ) b := by
  let F := fun t=>entropyDensity (f t) g
  let R := fun t x=>f' t x*(log (f t x)-log (g x))
  have hM : ∀ᶠ t in 𝓝 b,AEStronglyMeasurable (F t) μ := by
    filter_upwards [hD] with t ht
    exact (((hf t ht).measurable.mul ((hf t ht).measurable.log.sub hg.measurable.log)).sub
      (hf t ht).measurable |>.add hg.measurable).aestronglyMeasurable
  have hMb : AEStronglyMeasurable (R b) μ :=
    (hm.mul ((hf b (mem_of_mem_nhds hD)).measurable.log.sub hg.measurable.log)).aestronglyMeasurable
  have hRate : ∀ᵐ x ∂μ,∀ t∈D,HasDerivAt (fun u=>F u x) (R t x) t :=
    ae_of_all _ (fun x t ht=>tangent (hDer x t ht) (hp t ht x))
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ) (F:=F) (F':=R) hD hM h0 hMb hBound hB hRate).2
  apply H.congr_of_eventuallyEq
  filter_upwards [hD] with t ht
  exact klDiv_densityLaw μ (f t) g (hf t ht) hg (hp t ht) hgp (hfI t ht) hgI

end
end ColdStartV13.VisitTerminalBetaEntropyDCT
#print axioms ColdStartV13.VisitTerminalBetaEntropyDCT.actual
