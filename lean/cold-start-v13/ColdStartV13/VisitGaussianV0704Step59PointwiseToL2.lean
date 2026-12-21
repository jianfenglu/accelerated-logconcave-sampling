import ColdStartV13.VisitGaussianZeroMismatch
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

namespace ColdStartV13.VisitGaussianV0704Step59PointwiseToL2
open ColdStartV13.VisitGaussianInitialMismatch (rms mem_linear linear_error)
open MeasureTheory Finset
noncomputable section

/-- The creator recurrence is estimated pointwise before taking the
norm. This deliberately allows the grid anchor λ in [0,1] to vary
with the realized reference lookup; selecting one deterministic
anchor is unnecessary. The exact native coefficient vector remains
fixed as recorded by the original layout. -/
theorem price {Ω E I : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype I] (μ : Measure Ω) (c : I→ℝ)
    (f : I→Ω→E) (u g : Ω→E)
    (hf : ∀i,MemLp (f i) 2 μ) (hu : MemLp u 2 μ) (hg : AEStronglyMeasurable g μ)
    (hp : ∀ w,‖g w‖≤‖u w‖+∑ i,|c i| * ‖f i w‖) :
    MemLp g 2 μ ∧ rms μ g≤rms μ u+∑ i,|c i| * rms μ (f i) := by
  let F := fun i w=>‖f i w‖
  let U := fun w=>‖u w‖
  let v := fun w=>‖u w‖+∑ i,|c i| * ‖f i w‖
  have hF (i:I) : MemLp (F i) 2 μ := (hf i).norm
  have hU : MemLp U 2 μ := hu.norm
  have hEq (w : Ω) : v w=U w+∑ i,|c i| • F i w := rfl
  have hV : MemLp v 2 μ := mem_linear μ (fun i=>|c i|) F U v hF hU hEq
  have hG : MemLp g 2 μ := hV.mono' hg (ae_of_all _ hp)
  refine ⟨hG,(lpNorm_mono_real hV hp).trans ?_⟩
  have h := linear_error μ (fun i=>|c i|) F hF U v hU hV hEq
  have hUn : rms μ U=rms μ u := lpNorm_norm hu.aestronglyMeasurable _
  have hFn (i:I) : rms μ (F i)=rms μ (f i) := lpNorm_norm (hf i).aestronglyMeasurable _
  change rms μ v≤rms μ u+∑ i,|c i| * rms μ (f i)
  simpa only [abs_abs,hUn,hFn] using h
end
end ColdStartV13.VisitGaussianV0704Step59PointwiseToL2
#print axioms ColdStartV13.VisitGaussianV0704Step59PointwiseToL2.price
