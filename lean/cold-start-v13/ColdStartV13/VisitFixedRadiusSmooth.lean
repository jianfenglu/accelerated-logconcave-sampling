import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace ColdStartV13.VisitFixedRadiusSmooth
open Set
open scoped ContDiff
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem at_radius (f:ℝ→E→E)
    (hf:ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)))
    {r:ℝ} (hr:0<r):ContDiff ℝ 1 (f r):=by
  have hX:ContDiff ℝ 1 (fun x:E=>(r,x)):=contDiff_const.prodMk contDiff_id
  have he:ContDiffOn ℝ 1 (fun x:E=>f r x) univ:=
    hf.comp hX.contDiffOn (fun x _=>⟨hr,mem_univ x⟩)
  exact contDiffOn_univ.mp he
end ColdStartV13.VisitFixedRadiusSmooth
#print axioms ColdStartV13.VisitFixedRadiusSmooth.at_radius
