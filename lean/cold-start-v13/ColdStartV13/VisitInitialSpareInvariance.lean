import ColdStartV13.VisitInitialArrayMarkPrices
import ColdStartV13.VisitGainNativeSpare
import ColdStartV13.VisitPathRelativePre
namespace ColdStartV13.VisitInitialSpareInvariance
open Set Filter MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitLiteralTimeVelocity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitSpareTranslation ColdStartV13.VisitInitialReferencePDE
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitChartDivergence ColdStartV13.VisitJointPairAdjoint
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
noncomputable section
set_option maxHeartbeats 850000
theorem chart_shift {p d n : ℕ} {q L : ℝ} (F : Frame p q L (Space d)) (hp : 1≤p)
    (R : Space d→L[ℝ]ArraySpace n d) (j : Fin n) (hR : ∀v,R.adjoint (atom j v).2=0)
    (t : ℝ) (z : State d n) (v : Space d) :
    chartT F hp R (t,z+atom j v)=chartT F hp R (t,z)+atom j v := by
  rw [VisitInitialArrayMarkPrices.chart_displacement,VisitInitialArrayMarkPrices.chart_displacement]
  have eq : VisitInitialArrayMarkPrices.proj R (z+atom j v)=VisitInitialArrayMarkPrices.proj R z := by
    change (z.1+0,R.adjoint (z.2+(atom j v).2))=_
    rw [map_add,hR,add_zero,add_zero]; rfl
  have hx : VisitInitialArrayMarkPrices.mark F hp R t false (z+atom j v)=VisitInitialArrayMarkPrices.mark F hp R t false z :=
    congrArg (fun x=>VisitInitialArrayMarkPrices.inj R (VisitInitialTrueMarkPrices.term F hp t false x)) eq
  rw [hx]; abel
theorem speed_shift {p d n : ℕ} {q L : ℝ} (F : Frame p q L (Space d)) (hp : 1≤p)
    (hF : ∀i,ContDiff ℝ 3 (F.force (rootRadius p i)))
    (R : Space d→L[ℝ]ArraySpace n d) (j : Fin n) (hR : ∀v,R.adjoint (atom j v).2=0)
    (t : ℝ) (z : State d n) (v : Space d) :
    vel (chartT F hp R) t (z+atom j v)=vel (chartT F hp R) t z := by
  rw [chart_velocity F hp hF,chart_velocity F hp hF]
  change (0,-R (fitted F hp t (z.1+0) (R.adjoint (z.2+(atom j v).2))))=_
  rw [map_add,hR,add_zero,add_zero]
theorem ref_shift {d n : ℕ} (F : Space d→ℝ) (R : Space d→L[ℝ]ArraySpace n d) (j : Fin n)
    (hR : ∀v,R.adjoint (atom j v).2=0) (t : ℝ) (z : State d n) (v : Space d) :
    initVel F R t (z+atom j v)=initVel F R t z := by
  have hx : center R t (z+atom j v)=center R t z := by
    change z.1+0+t • R.adjoint (z.2+(atom j v).2)=_
    rw [map_add,hR,add_zero,add_zero]; rfl
  unfold initVel arrayVel; rw [hx]
theorem derivative_zero {d n : ℕ} (f : State d n→State d n) (hf : Differentiable ℝ f) (j : Fin n)
    (h : ∀ z v,f (z+atom j v)=f z) (x : State d n) (v : Space d) :
    fderiv ℝ f x (atom j v)=0 := by
  have hin : HasDerivAt (fun u : ℝ=>x+u • atom j v) (atom j v) (0:ℝ) := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (atom j v)).const_add x
  have ho : HasFDerivAt f (fderiv ℝ f x) (x+(0:ℝ) • atom j v) := by simpa only [zero_smul,add_zero] using (hf x).hasFDerivAt
  have hd : HasDerivAt (fun u : ℝ=>f (x+u • atom j v)) _ 0 := HasFDerivAt.comp_hasDerivAt (l:=f) (f:=fun u : ℝ=>x+u • atom j v) 0 ho hin
  exact hd.unique ((hasDerivAt_const (0:ℝ) (f x)).congr_of_eventuallyEq (Filter.Eventually.of_forall (fun u=>by change f (x+u • atom j v)=f x; rw [←map_smul,h])))
theorem material_zero {p d n : ℕ} {q L : ℝ} (F : Frame p q L (Space d)) (hp : 1≤p)
    (hF : ∀i,ContDiff ℝ 3 (F.force (rootRadius p i)))
    (R : Space d→L[ℝ]ArraySpace n d) (j : Fin n) (hR : ∀v,R.adjoint (atom j v).2=0)
    (t : ℝ) (e : State d n≃State d n) (he : ∀z,e z=chartT F hp R (t,z)) (f : Space d→ℝ)
    (B : State d n→State d n) (hB : B=initVel f R t)
    (V : State d n→State d n) (hV : V=fun z=>adv (chartT F hp R) e t z-B z)
    (hdb : Differentiable ℝ B) (hdv : Differentiable ℝ V) (x : State d n) (v : Space d) :
    fderiv ℝ B x (atom j v)=0 ∧ fderiv ℝ V x (atom j v)=0 := by
  have ht : ∀z w,e (z+atom j w)=e z+atom j w := fun z w=>by simp only [he,chart_shift F hp R j hR]
  have hb : ∀z w,B (z+atom j w)=B z := fun z w=>by rw [hB,ref_shift _ R j hR]
  have hv : ∀z w,V (z+atom j w)=V z := by
    intro z w
    simp only [hV,hb,adv,inverse_atom e _ (fun y=>ht y w),speed_shift F hp hF R j hR]
  exact ⟨derivative_zero B hdb j hb x v,derivative_zero V hdv j hv x v⟩
end
end ColdStartV13.VisitInitialSpareInvariance
#print axioms ColdStartV13.VisitInitialSpareInvariance.material_zero
