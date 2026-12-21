import ColdStartV13.VisitTranslatedPolyIntegral
namespace ColdStartV13.VisitWeakAggregateIBP
open Set Filter MeasureTheory
open scoped Topology
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitNativeDensityIBP
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitTranslatedPolyIntegral ColdStartV13.ExponentialSquareMoment
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 650000
def weight (p φ : E→ℝ) (e : E) (x : E) := dir φ e x + φ x*dir (Real.log ∘ p) e x
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dir_cont {f : E→ℝ} (hf : ContDiff ℝ 1 f) (u : E) : Continuous (dir f u) :=
  (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp (contDiff_one_iff_fderiv.mp hf).2

theorem once (m : Measure E) [m.IsAddHaarMeasure] (p φ N : E→ℝ) (e : E)
    (hp : ContDiff ℝ 1 p) (hpos : ∀ x,0<p x) (hφ : ContDiff ℝ 1 φ) (hN : ContDiff ℝ 1 N)
    [IsFiniteMeasure (densityLaw m p)] (hm : HasMoment (densityLaw m p))
    (hs : Poly (dir (Real.log ∘ p) e)) (hf : Poly φ) (hn : Poly N)
    (hfd : Poly (dir φ e)) (hnd : Poly (dir N e)) :
    (∫ x, φ x*dir N e x ∂densityLaw m p) =
      -(∫ x, weight p φ e x*N x ∂densityLaw m p) := by
  let μ := densityLaw m p
  let Z := dir (Real.log ∘ p) e
  have hcS : Continuous Z := dir_cont (hp.log (fun x => (hpos x).ne')) e
  have hcD := dir_cont hφ e
  have hcN := dir_cont hN e
  have a := poly_int hm (hs.mul (hf.mul hn)) (hcS.mul (hφ.continuous.mul hN.continuous))
  have b := poly_int hm (hf.mul hn) (hφ.continuous.mul hN.continuous)
  have c := poly_int hm (hfd.mul hn) (hcD.mul hN.continuous)
  have d := poly_int hm (hf.mul hnd) (hφ.continuous.mul hcN)
  have h := density_coordinate_ibp m p φ N e hpos hp.differentiable_one hφ.differentiable_one hN.differentiable_one a b c d
  have he : (fun x => φ x*(-Z x*N x-dir N e x)) =
      fun x => -(Z x*(φ x*N x))-φ x*dir N e x := by funext x; ring
  change (∫ x, φ x*(-Z x*N x-dir N e x) ∂μ) = _ at h
  rw [he,integral_sub (f:=fun x=>-(Z x*(φ x*N x))) (g:=fun x=>φ x*dir N e x) a.neg d,integral_neg] at h
  have hw : (fun x=>weight p φ e x*N x) = fun x=>dir φ e x*N x+Z x*(φ x*N x) := by
    funext x; change (dir φ e x+φ x*Z x)*N x=_; ring
  rw [hw,integral_add c a]
  change _ = -(_+_)
  dsimp only [Z,dir] at h ⊢
  linarith

/-- The derivative of the summed divergence is integrated by parts without
ever forming a second derivative of one component. Shift the velocity first
and differentiate its exact first-order Haar IBP. The only extra derivative
price is the scalar D_u div W, which exists by the exact gain cancellation. -/
theorem translated_aggregate {I : Type*} [Fintype I] (m : Measure E) [m.IsAddHaarMeasure]
    (p φ G : E→ℝ) (F : I→E→ℝ) (e : I→E) (u : E) (hp : ContDiff ℝ 1 p)
    (hpos : ∀ x,0<p x) (hφ : ContDiff ℝ 1 φ) (hF : ∀ i,ContDiff ℝ 1 (F i))
    (hG : Differentiable ℝ G) (hGsum : ∀ x,G x=∑ i,dir (F i) (e i) x)
    [IsFiniteMeasure (densityLaw m p)] (hm : HasMoment (densityLaw m p))
    (hP : ∀ i,Poly (dir (Real.log ∘ p) (e i))) (hT : Poly φ) (hDT : ∀ i,Poly (dir φ (e i)))
    (hF0 : ∀ i,Poly (F i)) (hF1 : ∀ i, Poly (dir (F i) (e i))) (hFu : ∀ i,Poly (dir (F i) u))
    (hG0 : Poly G) (hGu : Poly (dir G u)) (hGm : AEStronglyMeasurable (dir G u) (densityLaw m p)) :
    (∫ x,φ x*dir G u x ∂densityLaw m p) =
      -∑ i, ∫ x, weight p φ (e i) x*dir (F i) u x ∂densityLaw m p := by
  classical
  let μ := densityLaw m p
  let U := fun (s : ℝ) (x : E) => x+s • u
  have hUC (s : ℝ) : ContDiff ℝ 1 (U s) := contDiff_id.add contDiff_const
  have hUD (s : ℝ) (x : E) : HasFDerivAt (U s) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).add_const _
  let A := fun i => weight p φ (e i)
  have hA (i) : Poly (A i) := poly_add (hDT i) (hT.mul (hP i))
  have hAc (i) : Continuous (A i) := (dir_cont hφ (e i)).add
    (hφ.continuous.mul (dir_cont (hp.log (fun x => (hpos x).ne')) (e i)))
  have hshift (i : I) (s : ℝ) :
      dir (F i ∘ U s) (e i) = fun x => dir (F i) (e i) (U s x) := by
    funext x
    change fderiv ℝ (F i ∘ U s) x (e i) = _
    rw [(((hF i).differentiable_one (U s x)).hasFDerivAt.comp x (hUD s x)).fderiv]
    rfl
  have hf (x : E) (s : ℝ) : φ x*G (U s x) = ∑ i, φ x*dir (F i) (e i) (U s x) := by
    rw [hGsum,Finset.mul_sum]
  have eq (s : ℝ) (hs : |s|≤1) :
      (∫ x,φ x*G (U s x) ∂μ) = -∑ i, ∫ x,A i x*F i (U s x) ∂μ := by
    have hd (i : I) := shifted_poly (hF1 i) u s hs
    have hI (i : I) : Integrable (fun x=>φ x*dir (F i) (e i) (U s x)) μ :=
      poly_int hm (hT.mul (hd i)) (hφ.continuous.mul ((dir_cont (hF i) _).comp (hUC s).continuous))
    simp_rw [hf]
    rw [integral_finsetSum _ (fun i _ => hI i),← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have ht := once m p φ (F i ∘ U s) (e i) hp hpos hφ ((hF i).comp (hUC s)) hm (hP i) hT
      (shifted_poly (hF0 i) u s hs) (hDT i) (hshift i s ▸ hd i)
    rw [hshift] at ht
    exact ht
  have hd := shift_diff μ hm φ G u hφ.continuous hG hT hG0 hGu hGm
  have hDs (i : I) := shift_diff μ hm (A i) (F i) u (hAc i) (hF i).differentiable_one
    (hA i) (hF0 i) (hFu i) (dir_cont (hF i) u).aestronglyMeasurable
  have hh := (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => hDs i)).neg
  apply hd.unique
  apply hh.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1)] with s hs
  exact eq s (abs_le.mpr ⟨hs.1.le,hs.2.le⟩)
end
end ColdStartV13.VisitWeakAggregateIBP
#print axioms ColdStartV13.VisitWeakAggregateIBP.translated_aggregate
