import ColdStartV13.VisitTestedScorePrice
namespace ColdStartV13.VisitTameIntegrand
open MeasureTheory
open ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitTranslatedPolyIntegral ColdStartV13.VisitTestedScorePrice
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.ExponentialSquareMoment
noncomputable section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
structure Tame (f : E→F) : Prop where
  cont : Continuous f
  price : Grows f
namespace Tame
theorem jet {f : E→F} (h : Jet f) : Tame f := ⟨h.smooth.continuous,h.val⟩
theorem jac {f : E→F} (h : Jet f) : Tame (fderiv ℝ f) := ⟨h.smooth.continuous_fderiv one_ne_zero,h.grad⟩
theorem const (v : F) : Tame (fun _ : E=>v) := jet (ColdStartV13.VisitPricedObservedScore.jet_const v)
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem add {f g : E→F} (h : Tame f) (j : Tame g) : Tame (fun x=>f x+g x) :=
  ⟨h.cont.add j.cont,mono (poly_add h.price j.price) (fun _=>norm_add_le _ _)⟩
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem sub {f g : E→F} (h : Tame f) (j : Tame g) : Tame (fun x=>f x-g x) :=
  ⟨h.cont.sub j.cont,mono (poly_add h.price j.price) (fun _=>norm_sub_le _ _)⟩
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem neg {f : E→F} (h : Tame f) : Tame (fun x=>-f x) :=
  ⟨h.cont.neg,by simpa only [Grows,norm_neg] using h.price⟩
omit [NormedSpace ℝ E] in
theorem apply {a : E→F→L[ℝ]G} {b : E→F} (h : Tame a) (j : Tame b) : Tame (fun x=>a x (b x)) :=
  ⟨h.cont.clm_apply j.cont,mono (h.price.mul j.price) (fun x=>(a x).le_opNorm _)⟩
omit [NormedSpace ℝ E] in
theorem mul {f g : E→ℝ} (h : Tame f) (j : Tame g) : Tame (fun x=>f x*g x) :=
  ⟨h.cont.mul j.cont,mono (h.price.mul j.price) (fun _=>(norm_mul _ _).le)⟩
omit [NormedSpace ℝ E] in
theorem int [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ] (hm : HasMoment μ)
    {f : E→ℝ} (h : Tame f) : Integrable f μ := poly_int hm (grows_real h.price) h.cont
end Tame
end
end ColdStartV13.VisitTameIntegrand
#print axioms ColdStartV13.VisitTameIntegrand.Tame.apply
#print axioms ColdStartV13.VisitTameIntegrand.Tame.int
