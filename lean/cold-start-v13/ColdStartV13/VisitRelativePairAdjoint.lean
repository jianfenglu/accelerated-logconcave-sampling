import ColdStartV13.VisitJointPairAdjoint
namespace ColdStartV13.VisitRelativePairAdjoint
open MeasureTheory
open ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitTranslatedPolyIntegral
open ColdStartV13.VisitTestedScorePrice ColdStartV13.VisitRawLogPrice ColdStartV13.VisitTameIntegrand
open ColdStartV13.VisitChartDivergence ColdStartV13.VisitDensityRatioCalculus ColdStartV13.VisitJointPairAdjoint
open ColdStartV13.ExponentialSquareMoment ColdStartV13.RelativeDeBruijn
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def extra (L : E→ℝ) (B : E→E) (u v : E) (x : E) : ℝ :=
  dir L v x*fderiv ℝ L x (fderiv ℝ B x u) + dir L u x*fderiv ℝ L x (fderiv ℝ B x v)
def pre (p q L : E→ℝ) (B V : E→E) (u du v dv : E) (x : E) :=
  purePart L q V u du v dv x + dir L v x*reaction p V u x + dir L u x*reaction p V v x - extra L B u v x
def post (q L : E→ℝ) (B V : E→E) (u du v dv : E) (x : E) :=
  purePart L q V u du v dv x + bil L V u v x + bil L V v u x - extra L B u v x
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem transfer (m : Measure E) [m.IsAddHaarMeasure] (p q : E→ℝ) (B V : E→E)
    (hp : ContDiff ℝ 1 p) (hP : ∀ z,0<p z) (hq : RatioTwo q)
    (hs : Jet (fderiv ℝ (Real.log ∘ p))) (hB : Jet B) (hV : Jet V) (hD : Jet (div V))
    [IsFiniteMeasure (densityLaw m p)] (hm : HasMoment (densityLaw m p)) (u du v dv : E) :
    let μ := densityLaw m p
    let L := fun y=>Real.log (p y/q y)
    Integrable (pre p q L B V u du v dv) μ ∧ Integrable (post q L B V u du v dv) μ ∧
      (∫ x,pre p q L B V u du v dv x ∂μ) = ∫ x,post q L B V u du v dv x ∂μ := by
  intro μ L
  have hl := relative_jet p q hp.differentiable_one (hq.smooth.differentiable (by norm_num)) hP hq.pos hs (ratio_jet hq)
  have hdir (a : E) : Tame (dir L a) := Tame.jet (dir_jet L hl a)
  have db (a : E) := (Tame.jet hl).apply ((Tame.jac hB).apply (Tame.const a))
  have he : Integrable (extra L B u v) μ := (((hdir v).mul (db u)).add ((hdir u).mul (db v))).int μ hm
  obtain ⟨ha,hb,hh⟩ := integrated m p q V hp hP hq hs hV hD hm u du v dv
  exact ⟨ha.sub he,hb.sub he,(integral_sub ha he).trans ((congrArg (fun z=>z-∫ x,extra L B u v x ∂μ) hh).trans (integral_sub hb he).symm)⟩
end
end ColdStartV13.VisitRelativePairAdjoint
#print axioms ColdStartV13.VisitRelativePairAdjoint.transfer
