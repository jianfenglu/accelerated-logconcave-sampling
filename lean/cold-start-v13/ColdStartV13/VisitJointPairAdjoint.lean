import ColdStartV13.VisitTameIntegrand
namespace ColdStartV13.VisitJointPairAdjoint
open MeasureTheory
open ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitTranslatedPolyIntegral
open ColdStartV13.VisitTestedScorePrice ColdStartV13.VisitRawLogPrice ColdStartV13.VisitTameIntegrand
open ColdStartV13.VisitChartDivergence ColdStartV13.VisitDensityRatioCalculus
open ColdStartV13.ExponentialSquareMoment ColdStartV13.RelativeDeBruijn
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 750000
def reaction (p : E→ℝ) (W : E→E) (u : E) (x : E) : ℝ :=
  -dir (div W) u x - fderiv ℝ (Real.log ∘ p) x (fderiv ℝ W x u)
def bil (L : E→ℝ) (W : E→E) (u v : E) (x : E) : ℝ :=
  fderiv ℝ (dir L v) x (fderiv ℝ W x u)
def purePart (L : E→ℝ) (q : E→ℝ) (W : E→E) (u du v dv : E) (x : E) : ℝ :=
  dir L du x*dir L v x + dir L u x*dir L dv x +
    dir L v x*(-fderiv ℝ (fderiv ℝ (Real.log ∘ q)) x u (W x)) +
    dir L u x*(-fderiv ℝ (fderiv ℝ (Real.log ∘ q)) x v (W x))

/-- The unbounded mixed-column pairing after the two aggregate adjoints are
moved. All four integrals and the two product-rule terms are justified on the
same actual density; no C³ force or differentiated individual divergence. -/
theorem integrated (m : Measure E) [m.IsAddHaarMeasure] (p q : E→ℝ) (W : E→E)
    (hp : ContDiff ℝ 1 p) (hP : ∀ z,0<p z) (hq : RatioTwo q)
    (hs : Jet (fderiv ℝ (Real.log ∘ p))) (hW : Jet W) (hD : Jet (div W))
    [IsFiniteMeasure (densityLaw m p)] (hm : HasMoment (densityLaw m p)) (u du v dv : E) :
    let μ := densityLaw m p
    let L := fun y=>Real.log (p y/q y)
    let A := purePart L q W u du v dv
    let B := fun x=>A x + dir L v x*reaction p W u x + dir L u x*reaction p W v x
    let P := fun x=>A x + bil L W u v x + bil L W v u x
    Integrable B μ ∧ Integrable P μ ∧ (∫ x,B x ∂μ)=∫ x,P x ∂μ := by
  intro μ L A B P
  have hL := relative_jet p q hp.differentiable_one (hq.smooth.differentiable (by norm_num)) hP hq.pos hs (ratio_jet hq)
  have hdir (a : E) : Jet (dir L a) := dir_jet L hL a
  have hDW (a : E) : Tame (fun x=>fderiv ℝ W x a) := (Tame.jac hW).apply (Tame.const a)
  have hR (a : E) : Tame (reaction p W a) :=
    (((Tame.jac hD).apply (Tame.const a)).neg).sub ((Tame.jet hs).apply (hDW a))
  have hH (a : E) : Tame (fun x=>-fderiv ℝ (fderiv ℝ (Real.log ∘ q)) x a (W x)) :=
    ((((Tame.jac (ratio_jet hq)).apply (Tame.const a)).apply (Tame.jet hW)).neg)
  have hA : Tame A :=
    ((((Tame.jet (hdir du)).mul (Tame.jet (hdir v))).add ((Tame.jet (hdir u)).mul (Tame.jet (hdir dv)))).add
      ((Tame.jet (hdir v)).mul (hH u))).add ((Tame.jet (hdir u)).mul (hH v))
  have h₁ (a b : E) := ((Tame.jet (hdir b)).mul (hR a)).int μ hm
  have h₂ (a b : E) := ((Tame.jac (hdir b)).apply (hDW a)).int μ hm
  let hA' := hA.int μ hm
  have hu := tested_log_ratio m p q W hp hP hq hs hW hD hm (Module.finBasis ℝ E) u v
  have hv := tested_log_ratio m p q W hp hP hq hs hW hD hm (Module.finBasis ℝ E) v u
  let r := fun a b x=>dir L b x*reaction p W a x
  let j := fun a b x=>bil L W a b x
  have hu' : (∫ x,r u v x ∂μ) = ∫ x,j u v x ∂μ := hu
  have hv' : (∫ x,r v u x ∂μ) = ∫ x,j v u x ∂μ := hv
  change Integrable (fun x=>A x+r u v x+r v u x) μ ∧ Integrable (fun x=>A x+j u v x+j v u x) μ ∧ _
  refine ⟨(hA'.add (h₁ u v)).add (h₁ v u),(hA'.add (h₂ u v)).add (h₂ v u),?_⟩
  change (∫ x,A x+r u v x+r v u x ∂μ)=∫ x,A x+j u v x+j v u x ∂μ
  rw [integral_add (f:=fun x=>A x+r u v x) (g:=r v u) (hA'.add (h₁ u v)) (h₁ v u),
    integral_add (f:=A) (g:=r u v) hA' (h₁ u v),
    integral_add (f:=fun x=>A x+j u v x) (g:=j v u) (hA'.add (h₂ u v)) (h₂ v u),
    integral_add (f:=A) (g:=j u v) hA' (h₂ u v),hu',hv']
end
end ColdStartV13.VisitJointPairAdjoint
#print axioms ColdStartV13.VisitJointPairAdjoint.integrated
