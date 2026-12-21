import ColdStartV13.V0808ClosedClockJointProduct

/-! The same original closed clock test, allowing external measurable
parameters to index the raw density and spare normalization. Neither
the chart nor the reference law depends on those parameters. -/
namespace ColdStartV13.V0808TimeParameterizedClockMean
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeAncestralDensity (vol)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808ClosedNativeChart (slice)
open ColdStartV13.V0808ClosedNativeReference (logRef)
open ColdStartV13.V0808ClosedNativeProduct (joint product output positionDir spareDir)
open ColdStartV13.V0808ClosedClockGeometry (shape shift)
open ColdStartV13.RelativeDeBruijn (densityLaw)
noncomputable section
variable {A : Type*} [MeasurableSpace A] {d n : ℕ}
local notation "X" => Space d
local notation "S" => X×ArraySpace (n+1) d
local notation "I" => Icc (0:ℝ) (1/2)
local notation "J" => (ℝ×A)×S

def test (C : Data d) (P : Measure X) (f : A→S→ℝ) (u : A→S) (z : J) : ℝ :=
  let a := shape C (z.1.1,z.2) (u z.1.2)
  (shift C P (z.1.1,z.2)) (0,a)+fderiv ℝ (Real.log ∘ f z.1.2) z.2 a

def row (C : Data d) (P : Measure X) (f : A→S→ℝ) (α : A→ℝ) (z : J) : ℝ :=
  ∑ i : Fin d,test C P f (fun _=>positionDir i) z*test C P f (fun p=>spareDir (α p) i) z

def mean (C : Data d) (P : Measure X) (f : A→S→ℝ) (α : A→ℝ) (z : ℝ×A) : ℝ :=
  ∫ y,f z.2 y*row C P f α (z,y) ∂vol d (n+1)

theorem test_measurable (C : Data d) (P : Measure X) [IsProbabilityMeasure P]
    (f : A→S→ℝ) (hf : Measurable (Function.uncurry f))
    (hs : ∀p,Differentiable ℝ (Real.log ∘ f p)) (u : A→S) (hu : Measurable u) :
    Measurable (test C P f u) := by
  have hG := V0808ClosedClockGeometry.actual (n:=n) C P
  have h₁ : Measurable (fun z : J=>(z.1.1,z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have h₂ : Measurable (fun z : J=>(z.1.2,z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have apply_meas {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E] [BorelSpace E]
      [MeasurableSpace (E→L[ℝ]F)] [BorelSpace (E→L[ℝ]F)] [MeasurableSpace F] [BorelSpace F]
      [SecondCountableTopology E] {g : J→E→L[ℝ]F} {v : J→E}
      (hg : Measurable g) (hv : Measurable v) : Measurable (fun z=>g z (v z)) := by
    have he : Continuous (fun z : (E→L[ℝ]F) × E => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact he.measurable.comp (hg.prodMk hv)
  have hA : Measurable (fun z : J=>shape C (z.1.1,z.2) (u z.1.2)) :=
    apply_meas (E:=S) (F:=S) (hG.1.measurable.comp h₁) (hu.comp (measurable_snd.comp measurable_fst))
  have hD := V0808BorelSpatialJets.fderiv_joint (fun p y=>Real.log (f p y))
    (Real.measurable_log.comp hf) hs
  exact (apply_meas (E:=ℝ×S) (F:=ℝ) (hG.2.measurable.comp h₁) (measurable_const.prodMk hA)).add
    (apply_meas (E:=S) (F:=ℝ) (hD.comp h₂) hA)

theorem mean_measurable (C : Data d) (P : Measure X) [IsProbabilityMeasure P]
    (f : A→S→ℝ) (hf : Measurable (Function.uncurry f))
    (hs : ∀p,Differentiable ℝ (Real.log ∘ f p)) (α : A→ℝ) (hα : Measurable α) :
    Measurable (mean C P f α) := by
  have hR : Measurable (row C P f α) := by
    unfold row
    apply Finset.measurable_sum
    intro i _
    have hU : Measurable (fun p=>spareDir (α p) i : A→S) := by
      unfold spareDir
      exact hα.smul measurable_const
    exact (test_measurable C P f hf hs (fun _=>positionDir i) measurable_const).mul
      (test_measurable C P f hf hs (fun p=>spareDir (α p) i) hU)
  have hK : Measurable (fun z : J=>f z.1.2 z.2) :=
    hf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  let : (vol d (n+1)).IsAddHaarMeasure := by unfold vol; infer_instance
  have hPair : StronglyMeasurable (Function.uncurry (fun (z : ℝ×A) (y : S)=>f z.2 y*row C P f α (z,y))) :=
    (hK.mul hR).stronglyMeasurable
  exact hPair.integral_prod_right.measurable

end
end ColdStartV13.V0808TimeParameterizedClockMean

#assert_standard_axioms ColdStartV13.V0808TimeParameterizedClockMean.test_measurable
#assert_standard_axioms ColdStartV13.V0808TimeParameterizedClockMean.mean_measurable
