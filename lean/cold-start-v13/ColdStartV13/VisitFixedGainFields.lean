import ColdStartV13.VisitChartGainPairDCT
import ColdStartV13.VisitMovingPairMaterial
import ColdStartV13.VisitGainWeightedPoint
namespace ColdStartV13.VisitFixedGainFields
open Filter MeasureTheory
open ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitDensityRatioCalculus ColdStartV13.VisitTestedScorePrice
open ColdStartV13.VisitChartContinuity ColdStartV13.VisitFullArrayChart ColdStartV13.VisitNativePairAdjoints
open ColdStartV13.VisitObservedGainReadSplit ColdStartV13.VisitGainReadEnvelope ColdStartV13.VisitMovingPairMaterial
open ColdStartV13.VisitEulerianDensityPair
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
set_option maxHeartbeats 700000
def source (g : E→ℝ) (k : F→ℝ) (Q : ℝ→E→L[ℝ]F) (s : ℝ) (x : E) := g x*k (Q s x)
def observed (C : E≃E) (g : E→ℝ) (k : F→ℝ) (Q : ℝ→E→L[ℝ]F) (z : ℝ×E) :=
  obs C (source g k Q z.1) z.2
def logratio (p : ℝ×E→ℝ) (q : E→ℝ) (z : ℝ×E) := Real.log (p z/q z.2)
def direct (C : E≃E) (g q : E→ℝ) (k : F→ℝ) (Q : ℝ→E→L[ℝ]F) (u v : ℝ→E) (t : ℝ) (x : E) : ℝ :=
  let A := anchor C g q
  let J := inverseJet C
  let S := fderiv ℝ (Real.log ∘ k)
  let U := VisitGainReadEnvelope.read A J S (Q t) (u t) x
  let V := VisitGainReadEnvelope.read A J S (Q t) (v t) x
  let dU := readDot A J S (Q t) (deriv Q t) (u t) (deriv u t) x
  let dV := readDot A J S (Q t) (deriv Q t) (v t) (deriv v t) x
  (U*V)*S (Q t x) (deriv Q t x)+(dU*V+U*dV)
theorem regular (m : Measure E) [m.IsAddHaarMeasure] (C : E≃E) (hC : ContDiff ℝ 3 C) (hI : ContDiff ℝ 3 C.symm)
    (g : E→ℝ) (hg : RatioTwo g) (k : F→ℝ) (hk : ContDiff ℝ 2 k) (hkp : ∀ z,0<k z)
    (Q : ℝ→E→L[ℝ]F) (t : ℝ) (hQ : ContDiffAt ℝ 2 Q t) :
    let p := observed C g k Q
    (∀ z,0<p z) ∧ ∀ x,ContDiffAt ℝ 2 p (t,x) ∧ ContDiffAt ℝ 2 (Real.log ∘ p) (t,x) := by
  intro p
  have h₀ := positive_C2_density_of_chart m C hC hI g hg.smooth hg.pos
  have he : p=fun z=>obs C g z.2*k (Q z.1 (C.symm z.2)) := by
    funext z; unfold p observed source obs; ring
  have hpos : ∀ z,0<p z := fun z=>he ▸ mul_pos (h₀.2.2 _) (hkp _)
  refine ⟨hpos,fun x=>?_⟩
  have hqi : ContDiffAt ℝ 2 (fun z : ℝ×E=>Q z.1 (C.symm z.2)) (t,x) :=
    (hQ.comp (t,x) (f:=Prod.fst) (g:=Q) contDiffAt_fst).clm_apply ((hI.of_le (by norm_num)).comp contDiff_snd).contDiffAt
  have hp : ContDiffAt ℝ 2 p (t,x) := he ▸ ((h₀.2.1.comp contDiff_snd).contDiffAt.mul (hk.contDiffAt.comp _ hqi))
  exact ⟨hp,hp.log (hpos _).ne'⟩

theorem raw_rate (m : Measure E) [m.IsAddHaarMeasure] (C : E≃E) (hC : ContDiff ℝ 3 C) (hI : ContDiff ℝ 3 C.symm)
    (g q : E→ℝ) (hg : RatioTwo g) (hq : RatioTwo q) (k : F→ℝ) (hk : ContDiff ℝ 2 k) (hkp : ∀ z,0<k z)
    (hSk : Jet (fderiv ℝ (Real.log ∘ k))) (Q : ℝ→E→L[ℝ]F) (u v : ℝ→E) (t : ℝ) (x : E)
    (hQ : DifferentiableAt ℝ Q t) (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    let p := observed C g k Q
    let L := logratio p q
    let p₀ := source g k Q
    HasDerivAt (fun s=>p₀ s x*test L u v (s,C x)) (p₀ t x*direct C g q k Q u v t x) t := by
  intro p L p₀
  have hObs := positive_C2_density_of_chart m C hC hI g hg.smooth hg.pos
  have hbase := ((hObs.2.1.div hq.smooth (fun y=>(hq.pos y).ne')).log
    (fun y=>(div_pos (hObs.2.2 y) (hq.pos y)).ne'))
  have he (s : ℝ) (a : E) : dir (slice L s) a (C x)=
      VisitGainReadEnvelope.read (anchor C g q) (inverseJet C) (fderiv ℝ (Real.log ∘ k)) (Q s) a x :=
    split C g q k (Q s) (hI.differentiable (by norm_num)) hObs.2.2 hq.pos (hk.differentiable (by norm_num))
      hkp (hbase.differentiable (by norm_num)) x a
  have h := VisitGainWeightedPoint.point g k (anchor C g q) (inverseJet C) Q u v t x hQ hu hv
    (hk.differentiable (by norm_num)) hkp hSk.smooth.differentiable_one
  apply h.congr_of_eventuallyEq
  filter_upwards with s
  change p₀ s x*(dir (slice L s) (u s) (C x)*dir (slice L s) (v s) (C x))=_
  rw [he,he]; rfl
end
end ColdStartV13.VisitFixedGainFields
#print axioms ColdStartV13.VisitFixedGainFields.regular
#print axioms ColdStartV13.VisitFixedGainFields.raw_rate
