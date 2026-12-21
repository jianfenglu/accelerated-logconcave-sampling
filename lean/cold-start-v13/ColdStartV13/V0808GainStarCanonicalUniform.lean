import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainAbsoluteWindowJets
import ColdStartV13.V0808GainExactUpperSide
import ColdStartV13.VisitTerminalWindowAnalyticPredecessors
import ColdStartV13.VisitTerminalNativeWindowLikelihood

/-! Exact canonical compact-spare log/jet binding. The affine Gaussian
marginal is computed from the same unit fibre as the original
disintegration. Its normalization changes only the side constant. -/
namespace ColdStartV13.V0808GainStarCanonicalUniform
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap Real
open VisitArrayConditioning VisitNativeAncestralDensity
open V0808GainUpperSideThinMap (fibreMap fibreMap_derivative)
open V0808GainConditionalHaar.CanonicalFibre (canonicalSpare)
open V0808GainConditionalHaar.NativeConditional (sideTotal sideTotal_pos)
open V0808GainConditionalHaar.RowMass (rowMass rowMass_pos)
open V0808GainUpperSideThinRelativeDensity (positionOffset)
open VisitRetainedLikelihoodBridge (relativeJointLog)
open RelativeDeBruijn (densityLaw)
open VisitMomentumRegression (absoluteGain)
open VisitSparePrecisionSpeed (spare_observation_bounds)
open VisitTerminalActualCompactGain (chart safeStd safePos)
open VisitComplementDensity (pairDensity)
open VisitTerminalSignedNativeNumerator (Relative)
open VisitFiniteGaussianProjection (TameRatio)
open VisitPositionMixedScore (momScore)
open scoped ContDiff ENNReal
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n
local notation "Y" => X×X

def mass (j : Fin n) (a : A) (f : S→ℝ) (β : ℝ) (y : Y) :=
  ∫w : X,pairDensity (E:=X) (f ∘ fibreMap j a) ((chart (snd ℝ X X) β).symm (y,w))

/-- The normalization of a physical side is precisely its original
total density. No comparison law or new density is chosen by this
identification. -/
theorem log_mass (j : Fin n) (a : A) (f : S→ℝ) (hf : Continuous f) (hP : ∀y,0<f y)
    {B b : ℝ} (hB : 0<B) (hb : 0<b) (hG : ∀y,f y≤B*exp (-b*‖y‖^2))
    (J : X→ℝ) {β : ℝ} (hβ : β^2<1) :
    let κ := (canonicalSpare j f).comap (fun x : X=>(x,a)) (measurable_id.prodMk measurable_const)
    let c := log (HeatEquation.prefactor X (1-β^2)/(HeatEquation.prefactor X 1)^2)-log (sideTotal j a f)
    ∀z : Y, relativeJointLog κ (positionOffset j a f (sideTotal j a f) J) β z.1 z.2 =
      log (mass j a f β z)+J z.1+‖z.2‖^2/2+c := by
  intro κ c z
  let p := f ∘ fibreMap j a
  have hp : Continuous p := hf.comp (continuous_iff_continuousAt.mpr
    (fun z=>(fibreMap_derivative j a z).continuousAt))
  have hRow (x : X) : (∫w,p (x,w))=rowMass j a f x := rfl
  have hi (x : X) : Integrable (fun w=>p (x,w)) volume :=
    V0808GainPhysicalSplitMass.fibre_integrable j f hf.measurable hP hB hb hG (x,a)
  have hκ (x : X) : κ x=(densityLaw volume (fun w:X=>p (x,w)/(∫u:X,p (x,u)))).map
      (fun w:X=>snd ℝ X X (x,w)) := by
    calc
      κ x = canonicalSpare j f (x,a) := rfl
      _ = densityLaw volume (fun w : X=>p (x,w)/rowMass j a f x) :=
        V0808GainConditionalHaar.SpareSlice.density j a f hf hP hB hb hG x
      _ = _ := by
        rw [hRow x,show (fun w : X=>snd ℝ X X (x,w)) = id from rfl,Measure.map_id]
  have hL := VisitTerminalWindowLogMatch.actual p hp (fun z=>hP _) hi J (snd ℝ X X) κ hκ hβ z.1 z.2
  dsimp only at hL
  have hs : safeStd β=√(1-β^2) := by simp [safeStd,hβ]
  have he : mass j a f β z=∫w : X,pairDensity p
      ((VisitTerminalObservedImpulseEnvelope.shear (β • snd ℝ X X) (√(1-β^2)) (sqrt_pos.mpr (sub_pos.mpr hβ)).ne').symm (z,w)) := by
    unfold mass
    apply integral_congr_ae
    refine ae_of_all _ fun w=>?_
    change pairDensity p ((z.1,w),(safeStd β)⁻¹ • (z.2-(β • snd ℝ X X) (z.1,w)))=
      pairDensity p ((z.1,w),(√(1-β^2))⁻¹ • (z.2-(β • snd ℝ X X) (z.1,w)))
    rw [hs]
  have hM := sideTotal_pos j a f hf hP hB hb hG
  have hR := rowMass_pos j a f hf hP hB hb hG z.1
  have hShift : relativeJointLog κ (positionOffset j a f (sideTotal j a f) J) β z.1 z.2 =
      relativeJointLog κ (fun x=>J x+log (∫w,p (x,w))) β z.1 z.2-log (sideTotal j a f) := by
    unfold relativeJointLog positionOffset
    dsimp only
    rw [hRow z.1,Real.log_div hR.ne' hM.ne']
    ring
  rw [hShift,hL,he]
  dsimp only [c]
  ring

/-- Once the unit fibre's ordinary all-order spatial ratios are retained,
the original canonical family has the exact uniform momentum jets
asked for by both Regular frames. -/
theorem momentum (j : Fin n) (a₀ : A) (f : S→ℝ) (hf : Continuous f) (hP : ∀y,0<f y)
    {B b : ℝ} (hB : 0<B) (hb : 0<b) (hG : ∀y,f y≤B*exp (-b*‖y‖^2))
    (J : X→ℝ) (hJ : ContDiff ℝ 1 J) {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128)
    (ha : 10≤a) (hav : a≤v) :
    let p := pairDensity (E:=X) (f ∘ fibreMap j a₀)
    let κ := (canonicalSpare j f).comap (fun x : X=>(x,a₀)) (measurable_id.prodMk measurable_const)
    let U := fun q=>Function.uncurry
      (relativeJointLog κ (positionOffset j a₀ f (sideTotal j a₀ f) J) (absoluteGain c q))
    TameRatio p 1 → ContDiff ℝ ∞ p → Relative p p →
    ∃k : ℕ,∃D≥1,∀q∈Icc a v,ContDiff ℝ 3 (momScore (U q)) ∧
      ∀i≤3,∀z:Y,‖iteratedFDeriv ℝ i (momScore (U q)) z‖≤D*(1+‖z‖)^k := by
  intro p κ U hT hSmooth hRat
  let M := fun q : ℝ=>mass j a₀ f (absoluteGain c q)
  let G := fun q=>log ∘ M q
  let c₀ := fun q=>log (HeatEquation.prefactor X (1-(absoluteGain c q)^2)/(HeatEquation.prefactor X 1)^2)-
    log (sideTotal j a₀ f)
  have hSquare (q : ℝ) (hq : q∈Icc a v) : (absoluteGain c q)^2<1 := by
    have hq₀ : 0<q := by linarith [hq.1]
    have hN := (spare_observation_bounds hc hc' (ha.trans hq.1)).2.2.1
    change 1/(2*q)≤1-(absoluteGain c q)^2 at hN
    have hh : 0<1/(2*q) := by positivity
    linarith
  have hEq (q : ℝ) (hq : q∈Icc a v) (z : Y) :
      U q z=G q z+J z.1+‖z.2‖^2/2+c₀ q :=
    log_mass j a₀ f hf hP hB hb hG J (hSquare q hq) z
  let R : (X×X)→L[ℝ]X := snd ℝ X X
  obtain ⟨hPos,hC,hPoly⟩ := V0808GainAbsoluteWindowJets.mass R hc hc' ha hav
    (p : (X×X)×X→ℝ) hT hSmooth hRat
  change (∀q∈Icc a v,∀z,0<M q z) at hPos
  change (∀q∈Icc a v,ContDiff ℝ ∞ (M q)) at hC
  change (∀i : ℕ,∃D≥0,∃k : ℕ,∀q∈Icc a v,∀z:Y,
      ‖iteratedFDeriv ℝ (i+1) (G q) z‖≤D*(1+‖z‖)^k) at hPoly
  have hGC (q : ℝ) (hq : q∈Icc a v) : ContDiff ℝ ∞ (G q) := (hC q hq).log (fun z=>(hPos q hq z).ne')
  obtain ⟨hM,hJ⟩ := VisitTerminalWindowMomentumJets.uniform (Icc a v) U G J c₀ hJ hGC hEq hPoly
  choose P hP₀ k hP using hJ
  let N := ∑i∈Finset.range 4,k i
  let C := 1+∑i∈Finset.range 4,P i
  have hC₀ : 0≤∑i∈Finset.range 4,P i := Finset.sum_nonneg (fun i _=>hP₀ i)
  refine ⟨N,C,by dsimp [C];linarith,fun q hq=>⟨(hM q hq).of_le (by simp),?_⟩⟩
  intro i hi z
  have hMem : i∈Finset.range 4 := Finset.mem_range.mpr (by omega)
  have hPi : P i≤C := (Finset.single_le_sum (fun j _=>hP₀ j) hMem).trans (by dsimp [C];linarith)
  have hk : k i≤N := Finset.single_le_sum (fun _ _=>Nat.zero_le _) hMem
  exact (hP i q hq z).trans (mul_le_mul hPi
    (pow_le_pow_right₀ (by linarith [norm_nonneg z]) hk) (by positivity) (by dsimp [C];linarith))

end
end ColdStartV13.V0808GainStarCanonicalUniform
#assert_standard_axioms ColdStartV13.V0808GainStarCanonicalUniform.log_mass
#assert_standard_axioms ColdStartV13.V0808GainStarCanonicalUniform.momentum
#print axioms ColdStartV13.V0808GainStarCanonicalUniform.momentum
