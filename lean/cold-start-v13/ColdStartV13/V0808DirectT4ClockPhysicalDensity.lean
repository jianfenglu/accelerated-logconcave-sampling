import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHeldScheduledCE
import ColdStartV13.V0808DirectNativeAmbientFourth

/-! Exact normalized upper Haar density for the clock-price donor, on the
same selected NativeFactor and the original erased-side marginal. This
uses qualitative native Gaussian tails, not any conditional fourth. -/
namespace ColdStartV13.V0808DirectT4ClockPhysicalDensity
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift_isometry)
open ColdStartV13.VisitSparePhysical (basis_unit)
open ColdStartV13.VisitNativeAncestralDensity (State vol)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.RetainedWarmLikelihood (ell retainedLaw)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock clock_gain_matches)
open ColdStartV13.VisitMomentumSemigroup (actual_gain_ratio physical_gain_positive)
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.V0808InitialHeldScheduledUpper (NativeFactor)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialHeldSideHaar (face restore rootLift)
open ColdStartV13.V0808InitialHeldSideFactor (retainedSwap retainedSwap_prob swapSpare)
open ColdStartV13.V0808InitialHeldUnitRows (unitSpare row_data)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe observe_apply)
open ColdStartV13.V0808InitialCanonicalUpperContinuous (row)
open ColdStartV13.V0808MixedHeldNormalizedSideLaw (sideLaw sideKernel side_identify sectional)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized sideMass)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "Y" => State d n
local notation "S" => X×X
local notation "V" => (volume : Measure X)

def prior (j : Fin n) (f₁ : Y→ℝ) (a : A) : Kernel X X :=
  Kernel.sectR (swapSpare (unitSpare j f₁)) a

def retainedA (j : Fin n) (f₁ : Y→ℝ) (a : A) (J : X→ℝ) (x : X) : ℝ :=
  Real.log (row j a f₁ x/sideMass j f₁ a)+J x

def relative (j : Fin n) (f₁ : Y→ℝ) (a : A) (J : X→ℝ) (β : ℝ) (z : S) : ℝ :=
  retainedA j f₁ a J z.1+ell (prior j f₁ a z.1) β z.2

theorem actual_gain (c v p : ℝ) (hc : 0≤c) (hc' : c≤1/128) (hp : 10≤p) (hpv : p≤v) :
    Real.exp (-ouPrecisionClock c v p)*absoluteGain c v=absoluteGain c p := by
  rw [clock_gain_matches hc hc' hp hpv,←actual_gain_ratio hc' hc hp hpv]
  exact div_mul_cancel₀ _ (physical_gain_positive hc hc' (hp.trans hpv)).ne'

theorem slice_tail (j : Fin n) (f : Y→ℝ) (a : A)
    {C b : ℝ} (hC : 0<C) (hb : 0<b) (hB : 0<sideMass j f a)
    (hEnv : ∀y,f y≤C*Real.exp (-b*‖y‖^2)) :
    ∃ C₀ b₀ : ℝ,0<C₀ ∧ 0<b₀ ∧ ∀ z : S,normalized j f a z≤C₀*Real.exp (-b₀*‖z‖^2) := by
  let L := rootLift (d:=d) j
  have hL : L.adjoint.comp L=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit j)
  have hIso := (L.norm_map_iff_adjoint_comp_self).2 hL
  let C₀ := C*Real.exp (b*‖a‖^2)/sideMass j f a
  refine ⟨C₀,b/2,by dsimp [C₀];positivity,by positivity,?_⟩
  intro z
  let y := restore j (a,z)
  have hx : ‖z.1‖≤‖y‖+‖a‖ :=
    (norm_fst_le y).trans (le_add_of_nonneg_right (norm_nonneg _))
  have ho : ‖z.2‖≤‖y‖+‖a‖ := by
    have he : y.2-a=L z.2 := by change a+L z.2-a=_; abel
    have hh := norm_sub_le y.2 a
    rw [he,hIso] at hh
    exact hh.trans (add_le_add (norm_snd_le y) (le_refl ‖a‖))
  have hz : ‖z‖≤‖y‖+‖a‖ := by rw [Prod.norm_def];exact max_le hx ho
  have hs : ‖z‖^2≤2*(‖y‖^2+‖a‖^2) := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hz 2,sq_nonneg (‖y‖-‖a‖)]
  have he : -b*‖y‖^2≤b*‖a‖^2+ -(b/2)*‖z‖^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hs hb.le]
  calc
    normalized j f a z≤(C*Real.exp (-b*‖y‖^2))/sideMass j f a :=
      div_le_div_of_nonneg_right (hEnv y) hB.le
    _≤(C*Real.exp (b*‖a‖^2+ -(b/2)*‖z‖^2))/sideMass j f a :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hC.le) hB.le
    _=C₀*Real.exp (-(b/2)*‖z‖^2) := by unfold C₀;rw [Real.exp_add]; ring

set_option maxHeartbeats 1200000 in
/-- Literal upper retained law, all-point density identity on each
a.e. actual erased side, and the correct finite Gaussian tail. -/
theorem actual (j : Fin n) (Γ₁ Γ : Measure Y) {β : ℝ} (hβ : β^2<1)
    (rf : NativeFactor j β Γ₁ Γ) (J : A→X→ℝ) (hJ : ∀ a,Continuous (J a)) :
    let ν := (Γ₁.map (split j)).fst
    let R := retainedSwap ν
    letI := rf.retainedProb
    letI := retainedSwap_prob ν
    ∀ᵐ a ∂Γ.map (fun y=>(face j y).1),
      let κ := prior j rf.unitDensity a
      let F := normalized j rf.fullDensity a
      let L := relative j rf.unitDensity a (J a) β
      sideLaw j rf.fullDensity a=R.condKernel a ⊗ₘ observe κ β ∧
      (∀ z,F z=Real.exp (-J a z.1)*(stdDensity z.2*Real.exp (L z))) ∧
      (∀ z,L z=Real.log (F z)+J a z.1-Real.log (stdDensity z.2)) ∧
      ∃ C b : ℝ,0<C ∧ 0<b ∧ ∀ z,F z≤C*Real.exp (-b*‖z‖^2) := by
  intro ν R
  let : IsProbabilityMeasure ν := rf.retainedProb
  let : IsProbabilityMeasure R := retainedSwap_prob ν
  let f₁ := rf.unitDensity
  let f := rf.fullDensity
  let κ₁ := unitSpare j f₁
  let : IsMarkovKernel κ₁ := rf.unitSpareMarkov
  obtain ⟨C₁,b₁,hC₁,hb₁,hEnv₁⟩ := rf.unitUpper
  obtain ⟨C,b,hC,hb,hEnv⟩ := rf.fullUpper
  have hRow (a : A) (x : X) :=
    row_data j f₁ rf.unitSmooth.continuous rf.unitPos hC₁ hb₁ hEnv₁ a x
  have hB₁ (a : A) : 0<sideMass j f₁ a :=
    (V0808InitialHeldSideMass.actual j f₁ rf.unitSmooth.continuous rf.unitPos hC₁ hb₁ hEnv₁ a).2
  have hUnit : (densityLaw (vol d n) f₁).map (split j)=ν ⊗ₘ κ₁ := by
    rw [←rf.unitLaw]
    exact rf.unitSplit
  have hUpper := side_identify j Γ ν f rf.fullSmooth.continuous rf.fullPos
    hC hb hEnv rf.fullLaw κ₁ β rf.fullSplit
  have hPosition := V0808InitialHeldUnitPosition.actual j f₁ rf.unitSmooth.continuous rf.unitPos
    hC₁ hb₁ hEnv₁ (fun a x=>(hRow a x).1) ν κ₁ hUnit
  obtain ⟨_,hPrior⟩ := V0808InitialHeldUnitRows.actual j f₁ rf.unitSmooth.continuous rf.unitPos
    hC₁ hb₁ hEnv₁
  rw [rf.sideMarginal]
  filter_upwards [hUpper,hPosition] with a hU hP
  let κ := prior j f₁ a
  let F := normalized j f a
  let L := relative j f₁ a (J a) β
  let A₀ := retainedA j f₁ a (J a)
  let g := fun z : S=>Real.exp (-J a z.1)*stdDensity z.2*Real.exp (L z)
  have hκ (x : X) : κ x=densityLaw V (fun s=>f₁ (restore j (a,(x,s)))/row j a f₁ x) :=
    hPrior a x
  let : IsMarkovKernel κ := by unfold κ prior;infer_instance
  have hHi : sideLaw j f a=R.condKernel a ⊗ₘ observe κ β :=
    hU.symm.trans (sectional R κ₁ β a)
  have hObs (x : X) : observe κ β x=retainedLaw (κ x) β := observe_apply κ β x
  have hCont := V0808InitialCanonicalUpperContinuous.actual j a f₁ rf.unitSmooth.continuous rf.unitPos
    hC₁ hb₁ hEnv₁ κ hβ (hB₁ a) (fun x=>(hRow a x).2) hκ (J a)
  have hMarg : R.condKernel a=densityLaw V (fun x=>Real.exp (A₀ x-J a x)) := by
    have hMargEq : (fun x=>row j a f₁ x/sideMass j f₁ a)=(fun x=>Real.exp (A₀ x-J a x)) := by
      funext x
      change _=Real.exp (Real.log (row j a f₁ x/sideMass j f₁ a)+J a x-J a x)
      rw [add_sub_cancel_right,Real.exp_log (div_pos (hRow a x).2 (hB₁ a))]
    rw [←hMargEq]
    exact hP
  have mA : Measurable A₀ := (((hCont.2.1.measurable.div_const _).log).add (hJ a).measurable)
  have hHaar := V0808InitialCanonicalUpperHaar.actual κ (observe κ β) hβ hObs
    (J a) A₀ (hJ a).measurable mA hCont.2.2.measurable
  let V₂ : Measure S := Measure.prod (volume : Measure X) (volume : Measure X)
  have hDensity : densityLaw V₂ F=densityLaw V₂ g := by
    change sideLaw j f a=_
    rw [hHi,hMarg]
    exact hHaar
  have hContF : Continuous F :=
    (rf.fullSmooth.continuous.comp (continuous_fst.prodMk
      (continuous_const.add ((rootLift j).continuous.comp continuous_snd)))).div_const _
  have hPosF (z : S) : 0<F z := div_pos (rf.fullPos _) (rf.sideMassPos a)
  have hPosG (z : S) : 0<g z := by dsimp only [g]; positivity [stdDensity_pos z.2]
  have hEq : F=g := V0808DirectNativeAmbientFourth.density_unique V₂ F g
    hContF hCont.1 (fun z=>(hPosF z).le) (fun z=>(hPosG z).le) hDensity
  refine ⟨hHi,fun z=>(congrFun hEq z).trans (mul_assoc _ _ _),?_,slice_tail j f a hC hb (rf.sideMassPos a) hEnv⟩
  intro z
  have hLog := congrArg Real.log (congrFun hEq z)
  change Real.log (F z)=Real.log ((Real.exp (-J a z.1)*stdDensity z.2)*Real.exp (L z)) at hLog
  rw [Real.log_mul (mul_pos (Real.exp_pos _) (stdDensity_pos _)).ne' (Real.exp_pos _).ne',
      Real.log_mul (Real.exp_pos _).ne' (stdDensity_pos _).ne',Real.log_exp,Real.log_exp] at hLog
  linarith only [hLog]

end
end ColdStartV13.V0808DirectT4ClockPhysicalDensity
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockPhysicalDensity.actual_gain
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockPhysicalDensity.actual
#print axioms ColdStartV13.V0808DirectT4ClockPhysicalDensity.actual
