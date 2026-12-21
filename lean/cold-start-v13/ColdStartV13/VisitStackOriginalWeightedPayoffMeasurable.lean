import ColdStartV13.VisitStackAuxiliaryFixedLengthDensity
import ColdStartV13.VisitStackAuxiliaryBPAmbientScoreCore
import ColdStartV13.VisitStackAuxiliaryBPNativeShear

namespace ColdStartV13.VisitStackOriginalWeightedPayoffMeasurable
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitTerminalAllNodeTape (B)
open ColdStartV13.VisitTerminalFullArrayPack (native)
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack shearAmbient)
open scoped ENNReal ContDiff
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m

/-- Only the physical radius is inverted in the norm of the array
component; the spatial component uses the actual unweighted X norm. -/
def cost (T : A≃L[ℝ]A) (K : S→(S→L[ℝ]ℝ)) (y : S) : ℝ≥0∞ :=
  ENNReal.ofReal (‖(toDual ℝ X).symm ((K y).comp (inl ℝ X A))‖^2+
    ‖T.symm ((toDual ℝ A).symm ((K y).comp (inr ℝ X A)))‖^2)

theorem measurable_cost (T : A≃L[ℝ]A) (E : S≃S) (hI : Continuous E.symm)
    (F₁ F₀ : S→ℝ) (h₁ : ContDiff ℝ 2 F₁) (h₀ : ContDiff ℝ 2 F₀) :
    Measurable (cost T (fun y=>fderiv ℝ F₁ y-fderiv ℝ F₀ (E.symm y))) := by
  let K : S→(S→L[ℝ]ℝ) := fun y=>fderiv ℝ F₁ y-fderiv ℝ F₀ (E.symm y)
  have hK : Continuous K := (h₁.continuous_fderiv (by norm_num)).sub
    ((h₀.continuous_fderiv (by norm_num)).comp hI)
  have hX : Continuous (fun y : S=>(toDual ℝ X).symm ((K y).comp (inl ℝ X A))) :=
    (toDual ℝ X).symm.continuous.comp (hK.clm_comp continuous_const)
  have hA : Continuous (fun y : S=>T.symm ((toDual ℝ A).symm ((K y).comp (inr ℝ X A)))) :=
    T.symm.continuous.comp ((toDual ℝ A).symm.continuous.comp (hK.clm_comp continuous_const))
  exact ((hX.norm.pow 2).add (hA.norm.pow 2)).measurable.ennreal_ofReal

/-- Borel actual weighted correction on the original selected preshear:
the upper relative density is the true finite-length Haar push through
that very preshear followed by the literal root shear. No fresh density
or separately selected likelihood/differential is used. -/
theorem actual {grid H h : ℕ} (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (hg : 1≤grid)
    (ζ : Reduction grid H) (hH : H=h+1) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k)
    (E₀ : B grid h d≃B grid h d) (hInv : Continuous (native E₀).symm)
    (hPost : ContDiff ℝ 3 (native (E₀.trans (shearPack (1/2)))))
    (hPostInv : ContDiff ℝ 3 (native (E₀.trans (shearPack (1/2)))).symm)
    (J₀ J₁ : X→ℝ) (hJ₀ : ContDiff ℝ 2 J₀) (hJ₁ : ContDiff ℝ 2 J₁)
    (T : ArraySpace (M grid h) d≃L[ℝ]ArraySpace (M grid h) d) :
    let b := column (hH ▸ ζ : Reduction grid (h+1)) s p
    let g := obs (native (E₀.trans (shearPack (1/2)))) (raw k b)
    let F₁ := VisitStackAuxiliaryBPAmbientScore.rel g J₁ ∘ shearAmbient (p:=grid) (h:=h) (1/2)
    let F₀ := VisitStackAuxiliaryBPNativeRawCovector.rel J₀ k b
    Measurable (cost T (fun y=>fderiv ℝ F₁ y-fderiv ℝ F₀ ((native E₀).symm y))) := by
  intro b g F₁ F₀
  let S₀ := State d (M grid h)
  let A₀ := ArraySpace (M grid h) d
  have hg₁ : ContDiff ℝ 2 g ∧ (∀v,0<g v) :=
    (VisitStackAuxiliaryFixedLengthDensity.actual Λ hg ζ hH hs hp k hk hkP hLaw
      (native (E₀.trans (shearPack (1/2)))) hPost hPostInv).2
  have hg₀ := raw_jets k hk hkP b
  have hGauss : ContDiff ℝ 2 (fun y : A₀=>Real.log (stdDensity y)) :=
    stdDensity_contDiff.log (fun y=>(stdDensity_pos y).ne')
  let L : S₀→L[ℝ]S₀ := ((fst ℝ X A₀)+(1/2:ℝ) •
    VisitNativeTraceRead.peek (slot (p:=grid) (h:=h) none)).prod (snd ℝ X A₀)
  have h1 : ContDiff ℝ 2 F₁ := by
    change ContDiff ℝ 2 ((fun y : S₀=>Real.log (g y)+J₁ y.1-Real.log (stdDensity y.2)) ∘ L)
    exact (((hg₁.1.log (fun y=>(hg₁.2 y).ne')).add (hJ₁.comp contDiff_fst)).sub
      (hGauss.comp contDiff_snd)).comp L.contDiff
  have h0 : ContDiff ℝ 2 F₀ := by
    change ContDiff ℝ 2 (fun y : S₀=>Real.log (raw k b y)+J₀ y.1-Real.log (stdDensity y.2))
    exact ((hg₀.1.log (fun y=>(hg₀.2 y).ne')).add (hJ₀.comp contDiff_fst)).sub
      (hGauss.comp contDiff_snd)
  exact measurable_cost T (native E₀) hInv F₁ F₀ h1 h0

end
end ColdStartV13.VisitStackOriginalWeightedPayoffMeasurable
#print axioms ColdStartV13.VisitStackOriginalWeightedPayoffMeasurable.measurable_cost
#print axioms ColdStartV13.VisitStackOriginalWeightedPayoffMeasurable.actual
