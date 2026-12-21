import ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaW
import ColdStartV13.VisitStackAuxiliaryFixedLengthNativeMark
import ColdStartV13.VisitNativeChronologicalBridge

namespace ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical
open Set Filter MeasureTheory InformationTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitNativeChronologicalBridge (dArray)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthHstarPayoff (readMark markRow)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.VisitCoefficientOmegaPrice (bill)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open scoped ENNReal ContDiff
noncomputable section
variable {d m h : ℕ}
local notation "X" => Space d

def displacement (E : State d m≃State d m) (v : Fin m→ℝ) (y : State d m) (z : X) :
    ArraySpace m d :=
  dArray E y (lift v z)-lift v z

def cost (E : State d m≃State d m) (v b : Fin m→ℝ) (k : Joint X→ℝ) (p : ℝ)
    (y : State d m) : ℝ≥0∞ :=
  ENNReal.ofReal (‖displacement E v (E.symm y) (observedMark k p b E y)‖^2)

theorem measurable_cost (E : State d m≃State d m) (hE : ContDiff ℝ 2 E)
    (hI : Continuous E.symm) (v b : Fin m→ℝ) (k : Joint X→ℝ)
    (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v) (p : ℝ) :
    Measurable (cost E v b k p) := by
  let f := fun y=>lift (d:=d) v (observedMark k p b E y)
  have hf : Continuous f := (lift v).continuous.comp
    (VisitStackAuxiliaryFixedLengthNativeMark.continuous_mark p b E hI k hk hkP)
  have hp : Continuous (fun y : State d m=>((0:X),f y)) := continuous_const.prodMk hf
  have hD : Continuous (fun y : State d m=>fderiv ℝ E (E.symm y)) :=
    (hE.continuous_fderiv (by norm_num)).comp hI
  have hWF : Continuous (fun y : State d m=>(fderiv ℝ E (E.symm y) ((0:X),f y)).2) :=
    continuous_snd.comp (hD.clm_apply hp)
  have hc : Continuous (fun y : State d m=>displacement E v (E.symm y) (observedMark k p b E y)) :=
    hWF.sub hf
  exact (hc.norm.pow 2).measurable.ennreal_ofReal

/-- The original W field on the same finite-p compact chart is charged
to the physical table. The geometry test is expressed on literal kept
raw states and uses that point's true conditional momentum mark. -/
theorem actual (C : Data d) (H : C.H=h+1) (step : ℕ) {t : ℝ} (ht : t∈Icc 0 (1/2))
    (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H) (E : State d (M C.p h)≃State d (M C.p h))
    (hE : ContDiff ℝ 2 E) (hI : Continuous E.symm)
    (k : ℝ→Joint X→ℝ) (hk : ∀ p,10≤p→ContDiff ℝ 2 (k p)) (hkP : ∀ p,10≤p→∀v,0<k p v)
    (hLaw : ∀ p,10≤p→(momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p)) (v : ℝ→ℝ→Fin (M C.p h)→ℝ)
    (P : ℝ≥0∞) (hP : P≠⊤)
    (hW : ∀ s∈Icc (0:ℝ) (1/16),∀ p,10≤p→∀ x (y : ArraySpace (Total C.p C.H+1) d),
      ENNReal.ofReal (‖displacement E (v s p) (take H (x,y))
        (readMark C (Λ.condKernel x) ζ s p y)‖^2)≤
        P*weighted t (fun j=>markRow C t u (Λ.condKernel x) x ζ s p j y)) :
    (∫⁻ s,∫⁻ p,let q := max 10 p
        let b := column (H ▸ ζ : Reduction C.p (h+1)) s q
        ∫⁻ y,cost E (v s q) b (k q) q y ∂observed Λ ζ s q H E
      ∂bracketMeasure C.L ∂ClockSurvivalTablePrice.survivalMeasure d step)≤P*bill C step Λ ν Ipos := by
  let G := fun s p=>cost E (v s p) (column (H ▸ ζ : Reduction C.p (h+1)) s p) (k p) p
  apply VisitStackAuxiliaryFixedLengthOmegaW.actual C H step ht u Λ ν hKL Ipos ζ E
    hE.continuous.measurable P hP G
  · intro s _hs p hp
    exact measurable_cost E hE hI _ _ (k p) (hk p hp) (hkP p hp) p
  · intro s hs p hp
    have hRead := VisitStackAuxiliaryFixedLengthNativeMark.at_keep Λ C.p1 ζ H hs hp E
      (k p) (hk p hp) (hkP p hp) (hLaw p hp)
    filter_upwards [hRead] with x hx
    intro y
    dsimp only [G,cost]
    rw [E.symm_apply_apply,hx y]
    exact hW s hs p hp x y

end
end ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical.measurable_cost
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical.actual
