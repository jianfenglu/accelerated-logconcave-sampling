import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHeldScoreFinite
import ColdStartV13.V0808InitialHeldPaidRead
import ColdStartV13.V0808OldPositionFisher

/-! The actual ambient held high-position mark is globally L²/L¹ on
the original selected Γ. The held side divisor can be any positive
constant in the differentiated coordinate, including the original
side mass, without changing the mark or its law. -/
namespace ColdStartV13.V0808InitialActualHighHeldIntegrable
open Set Filter Finset MeasureTheory ProbabilityTheory WithLp InformationTheory
open scoped ENNReal Gradient
open ColdStartV13.VisitArrayConditioning (Space lift)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff)
open ColdStartV13.VisitSparePhysical (basis precisionGain observedColumn)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitFullArrayChart (replaceRow)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential)
open ColdStartV13.FisherHeatPointwise (logDensity)
open ColdStartV13.V0808InitialRawPhase (rawRead rawRead_meas on_chart)
open ColdStartV13.V0808ZeroClockProduct (momentum)
open ColdStartV13.V0808InitialRawMomentumBudget (continuous_momentum)
open ColdStartV13.V0808InitialSourceScoreMatch (score)
open ColdStartV13.V0808InitialHEBRootProduct (pricedRead rootOnly zeroLocal)
open ColdStartV13.V0808InitialFixedArrayPosition (held)
open ColdStartV13.V0808InitialThinFalsePrice (paid)
open ColdStartV13.V0808DirectPhysicalSquarePrice (scoreEnergy)
open ColdStartV13.V0808SharpPositionDensity (position)
open ColdStartV13.V0808ZeroClockPosition (compact)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => X×(X×X)

theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ) (hist : ℕ→ℝ×ℝ)
    (step H nw time : ℕ) (g₁ g₂ : ℝ) (paths : Fin nw→List (Edge C.p)) (hpaths : Function.Injective paths)
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv (phaseLaw C.frame depth ξ hist (step+1)) (ν.prod (stdGaussian X))≠⊤)
    {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y) :
    let Λ := phaseLaw C.frame depth ξ hist (step+1)
    let β := precisionGain p
    let ρ := momentumObservedLaw Λ β (√(1-β^2))
    let n := (paddedRows C.p H nw g₁ g₂).length
    let j := Fin.last n
    let R := lift (d:=d) (basis (0:Fin (n+1)))
    let b := observedColumn (spareCompletion (reduced (paddedCoeff C.p H nw g₁ g₂) rootOnly)) j β
    let P := gibbs (scaledPotential C.U C.a)
    ρ.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    ∀ E : State d (n+1)≃State d (n+1),
      (∀y,E y=replaceRow R (fun x z=>initialMomentumAt C.frame C.p1 ((2*t,x),z)) y) →
      let Γ := (rawLaw C.frame depth ξ hist step H nw time g₁ g₂ paths rootOnly p).map E
      let f := obs E (raw k b)
      ∀ B : State d (n+1)→ℝ, (∀ᵐ Y ∂Γ,0<B Y) →
        let U := fun Y : State d (n+1)=>
          gradient (held P (1-t^2) (t • R.adjoint) f Y.2 (readBlock j Y.2) (B Y)) Y.1
        MemLp U 2 Γ ∧ Integrable U Γ := by
  intro Λ β ρ n j R b P hK E he Γ f B hB U
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  let ζ : Fin n→ℝ := rootOnly
  let μ := rawLaw C.frame depth ξ hist step H nw time g₁ g₂ paths ζ p
  let s := sampleLength (1/16) g₁ g₂
  let L : Q→X := fun q=>paid C t s q.1 q.2.1 q.2.2
  let J₀ := fun x=>-logDensity P 1 x
  let old := score k J₀ ∘ (rawRead b ∘ E.symm)
  let Z := momentum k β ∘ (rawRead b ∘ E.symm)
  let r := fun Y : State d (n+1)=>((E.symm Y).1,(readBlock 0 (E.symm Y).2,Z Y))
  have hζ (i : Fin n) : 0≤ζ i∧ζ i≤1 := by
    unfold ζ rootOnly
    split_ifs <;> norm_num
  let : IsFiniteMeasure μ := VisitNativeObservedMoment.finite_of_moment
    (VisitNativeObservedMoment.actual_raw_moment C.frame depth hξ hist step H nw time C.p1
      g₁ g₂ paths hpaths ζ (fun i=>(hζ i).1) (fun i=>(hζ i).2) hp)
  let : IsFiniteMeasure Γ := Measure.isFiniteMeasure_map μ E
  obtain ⟨_,_,_,_,_,_,_,_,_,hE,hEi⟩ :=
    V0808InitialPositionSelectedChart.actual C ht (0:Fin (n+1)) E he
  have mRead : Measurable (rawRead b ∘ E.symm) := (rawRead_meas b).comp hEi.continuous.measurable
  have hOldPres : MeasurePreserving (rawRead b ∘ E.symm) Γ ρ :=
    ⟨mRead,on_chart C.frame depth ξ hist step H nw time C.p1 g₁ g₂ paths hpaths ζ
      (fun i=>(hζ i).1) (fun i=>(hζ i).2) hp k hk hK E hE.continuous hEi.continuous⟩
  have hOldBase : MemLp (position (compact k) J₀) 2 ρ :=
    (V0808OldPositionFisher.actual C depth ξ hist step hp k hk hkP hK).1
  have hOldBase' : MemLp (score k J₀) 2 ρ :=
    (memLp_congr_ae (ae_of_all ρ (V0808InitialSourceScoreMatch.absolute_eq k hk hkP J₀))).1 hOldBase
  have hOld : MemLp old 2 Γ := hOldBase'.comp_measurePreserving hOldPres
  obtain ⟨mL,hPaid⟩ := V0808InitialHeldFalsePriceRead.actual C depth hξ hist step H nw time g₁ g₂
    paths hpaths ht hp k hk hkP hK E he
  have hU : U=ᵐ[Γ] fun Y=>old Y+L (r Y) := (hPaid B hB).1
  have mZ : Measurable Z := (continuous_momentum k hk hkP β).measurable.comp mRead
  have mR : Measurable r := (measurable_fst.comp hEi.continuous.measurable).prodMk
    (((readBlock (d:=d) (0:Fin (n+1))).continuous.measurable.comp
      (measurable_snd.comp hEi.continuous.measurable)).prodMk mZ)
  have hFin : (∫⁻ x,scoreEnergy C t Λ (zeroLocal C.p C.H) s x p ∂Λ.fst)<⊤ :=
    V0808InitialHeldScoreFinite.actual C depth hξ hist step H nw time g₁ g₂ paths hpaths
      ν hKL ht hp k hk hkP hK E hE.continuous hEi.continuous
  have hCap := (V0808DirectHeldFalseSquare.fixed C ht Λ s hp).trans_lt hFin
  have hRead := V0808DirectAnyHeightRead.actual C.frame depth hξ hist step H nw C.H time
    C.p1 g₁ g₂ paths hpaths hp k hk hkP hK E hE.continuous hEi.continuous
    (fun q=>ENNReal.ofReal (‖L q‖^2)) (mL.norm.pow_const 2).ennreal_ofReal
  have hSq : (∫⁻ y,ENNReal.ofReal (‖L (r y)‖^2) ∂Γ)<⊤ := hRead.trans_lt hCap
  have mLag : AEStronglyMeasurable (fun y=>L (r y)) Γ := (mL.comp mR).aestronglyMeasurable
  have hLag : MemLp (fun y=>L (r y)) 2 Γ := (memLp_two_iff_integrable_sq_norm mLag).2
    ⟨mLag.norm.pow 2,(hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _=>sq_nonneg _)).mpr hSq⟩
  have hSum : MemLp (fun Y=>old Y+L (r Y)) 2 Γ := hOld.add hLag
  have hU₂ : MemLp U 2 Γ := (memLp_congr_ae hU).2 hSum
  exact ⟨hU₂,hU₂.integrable (by norm_num)⟩
end
end ColdStartV13.V0808InitialActualHighHeldIntegrable
#assert_standard_axioms ColdStartV13.V0808InitialActualHighHeldIntegrable.actual
#print axioms ColdStartV13.V0808InitialActualHighHeldIntegrable.actual
