import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitNativeObservedMoment
import ColdStartV13.V0808DirectAnyHeightRead
import ColdStartV13.V0808InitialMomentumOnChart
import ColdStartV13.V0808InitialHeldScoreGrowth

/-! Qualitative finiteness of the full two-sign score square under the
original selected schedule. The proof works at each finite precision
and never imports an estimate at zero length. -/
namespace ColdStartV13.V0808InitialHeldScoreFinite
open Set Filter Finset MeasureTheory ProbabilityTheory WithLp InformationTheory
open scoped ENNReal BigOperators
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff)
open ColdStartV13.VisitSparePhysical (precisionGain observedColumn)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.V0808InitialRawPhase (rawRead rawRead_meas)
open ColdStartV13.V0808ZeroClockProduct (momentum)
open ColdStartV13.V0808InitialRawMomentumBudget (continuous_momentum)
open ColdStartV13.V0808InitialHEBRootProduct (pricedRead rootOnly zeroLocal)
open ColdStartV13.V0808DirectPhysicalSquarePrice (scoreEnergy)
open ColdStartV13.V0808InitialHeldScoreIdentity (square)
open ColdStartV13.V0808InitialHeldScoreGrowth (scalar square_eq)
noncomputable section

private theorem norm_memLp {Y : Type*} [NormedAddCommGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {ρ : Measure Y} (hρ : HasMoment ρ) : MemLp (fun y : Y=>‖y‖) 2 ρ := by
  obtain ⟨a,ha,hInt⟩ := hρ
  have hId : MemLp (id : Y→Y) 2 ρ := by
    apply (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).2
    refine (hInt.const_mul a⁻¹).mono' (continuous_norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun y=>?_)
    change ‖‖y‖^2‖≤a⁻¹*Real.exp (a*‖y‖^2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      ‖y‖^2 = a⁻¹*(a*‖y‖^2) := by rw [←mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (inv_nonneg.mpr ha.le)
  exact hId.norm

variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => X×(X×X)

theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ) (hist : ℕ→ℝ×ℝ)
    (step H nw time : ℕ) (g₁ g₂ : ℝ) (paths : Fin nw→List (Edge C.p)) (hpaths : Function.Injective paths)
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv (phaseLaw C.frame depth ξ hist (step+1)) (ν.prod (stdGaussian X))≠⊤)
    {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p) (k : Joint X→ℝ)
    (hk : ContDiff ℝ 2 k) (hkP : ∀ y,0<k y) :
    let Λ := phaseLaw C.frame depth ξ hist (step+1)
    letI := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
    let β := precisionGain p
    let ρ := momentumObservedLaw Λ β (√(1-β^2))
    let n := (paddedRows C.p H nw g₁ g₂).length
    let s := sampleLength (1/16) g₁ g₂
    ρ.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    ∀ (E : State d (n+1)≃State d (n+1)), Continuous E → Continuous E.symm →
      (∫⁻ x,scoreEnergy C t Λ (zeroLocal C.p C.H) s x p ∂Λ.fst)<⊤ := by
  intro Λ β ρ n s hK E hE hEi
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
  let ζ : Fin n→ℝ := rootOnly
  let η := reduced (paddedCoeff C.p H nw g₁ g₂) ζ
  let b := observedColumn (spareCompletion η) (Fin.last n) β
  let μ := rawLaw C.frame depth ξ hist step H nw time g₁ g₂ paths ζ p
  let Γ := μ.map E
  let Z := momentum k β ∘ (rawRead b ∘ E.symm)
  let J := readBlock (d:=d) (0:Fin (n+1))
  let R := fun y : State d (n+1)=>((E.symm y).1,(J (E.symm y).2,Z y))
  have hζ (i : Fin n) : 0≤ζ i∧ζ i≤1 := by
    unfold ζ rootOnly
    split_ifs <;> norm_num
  have hNative : HasMoment μ := VisitNativeObservedMoment.actual_raw_moment
    C.frame depth hξ hist step H nw time C.p1 g₁ g₂ paths hpaths ζ
    (fun i=>(hζ i).1) (fun i=>(hζ i).2) hp
  let : IsFiniteMeasure μ := VisitNativeObservedMoment.finite_of_moment hNative
  let : IsFiniteMeasure Γ := by unfold Γ;infer_instance
  have hOld : MeasurePreserving E.symm Γ μ := ⟨hEi.measurable,by
    unfold Γ
    rw [Measure.map_map hEi.measurable hE.measurable]
    rw [show (E.symm : State d (n+1)→State d (n+1)) ∘ E = id from
      funext (fun y=>E.symm_apply_apply y),Measure.map_id]⟩
  have hL0 : MemLp (fun y : State d (n+1)=>‖E.symm y‖) 2 Γ :=
    (norm_memLp hNative).comp_measurePreserving hOld
  have hLZ : MemLp Z 2 Γ := (V0808InitialMomentumOnChart.actual
    C.frame depth ξ hist step H nw time C.p1 g₁ g₂ paths hpaths ζ
    (fun i=>(hζ i).1) (fun i=>(hζ i).2) ν hKL hp k hk hkP hK E hE hEi).1
  have mZ : Measurable Z := (continuous_momentum k hk hkP β).measurable.comp
    ((rawRead_meas b).comp hEi.measurable)
  have mR : Measurable R := (measurable_fst.comp hEi.measurable).prodMk
    ((J.continuous.measurable.comp (measurable_snd.comp hEi.measurable)).prodMk mZ)
  let K := 1+‖J‖
  have hR (y : State d (n+1)) : ‖R y‖≤K*‖E.symm y‖+‖Z y‖ := by
    have hx := norm_fst_le (E.symm y)
    have hw := (J.le_opNorm (E.symm y).2).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le (E.symm y)) (norm_nonneg _))
    have hT : ‖E.symm y‖≤K*‖E.symm y‖ := by
      dsimp [K]
      nlinarith only [mul_nonneg (norm_nonneg J) (norm_nonneg (E.symm y))]
    have hW : ‖J (E.symm y).2‖≤K*‖E.symm y‖ := by
      dsimp [K]
      nlinarith only [hw,norm_nonneg (E.symm y)]
    have hK0 : 0≤K*‖E.symm y‖ := by dsimp [K]; positivity
    change max ‖(E.symm y).1‖ (max ‖J (E.symm y).2‖ ‖Z y‖)≤_
    exact max_le ((hx.trans hT).trans (le_add_of_nonneg_right (norm_nonneg _)))
      (max_le (hW.trans (le_add_of_nonneg_right (norm_nonneg _))) (le_add_of_nonneg_left hK0))
  have hq (j : Bool×Fin d) : MemLp (fun y=>scalar C t s j (R y)) 2 Γ := by
    obtain ⟨hc,L,hL,hBound⟩ := V0808InitialHeldScoreGrowth.actual C ht s j
    let cap := fun y=>L*(1+K*‖E.symm y‖+‖Z y‖)
    have hcap : MemLp cap 2 Γ := by
      have h₀ : MemLp (fun _ : State d (n+1)=>(1:ℝ)) 2 Γ := memLp_const 1
      let G : State d (n+1) → ℝ :=
        L • (((fun _ : State d (n+1) => (1:ℝ)) +
          K • (fun y : State d (n+1) => ‖E.symm y‖)) +
          (fun y : State d (n+1) => ‖Z y‖))
      have hG : MemLp G 2 Γ := ((h₀.add (hL0.const_smul K)).add hLZ.norm).const_smul L
      have he : G = cap := by
        funext y
        simp only [G,cap,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      exact he ▸ hG
    apply hcap.mono' (hc.measurable.comp mR).aestronglyMeasurable
    exact ae_of_all _ fun y=>(hBound _).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hR y]) hL)
  have hInt : Integrable (fun y=>∑ j : Bool×Fin d,(scalar C t s j (R y))^2) Γ := by
    apply integrable_finsetSum
    intro j _
    have h := (memLp_two_iff_integrable_sq_norm (hq j).aestronglyMeasurable).mp (hq j)
    simpa only [Real.norm_eq_abs,sq_abs] using h
  have hfun : square C t s = (fun q : Q => ENNReal.ofReal (∑ j : Bool×Fin d,(scalar C t s j q)^2)) :=
    funext (square_eq C t s)
  have mSq : Measurable (square C t s) := by
    rw [hfun]
    exact (Finset.measurable_sum _ (fun j _=>
      (V0808InitialHeldScoreGrowth.actual C ht s j).1.measurable.pow_const 2)).ennreal_ofReal
  have hRead := V0808DirectAnyHeightRead.actual C.frame depth hξ hist step H nw C.H time
    C.p1 g₁ g₂ paths hpaths hp k hk hkP hK E hE hEi (square C t s) mSq
  rw [V0808InitialHeldScoreIdentity.fixed C ht Λ s hp,←hRead]
  change (∫⁻ y,square C t s (R y) ∂Γ)<⊤
  rw [hfun]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _=>sum_nonneg fun _ _=>sq_nonneg _)).mp
    hInt.hasFiniteIntegral
end
end ColdStartV13.V0808InitialHeldScoreFinite
#assert_standard_axioms ColdStartV13.V0808InitialHeldScoreFinite.actual
#print axioms ColdStartV13.V0808InitialHeldScoreFinite.actual
