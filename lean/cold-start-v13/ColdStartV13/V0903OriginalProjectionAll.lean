import ColdStartV13.V0903QuantitativeOriginalProjection
import ColdStartV13.V0903SeedOriginalProjection

/-! Source-only handoff. The arithmetic is a single common tariff for the
seed and positive scheduled histories; no numeric theorem of either is restated
as a premise. Both branches use the same original chart, length law and actual
refreshed next signed pairing. -/
namespace ColdStartV13.V0903OriginalProjectionAll
open Set Real MeasureTheory ProbabilityTheory InformationTheory
open ClockScheduledHstarPrice (Data)
open VisitArrayConditioning (Space)
open VisitTerminalAllNodeTape (B)
open VisitTerminalFullArrayPack (native pack right_inv)
open VisitEdropNativeImpulseMap (chartMap)
open VisitSubarrayCoordinates (spareCompletion)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open V0903TimeUnitEndpoint (unit)
open V0903TimeOriginalFamily (fill)
open VisitStackAuxiliaryFullLabels (M)
open VisitNativeAncestralDensity (State vol)
open VisitJointPhaseWhite (Joint)
open VisitAmbientGainPDE (raw)
open VisitChartContinuity (obs)
open VisitLengthDensity (lo hi)
open RelativeDeBruijn (densityLaw)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open KineticLengthHistoryLaw RandomLengthDisintegration
open KineticActualHistoryAveraging KineticCanonicalFisherHistory ComparisonEntropySchedule
open GibbsCurvature (gibbs scaledPotential)
open GaussianConvolution (smoothedPotential)
open HeatTail (heatLaw)
open V0903QuantitativeTerminalMeans (full)
open V0903QuantitativeRefresh (after)
open V0903QuantitativePricePolynomial (coeff)
open V0903QuantitativeOriginalProjection (qCost)
open V0106NativeSourceEntropy (prior_probability physical_heat_target)
open VisitImpulseNativeRootAvLog (ref)
open VisitImpulseClockQEnvelope (qEnvelope)
open PhysicalLengthReplay (seedLaw)
open scoped ENNReal ContDiff

noncomputable section

def polynomialL (B₀ : ℕ) (L : ℝ) : ℝ :=
  V0903SeedAssembleTariff.coef L + 655360*coeff B₀ L

def polynomialQ (B₀ : ℕ) (q : ℝ) : ℝ :=
  V0903SeedAssembleTariff.clock (qEnvelope q⁻¹).toReal +
    4*coeff B₀ (120*q⁻¹^3)*(qCost q).toReal

private theorem magnify {A N C M P P' Q Q' x a t : ℝ}
    (hx : 0≤x) (ht : 0≤t) (hp : P≤P') (hq : Q≤Q')
    (h : (A-C)-M/8-P*x-Q*sqrt a*t≤N-C) :
    (A-C)-M/8-P'*x-Q'*sqrt a*t≤N-C := by
  have h₁ := mul_le_mul_of_nonneg_right hp hx
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq (sqrt_nonneg a)) ht
  linarith only [h,h₁,h₂]

private theorem reflect {p h d : ℕ} (E : B p h d≃B p h d)
    (he : ContDiff ℝ 3 (native E)) : ContDiff ℝ 3 E := by
  let P := pack p h d
  let I := VisitTerminalFullArrayPack.fill p h d
  have read (u : B p h d) : P (I u)=u := DFunLike.congr_fun (right_inv p h d) u
  have ident : (E : B p h d→B p h d)=P ∘ (native E) ∘ I := by
    funext u
    change E u=P (native E (I u))
    exact ((VisitTraceExtension.read_replace P I (right_inv p h d) E (I u)).trans
      (congrArg E (read u))).symm
  rw [ident]
  exact P.contDiff.comp (he.comp I.contDiff)

private theorem phase_momentum_nonneg {d : ℕ} (D : Data d)
    (history : ℕ→ℝ×ℝ) (step : ℕ) :
    let h := D.H-1
    let ξ := Precision.ξ D.A D.k D.κ
    let V := ModerateInitializationEntropy.J (scaledPotential D.U D.a)
    0≤sourceMomentumEntropy D.frame h ξ (step+1) (gibbs V) (pastLengths (step+1) history) := by
  intro h ξ V
  let : IsProbabilityMeasure (ref D) := prior_probability D
  have hp : 0<ξ := (VisitPostChartClockRank.parameters D.hA (zero_le_one.trans D.hk) D.hku).2.1
  have m := (VisitTerminalScheduledSourceEntropy.actual D.frame h hp history step (ref D)).2
  change 0≤(klDiv (phaseLaw D.frame h ξ history (step+1))
    ((heatLaw (ref D) 1).prod (stdGaussian (Space d)))).toReal -
      (klDiv (phaseLaw D.frame h ξ history (step+1)).fst (heatLaw (ref D) 1)).toReal at m
  rw [physical_heat_target D] at m
  unfold sourceMomentumEntropy sourcePhaseEntropy sourcePositionEntropy
  rw [pastKernel_eq_frozenPhase]
  exact m

set_option maxHeartbeats 1600000 in
/-- The original (project): one normalized manuscript potential, one
true whole-tree chart and one actual length/precision-averaged inequality,
for the Gaussian initialization and every positive scheduled history. -/
theorem actual : ∃ Amin B₀ : ℕ,∀ {d : ℕ} [Nontrivial (Space d)] (D : Data d),
  Amin≤D.A → 0<d → D.U 0=0 → (∀x,D.U 0≤D.U x) →
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let ε:=Precision.ε₀ D.A D.k
    let W:=scaledPotential D.U D.a
    let prior:=gibbs W
    let _ : IsProbabilityMeasure prior:=prior_probability D
    let V:=ModerateInitializationEntropy.J W
    let J₁:=smoothedPotential prior (sqrt (1-(1/2:ℝ)^2))
    let η:=physicalCoeffs (unit D.p h)
    ∃ E:B D.p h d≃B D.p h d,⇑(native E)=chartMap D.frame 0 0 ∧
      ∀ (hist:ℕ→ℝ×ℝ) (j:ℕ),
        let Λ:=phaseLaw D.frame h ξ hist j
        let _ :IsProbabilityMeasure Λ:=(phaseLaw_hasMoment D.frame h ξ hist j).1
        let μ:=fun s=>(fill Λ (spareCompletion (η s))).map (native E)
        let k:=pastLengths j hist
        let a:=fun s:ℝ=>(k,s)
        let k':=fun s:ℝ=>appendScalar j (a s)
        let M':=(D.maximum j Λ).toReal
        let T:=M'+canonicalFisher D.frame h ξ V j k+ξ*sourceMomentumEntropy D.frame h ξ j (gibbs V) k+ε^2
        let R:=sourceRegularizer D.frame h ξ V (1/32) j k
        let G:=(∫s,(preNoiseEntropy D.frame h ξ prior j (a s)).toReal ∂lengthScalarLaw)-
          (∫s,(sourcePhaseEntropy D.frame h ξ (j+1) (gibbs V) (k' s)).toReal ∂lengthScalarLaw)
        let Cnow:=after D h ξ j k
        let N:=fun s=>after D h ξ (j+1) (k' s)
        ∃ old:Joint (Space d)→ℝ,ContDiff ℝ 2 old ∧ (∀x,0<old x) ∧
          let f:=fun s=>obs (native E) (raw old (spareCompletion (η s)))
          let A:=fun s=>full D.L (μ s) (f s) J₁ (η s)
          (∀s∈Ioo lo hi,μ s=densityLaw (vol d (M D.p h)) (f s)) ∧
          Integrable A lengthScalarLaw ∧ Integrable N lengthScalarLaw ∧
          ((∫s,A s ∂lengthScalarLaw)-Cnow)-M'/8-
            polynomialL B₀ D.L*(R+G+ε^2)-polynomialQ B₀ D.q*sqrt D.a*T≤
              (∫s,N s ∂lengthScalarLaw)-Cnow := by
  obtain ⟨mP,B₀,pos⟩:=V0903QuantitativeOriginalProjection.actual
  obtain ⟨mS,seed⟩:=V0903SeedOriginalProjection.actual
  refine ⟨max mP mS,B₀,?_⟩
  intro d _ D hA hd h0 hm h ξ ε W prior iπ V J₁ η
  let : IsProbabilityMeasure (ref D) := iπ
  obtain ⟨E,eE,past⟩:=pos D ((le_max_left _ _).trans hA) hd
  obtain ⟨E',⟨J,rfl⟩,rows,jets,_⟩:=V0903TimeOriginalFamily.all_times D
  have eJ : ⇑(native J)=chartMap D.frame 0 0 :=
    V0903SelectedChart.actual D.frame D.p1 0 0 _ J rfl (rows 0 0)
  have e : native E=native J := Equiv.ext (fun x=>congrFun (eE.trans eJ.symm) x)
  have nE : ContDiff ℝ 3 (native E) := e.symm ▸ jets.1
  have nI : ContDiff ℝ 3 (native E).symm := e.symm ▸ jets.2.1
  have de : ContDiff ℝ 3 E := reflect E nE
  have di : ContDiff ℝ 3 E.symm := reflect E.symm nI
  have Lpos : 0≤(D.L:ℝ) := by positivity
  have qp : 0≤655360*coeff B₀ D.L := mul_nonneg (by norm_num) (V0903QuantitativePricePolynomial.coeff_nn B₀ Lpos)
  have qs : 0≤V0903SeedAssembleTariff.coef D.L := by unfold V0903SeedAssembleTariff.coef; positivity
  have qpos : 0≤4*coeff B₀ (120*D.q⁻¹^3)*(qCost D.q).toReal :=
    mul_nonneg (mul_nonneg (by norm_num) (V0903QuantitativePricePolynomial.coeff_nn B₀
      (mul_nonneg (by norm_num) (pow_nonneg (inv_nonneg.mpr D.frame.q_pos.le) _)))) ENNReal.toReal_nonneg
  have qseed : 0≤V0903SeedAssembleTariff.clock (qEnvelope D.q⁻¹).toReal := by
    unfold V0903SeedAssembleTariff.clock
    exact mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  have hξ : 0≤ξ := (VisitPostChartClockRank.parameters D.hA (zero_le_one.trans D.hk) D.hku).2.1.le
  refine ⟨E,eE,?_⟩
  intro hist j
  cases j with
  | zero =>
    intro Λ _ μ k a k' M' T R G Cnow N
    obtain ⟨rows, m0, _, iA, iN, cost⟩:=seed D ((le_max_right _ _).trans hA) h0 hm hist E de di
      (unit D.p h) J₁
    have hM : M'=0 := m0
    let I:=canonicalFisher D.frame h ξ V 0 k
    have i : 0≤I := canonicalFisher_nonneg _ _ _ _ _ _
    obtain ⟨_,_,_,debit⟩:=V0903SeedTargetEntrance.actual D h0 hm h ξ k
    have hR : 0≤R := by
      change I=131072*R at debit
      linarith only [i,debit]
    have hK : ξ*sourceMomentumEntropy D.frame h ξ 0 (gibbs V) k=0 := by
      change I=131072*((1/32:ℝ)^2/128*I+ξ*sourceMomentumEntropy D.frame h ξ 0 (gibbs V) k) at debit
      nlinarith only [debit]
    have eT : T=I+ε^2 := by
      change M'+I+ξ*sourceMomentumEntropy D.frame h ξ 0 (gibbs V) k+ε^2=I+ε^2
      rw [hM,hK,zero_add,add_zero]
    have hh : h≤D.k := (Nat.sub_le _ _).trans (show D.H≤D.k from Nat.div_le_self _ _)
    have hG : 0≤G := V0903OriginalOutputIntegral.gap_nonnegative D h hist 0
      (V0106SeedEntropy.seed_preNoise_finite D hh ξ h0 hm k)
    refine ⟨fun _=>1,contDiff_const,fun _=>zero_lt_one,?_⟩
    intro f A
    refine ⟨?_,iA,iN,?_⟩
    · intro s hs
      have hs' : s∈Icc (0:ℝ) (1/16) :=
        ⟨by have l : (1/32:ℝ)<s := hs.1; linarith,hs.2.le⟩
      exact (rows s hs').1
    · rw [eT]
      exact magnify (add_nonneg (add_nonneg hR hG) (sq_nonneg ε)) (add_nonneg i (sq_nonneg ε))
        (le_add_of_nonneg_right qp) (le_add_of_nonneg_right qpos) cost
  | succ step =>
    intro Λ _ μ k a k' M' T R G Cnow N
    obtain ⟨old,he,hp,hOld,iA,iN,cost⟩:=past hist step
    let I:=canonicalFisher D.frame h ξ V (step+1) k
    let K:=sourceMomentumEntropy D.frame h ξ (step+1) (gibbs V) k
    have hI : 0≤I := canonicalFisher_nonneg _ _ _ _ _ _
    have hK : 0≤K := phase_momentum_nonneg D hist step
    have hR : 0≤R := add_nonneg (mul_nonneg (by norm_num) hI) (mul_nonneg hξ hK)
    have hT : 0≤T := add_nonneg
      (add_nonneg (add_nonneg ENNReal.toReal_nonneg hI) (mul_nonneg hξ hK)) (sq_nonneg ε)
    have hG : 0≤G := V0903QuantitativeRefreshActual.heat_nonnegative D hist step
    refine ⟨old,he,hp,hOld,iA,iN,?_⟩
    exact magnify (add_nonneg (add_nonneg hR hG) (sq_nonneg ε)) hT
      (le_add_of_nonneg_left qs) (le_add_of_nonneg_left qseed) cost

end
end ColdStartV13.V0903OriginalProjectionAll

#assert_standard_axioms ColdStartV13.V0903OriginalProjectionAll.actual
#print axioms ColdStartV13.V0903OriginalProjectionAll.actual
