import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarChargeScalars
import ColdStartV13.V0808GainStarPairedMarkPrice
import ColdStartV13.V0808GainStarUpperPositionPrice
import ColdStartV13.V0808GainStarCovariancePrice
import ColdStartV13.V0808GainStarNativeB2
import ColdStartV13.V0808GainNativeWindowB2Charge
import ColdStartV13.V0808OldPositionFisher

/-! The two normal prices for the same original full-tree window.
Keep every `a` on the F price; only use a≤1 on the G price. -/
namespace ColdStartV13.V0808GainStarNormalBills
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledHstarPrice.Data (pricePolynomial)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitNativeTraceRead (atom)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitJointPhaseWhite (Joint)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808GainStarPairedMarkPrice (energy)
open V0808GainStarUpperPositionPrice (charge)
open V0808GainNativeWindowB2Charge (window)
open V0808GainUniformPhysicalTangent (uniform test)
open V0808UniformGainColumn (scaledReduction)
open V0808GainB2WholeTable.Radius (physicalRadius bounds)
open VisitPhysicalDiagonalMark (scale)
open VisitActualMatrixAdjoint (std)
open V0808GainB2IntegratedGeometry (cost spare)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ComparisonPhysicalDraws (frozenImpulse)
open ComparisonMomentStep (beforeNoiseLaw)
open V0808CanonicalOldLikelihood (canonical)
open KineticCanonicalFisherHistory (canonicalFisher)
open RandomLengthDisintegration (pastLengths)
open V0808OldPositionFisher (potential)
open V0808PaidGainHessian (prior)
open HeatTail (heatLaw)
open HeatEndpoint (isProbabilityMeasure_heatLaw)
open VisitLengthDensity (law)
open VisitLengthEnds (cutoffConstant)
open ClockSurvivalTablePrice (survivalMeasure survivalMeasure_mass_le_one)
open OuterTableColumns (bracketMeasure)
open V0808GainStarAv (tableFactor)
open V0808GainAvTail (bill)
open scoped ENNReal ContDiff
noncomputable section
variable {d : ℕ}
local notation "Z" => ℝ×ℝ

def transfer (C : Data d) (P : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (cutoffConstant C.L)*P+V0808GainTailNumerics.coeff C

def PF (C : Data d) : ℝ≥0∞ := 3*tableFactor C+transfer C (3*tableFactor C)
def PD (C : Data d) : ℝ≥0∞ := tableFactor C+transfer C (tableFactor C)
def PM (C : Data d) : ℝ≥0∞ := pricePolynomial C.q⁻¹+transfer C (pricePolynomial C.q⁻¹)
def PW (C : Data d) : ℝ≥0∞ :=
  ENNReal.ofReal (C.q⁻¹^100)*pricePolynomial C.q⁻¹+V0808GainSquareBills.A C
def PG (C : Data d) : ℝ≥0∞ := 4*(1+PD C)+2*PM C+PW C+1
def pf (C : Data d) : ℝ := (PF C).toReal
def pg (C : Data d) : ℝ := (PG C).toReal

theorem PF_finite (C : Data d) : PF C≠⊤ := by
  unfold PF transfer tableFactor VisitTerminalAllMarkOmega.charge
    pricePolynomial V0808GainTailNumerics.coeff
  repeat first
    | exact ENNReal.ofReal_ne_top
    | exact ENNReal.one_ne_top
    | apply ENNReal.add_ne_top.mpr; constructor
    | apply ENNReal.mul_ne_top
    | norm_num

theorem PG_finite (C : Data d) : PG C≠⊤ := by
  unfold PG PD PM PW transfer tableFactor VisitTerminalAllMarkOmega.charge
    pricePolynomial V0808GainSquareBills.A V0808GainSquareBills.P
    V0808GainTailNumerics.coeff
  repeat first
    | exact ENNReal.ofReal_ne_top
    | exact ENNReal.one_ne_top
    | apply ENNReal.add_ne_top.mpr; constructor
    | apply ENNReal.mul_ne_top
    | norm_num

private theorem transport_roundtrip {m n : ℕ} (f : ℕ→Type) (e : m=n) (x : f n) :
    (e ▸ ((e.symm ▸ x) : f m) : f n)=x := by
  cases e
  rfl

private theorem epsilon_eq (C : Data d) :
    (2:ℝ)^(-4*(C.L:ℝ))=(Precision.ε₀ C.A C.k)^4 := by
  rw [Precision.ε₀_dyadic C.k16 (s:=C.s) rfl]
  change (2:ℝ)^(-4*(C.L:ℝ))=(((2:ℝ)^C.L)⁻¹)^4
  have he : (((2:ℝ)^C.L)⁻¹)=(2:ℝ)^(-(C.L:ℝ)) := by
    rw [Real.rpow_neg (by norm_num : 0≤(2:ℝ)),Real.rpow_natCast]
  rw [he,←Real.rpow_mul_natCast (by norm_num : 0≤(2:ℝ)) (-(C.L:ℝ)) 4]
  ring_nf

private theorem integrate_upper (C : Data d) (μ : Measure ℝ) (hμ : μ univ≤1)
    (D M W : Z→ℝ≥0∞) (mD : Measurable D) (mM : Measurable M) (mW : Measurable W)
    (I ε T : ℝ≥0∞) (hI : I≤T) (hε : ε≤T)
    (hD : (∫⁻s,∫⁻p,D (s,p) ∂bracketMeasure C.L ∂μ)≤PD C*T)
    (hM : (∫⁻s,∫⁻p,M (s,p) ∂bracketMeasure C.L ∂μ)≤PM C*T)
    (hW : (∫⁻s,∫⁻p,W (s,p) ∂bracketMeasure C.L ∂μ)≤PW C*T) :
    (∫⁻s,∫⁻p,4*(I+D (s,p))+2*M (s,p)+W (s,p)+ε ∂bracketMeasure C.L ∂μ)≤PG C*T := by
  let ρ := bracketMeasure (C.L:ℝ)
  let : IsProbabilityMeasure ρ :=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  let G : Z→ℝ≥0∞ := fun q=>4*(I+D q)+2*M q+W q
  have mG : Measurable G :=
    ((measurable_const.mul (measurable_const.add mD)).add (measurable_const.mul mM)).add mW
  have hG := V0808GainStarChargeScalars.regular_upper μ ρ hμ measure_univ.le
    G D M W I (PD C*T) (PM C*T) (PW C*T) mD mM mW
    (ae_of_all _ fun _=>ae_of_all _ fun _=>le_rfl) hD hM hW
  have hOuter : Measurable (fun s=>∫⁻p,G (s,p) ∂ρ) := mG.lintegral_prod_right'
  change (∫⁻s,∫⁻p,G (s,p)+ε ∂ρ ∂μ)≤_
  calc
    _ = (∫⁻s,∫⁻p,G (s,p) ∂ρ ∂μ)+ε*μ univ := by
      have hInner (s : ℝ) : (∫⁻p,G (s,p)+ε ∂ρ)= (∫⁻p,G (s,p) ∂ρ)+ε := by
        rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
      simp only [hInner]
      rw [lintegral_add_left hOuter,lintegral_const]
    _≤4*(T+PD C*T)+2*(PM C*T)+PW C*T+T :=
      add_le_add (hG.trans (add_le_add (add_le_add
        (mul_le_mul' le_rfl (add_le_add hI le_rfl)) le_rfl) le_rfl))
        ((mul_le_mul' hε hμ).trans_eq (mul_one _))
    _=_ := by unfold PG; ring

set_option maxHeartbeats 1900000 in
/-- The exact readbacks from the window's jointly measurable costs are
the only inputs. Every booked cost uses the same `Γ` and both original
outer measures; the common coefficients are positive sums of the
two individual prices and require no comparison of the laws. -/
theorem actual : ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
    let h := C.H-1
    ∀ (H : C.H=h+1)
      (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ), StarMaterial C H E c →
    ∀ {ξ : ℝ},0<ξ→∀ (hist : ℕ→ℝ×ℝ) (step : ℕ)
      (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1) (F D M W : Z→ℝ≥0∞),
    Measurable D → Measurable M → Measurable W →
    let Λ := phaseLaw C.frame h ξ hist (step+1)
    letI := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
    let ν := heatLaw (prior C) 1
    let ℓ := length (hist step).1 (hist step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ hist step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (hist step).1 (hist step).2)
    let k := canonical P ℓ ξ
    let ζ₀ : Reduction C.p C.H := H.symm ▸ ζ
    let ζθ : Reduction C.p C.H := H.symm ▸ scaledReduction ζ θ
    let Γ := fun s p=>observed Λ ζθ s p H E
    let I := ENNReal.ofReal (canonicalFisher C.frame h ξ (potential C) (step+1) (pastLengths (step+1) hist))
    let ε := ENNReal.ofReal ((2:ℝ)^(-4*(C.L:ℝ)))
    let G : Z→ℝ≥0∞ := fun q=>4*(I+D q)+2*M q+W q+ε
    let T := bill C step Λ ν I
    (∀ q : Z,q.1∈Icc (0:ℝ) (1/16) →
      let p := max 10 q.2
      F q=(∫⁻y,energy C E c ζ θ k q.1 p y ∂Γ q.1 p) ∧
      D q=(∫⁻y,charge C H E c ζθ k q.1 p y ∂Γ q.1 p) ∧
      M q=(∫⁻y,V0808GainStarCovariance.covariance C H E c ζθ k q.1 p y ∂Γ q.1 p) ∧
      W q=(∫⁻y,window C H E ζ₀ θ k 1 q.1 p y ∂Γ q.1 p)) →
    ((∫⁻s,∫⁻p,F (s,p) ∂bracketMeasure C.L ∂survivalMeasure d step)≤PF C*ENNReal.ofReal C.a*T ∧
     (∫⁻s,∫⁻p,G (s,p) ∂bracketMeasure C.L ∂survivalMeasure d step)≤PG C*T) ∧
    ((∫⁻s,∫⁻p,F (s,p) ∂bracketMeasure C.L ∂law d step)≤PF C*ENNReal.ofReal C.a*T ∧
     (∫⁻s,∫⁻p,G (s,p) ∂bracketMeasure C.L ∂law d step)≤PG C*T) := by
  obtain ⟨AF,hF⟩ := V0808GainStarPairedMarkPrice.actual
  obtain ⟨AD,hD⟩ := V0808GainStarUpperPositionPrice.actual
  refine ⟨max AF AD,?_⟩
  intro d C hA h H E c hStar ξ hξ hist step ζ θ F D M W mD mM mW Λ ν ℓ P k ζ₀ ζθ Γ I ε G T hBills
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
  let : IsProbabilityMeasure ν := isProbabilityMeasure_heatLaw (prior C) 1
  have hKL := V0808GainOldEntropy.actual C.frame h hξ hist step (prior C)
  have hk := (V0808CanonicalOldLikelihood.actual C.frame h hξ hist step).2
  have hMark := hF C ((le_max_left _ _).trans hA) H E c hStar hξ hist step I ζ θ
  have hPos := hD C ((le_max_right _ _).trans hA) H E c hStar hξ hist step ζθ I
  have hCov := V0808GainStarCovariancePrice.both C H E c hStar step Λ ν hKL ζθ k hk I
  have hB2 := V0808GainStarNativeB2.paid C H E c hStar step Λ ν hKL I ζ θ k hk
  obtain ⟨_,_,hE,hInv,_,_,_⟩ := V0808GainStarNativeB2.material C H E c hStar
  have hShift : ∀y u,E (y+atom (Fin.last (physicalCount C.p h+size C.p h)) u)=
      E y+atom (Fin.last (physicalCount C.p h+size C.p h)) u := by
    obtain ⟨E₀,rfl,_,hc,ht,_⟩ := hStar
    exact (VisitTerminalFullArrayPack.actual E₀ hc ht).2.2.2.2
  have hzθ : uniform ζ₀ θ=ζθ := by
    unfold ζ₀ ζθ
    have hTransport {m n : ℕ} (e : m=n) (z : Reduction C.p n) :
        uniform (e.symm ▸ z : Reduction C.p m) θ=
          (e.symm ▸ scaledReduction z θ : Reduction C.p m) := by
      subst n
      rfl
    exact hTransport H ζ
  have hz : (H ▸ ζ₀ : Reduction C.p (h+1))=ζ :=
    transport_roundtrip (Reduction C.p) H ζ
  let sr : Fin (VisitStackAuxiliaryFullLabels.M C.p h)→ℝ := physicalRadius C.q
  let R : ArraySpace (VisitStackAuxiliaryFullLabels.M C.p h) d→L[ℝ]ArraySpace (VisitStackAuxiliaryFullLabels.M C.p h) d :=
    (scale (d:=d) sr (fun i=>(bounds C.frame i).1.ne')).toContinuousLinearMap
  have hCost (s p : ℝ) (y : State d (VisitStackAuxiliaryFullLabels.M C.p h)) :
      window C H E ζ₀ θ k 1 s p y=
        cost (std (I:=Fin d)) E R (test ζ s) (column (H ▸ ζθ : Reduction C.p (h+1)) s p)
          (k p) 1 (spare C ζθ s p) p y := by
    have hWindow := V0808GainNativeWindowB2Charge.window_eq C H E hE hInv hShift ζ₀ θ k 1 s p y
    dsimp only at hWindow
    simpa only [hzθ,hz] using hWindow
  let rhsF : Z→ℝ≥0∞ := fun q=>∫⁻y,energy C E c ζ θ k q.1 (max 10 q.2) y ∂Γ q.1 (max 10 q.2)
  let rhsD : Z→ℝ≥0∞ := fun q=>∫⁻y,charge C H E c ζθ k q.1 (max 10 q.2) y ∂Γ q.1 (max 10 q.2)
  let rhsM : Z→ℝ≥0∞ := fun q=>∫⁻y,V0808GainStarCovariance.covariance C H E c ζθ k q.1 (max 10 q.2) y ∂Γ q.1 (max 10 q.2)
  let rhsW : Z→ℝ≥0∞ := fun q=>∫⁻y,
    cost (std (I:=Fin d)) E R (test ζ q.1) (column (H ▸ ζθ : Reduction C.p (h+1)) q.1 (max 10 q.2))
      (k (max 10 q.2)) 1 (spare C ζθ q.1 (max 10 q.2)) (max 10 q.2) y ∂Γ q.1 (max 10 q.2)
  let V := fun (μ : Measure ℝ) (f : Z→ℝ≥0∞)=>∫⁻s,∫⁻p,f (s,p) ∂bracketMeasure C.L ∂μ
  have readback (μ : Measure ℝ) (hs : ∀ᵐ s ∂μ,s∈Icc (0:ℝ) (1/16))
      (f g : Z→ℝ≥0∞) (he : ∀ q : Z,q.1∈Icc (0:ℝ) (1/16)→f q=g q) :
      V μ f=V μ g :=
    lintegral_congr_ae (hs.mono (fun s hS=>lintegral_congr (fun p=>he (s,p) hS)))
  have reads (μ : Measure ℝ) (hs : ∀ᵐ s ∂μ,s∈Icc (0:ℝ) (1/16)) :
      V μ F=V μ rhsF ∧ V μ D=V μ rhsD ∧ V μ M=V μ rhsM ∧ V μ W=V μ rhsW := by
    refine ⟨readback μ hs F rhsF (fun q hq=>(hBills q hq).1),
      readback μ hs D rhsD (fun q hq=>(hBills q hq).2.1),
      readback μ hs M rhsM (fun q hq=>(hBills q hq).2.2.1),
      readback μ hs W rhsW ?_⟩
    intro q hq
    exact (hBills q hq).2.2.2.trans (lintegral_congr (hCost q.1 (max 10 q.2)))
  have fa : ENNReal.ofReal C.a≤1 := ENNReal.ofReal_le_one.mpr C.pars.2.1
  have stripA (B : ℝ≥0∞) : B*ENNReal.ofReal C.a*T≤B*T := by
    exact mul_le_mul' ((mul_le_mul' le_rfl fa).trans_eq (mul_one _)) le_rfl
  have hI : I≤T := by
    exact ((show I≤C.maximum step Λ+I from self_le_add_left _ _).trans
      (self_le_add_right _ _)).trans (self_le_add_right _ _)
  have hε : ε≤T := by
    dsimp only [ε]
    rw [epsilon_eq]
    let e := ENNReal.ofReal ((Precision.ε₀ C.A C.k)^4)
    have hS := V0808GainTailNumerics.slack C Λ ν
    have hR : ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*Data.excess Λ ν+
        ENNReal.ofReal (Precision.ε₀ C.A C.k)^2≤T := by
      change _ ≤ (C.maximum step Λ+I+
        ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*Data.excess Λ ν)+
        ENNReal.ofReal (Precision.ε₀ C.A C.k)^2
      rw [add_assoc]
      exact self_le_add_left _ _
    refine (show e≤e*(1+Data.excess Λ ν) by
      exact (mul_one e).symm.le.trans (mul_le_mul' le_rfl (self_le_add_right _ _))).trans
        (hS.trans (((mul_le_mul' fa hR)).trans_eq (one_mul _)))
  have hΩ := reads (survivalMeasure d step) (VisitCoefficientNativeOmegaTonelli.survival_support d step)
  have hAv := reads (law d step) (VisitOmegaFTC.law_ae_mem_support d step)
  have hn₁ (x y : ℝ≥0∞) : x≤x+y := self_le_add_right _ _
  have hn₂ (x y : ℝ≥0∞) : y≤x+y := self_le_add_left _ _
  have paidΩ : V (survivalMeasure d step) rhsW≤
      ENNReal.ofReal (C.q⁻¹^100*C.a)*(pricePolynomial C.q⁻¹*T) := hB2.1
  have paidAv : V (law d step) rhsW≤V0808GainSquareBills.A C*ENNReal.ofReal C.a*T :=
    hB2.2
  have bΩ : V (survivalMeasure d step) W≤PW C*T := by
    rw [hΩ.2.2.2]
    refine paidΩ.trans ?_
    have hq : 0≤C.q⁻¹ := (by norm_num : (0:ℝ)≤2).trans (V0808GainTailNumerics.two_le C)
    rw [ENNReal.ofReal_mul (pow_nonneg hq 100)]
    calc
      _=(ENNReal.ofReal (C.q⁻¹^100)*pricePolynomial C.q⁻¹)*ENNReal.ofReal C.a*T := by ring
      _≤_ := (stripA _).trans (mul_le_mul' (hn₁ _ _) le_rfl)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · change V _ F≤_
    rw [hΩ.1]
    exact hMark.1.trans (mul_le_mul' (mul_le_mul' (hn₁ _ _) le_rfl) le_rfl)
  · apply integrate_upper C (survivalMeasure d step) (survivalMeasure_mass_le_one d step)
      D M W mD mM mW I ε T hI hε
    · change V _ D≤_
      rw [hΩ.2.1]
      exact hPos.1.trans ((stripA _).trans (mul_le_mul' (hn₁ _ _) le_rfl))
    · change V _ M≤_
      rw [hΩ.2.2.1]
      exact hCov.1.trans (mul_le_mul' (hn₁ _ _) le_rfl)
    · exact bΩ
  · change V _ F≤_
    rw [hAv.1]
    exact hMark.2.1.trans (mul_le_mul' (mul_le_mul' (hn₂ _ _) le_rfl) le_rfl)
  · apply integrate_upper C (law d step) measure_univ.le D M W mD mM mW I ε T hI hε
    · change V _ D≤_
      rw [hAv.2.1]
      exact hPos.2.trans ((stripA _).trans (mul_le_mul' (hn₂ _ _) le_rfl))
    · change V _ M≤_
      rw [hAv.2.2.1]
      exact hCov.2.trans (mul_le_mul' (hn₂ _ _) le_rfl)
    · change V _ W≤_
      rw [hAv.2.2.2]
      exact paidAv.trans ((stripA _).trans (mul_le_mul' (hn₂ _ _) le_rfl))

/-- Convert the normal costs with a finite true bill to the real
integral inputs of the signed outer theorem. -/
theorem real_bounds (C : Data d) (μ : Measure ℝ) (F G : Z→ℝ≥0∞) (T : ℝ≥0∞)
    (hT : T≠⊤)
    (hF : (∫⁻s,∫⁻p,F (s,p) ∂bracketMeasure C.L ∂μ)≤PF C*ENNReal.ofReal C.a*T)
    (hG : (∫⁻s,∫⁻p,G (s,p) ∂bracketMeasure C.L ∂μ)≤PG C*T) :
    ((∫⁻s,∫⁻p,ENNReal.ofReal (F (s,p)).toReal ∂bracketMeasure C.L ∂μ)≤
      ENNReal.ofReal ((C.a*pf C)*T.toReal)) ∧
    ((∫⁻s,∫⁻p,ENNReal.ofReal (G (s,p)).toReal ∂bracketMeasure C.L ∂μ)≤
      ENNReal.ofReal (pg C*T.toReal)) := by
  have hl (z : ℝ≥0∞) : ENNReal.ofReal z.toReal≤z := ENNReal.ofReal_toReal_le
  have hf : PF C*ENNReal.ofReal C.a*T≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (PF_finite C) ENNReal.ofReal_ne_top) hT
  have hg : PG C*T≠⊤ := ENNReal.mul_ne_top (PG_finite C) hT
  have ef : PF C*ENNReal.ofReal C.a*T=ENNReal.ofReal ((C.a*pf C)*T.toReal) := by
    rw [←ENNReal.ofReal_toReal hf,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal C.pars.1.le]
    unfold pf
    rw [mul_comm (PF C).toReal C.a]
  have eg : PG C*T=ENNReal.ofReal (pg C*T.toReal) := by
    nth_rewrite 1 [←ENNReal.ofReal_toReal hg]
    (rw [ENNReal.toReal_mul]; rfl)
  exact ⟨((lintegral_mono (fun s=>lintegral_mono (fun p=>hl (F (s,p))))).trans hF).trans_eq ef,
    ((lintegral_mono (fun s=>lintegral_mono (fun p=>hl (G (s,p))))).trans hG).trans_eq eg⟩

end
end ColdStartV13.V0808GainStarNormalBills
#assert_standard_axioms ColdStartV13.V0808GainStarNormalBills.actual
#assert_standard_axioms ColdStartV13.V0808GainStarNormalBills.real_bounds
