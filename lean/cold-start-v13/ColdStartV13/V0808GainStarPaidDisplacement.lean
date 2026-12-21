import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarAv
import ColdStartV13.V0808GainFixedPhysicalColumns
import ColdStartV13.V0808GainUniformPhysicalTangent

/-! Exact full-tree W price on the same native star chart. The arbitrary
test in the stock W theorem is set to the original auxiliary tangent. -/
namespace ColdStartV13.V0808GainStarPaidDisplacement
open Set MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitStackAuxiliaryFixedLengthWholeArrayOmega (measureCost)
open VisitStackAuxiliaryFixedLengthOmegaWPhysical (cost measurable_cost)
open VisitStackAuxiliaryBPDeckFits (oneClock)
open VisitTerminalFullArrayPack (native)
open VisitTerminalAllMarkOmega (budget)
open VisitTerminalNativeTail (Kex)
open VisitPrecisionAverage (endPoint)
open VisitLengthEnds (cutoffConstant)
open VisitLengthDensity (law hi)
open OuterTableColumns (bracketMeasure)
open ClockSurvivalTablePrice (survivalMeasure)
open GibbsCurvature HeatTail
open VisitJointPhaseWhite VisitObservedPhaseWhite RelativeDeBruijn
open VisitSparePhysical (precisionGain)
open V0808GainStarAv (tableFactor av_of_bounds)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808GainNormalizedAngularMarks (physical)
open V0808GainNativeTangents (compactPath db)
open V0808UniformGainColumn (scaledReduction uniformRetained uniformDirection)
open V0808GainUniformPhysicalTangent (test test_mass)
open VisitCoefficientPhysicalPath (tangent)
open VisitActualAngularMixed (correction)
open VisitActualNativeMomentumEnergy (observedMark)
open scoped ENNReal ContDiff BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)

/-- The same correction sent to the lower mixed pairing is exactly the
native displacement of the actual auxiliary direction. -/
theorem charge_point (C : Data d) (ζ : Reduction C.p (h+1))
    (E : S C≃S C) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hX : ∀y,(E y).1=y.1)
    (μ : Measure X) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0<r)
    (D : ArraySpace (M C.p h) d→L[ℝ]X)
    (hD : ∀z,D (VisitNativeTraceRead.atom (Fin.last (physicalCount C.p h+size C.p h)) z).2=0)
    (hRead : ∀y,VisitNativeTraceRead.peek (Fin.last (physicalCount C.p h+size C.p h)) (E y)=
      VisitNativeTraceRead.peek (Fin.last (physicalCount C.p h+size C.p h)) y)
    (hShift : ∀y z,E (y+VisitNativeTraceRead.atom (Fin.last (physicalCount C.p h+size C.p h)) z)=
      E y+VisitNativeTraceRead.atom (Fin.last (physicalCount C.p h+size C.p h)) z)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hK : ∀y,0<k y)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (θ : Icc (0:ℝ) 1) (y : S C) :
    let β := precisionGain p
    let b := compactPath (h:=h) p (uniformRetained ζ s) θ
    let t := db p (tangent β (uniformRetained ζ s θ) (uniformDirection ζ s))
    cost E (test ζ s) (column (scaledReduction ζ θ) s p) k p y=
      ENNReal.ofReal (‖correction k b t E y‖^2) := by
  intro β b t
  have hβ : β≠0 := (Real.sqrt_pos.mpr (div_pos (by linarith : 0<p) (by linarith : 0<1+p))).ne'
  have hb : b=column (scaledReduction ζ θ) s p := (V0808GainNativeTangents.auxiliary C.p1 ζ hs hp θ).2.1
  let j := Fin.last (physicalCount C.p h+size C.p h)
  have ht : physical j β t=test ζ s := by
    have htest := V0808GainFixedPhysicalColumns.actual (uniformRetained ζ s θ) (uniformDirection ζ s) hp
    change physical j β t=Fin.snoc
      (fun i=>uniformDirection ζ s (VisitStackAuxiliaryTreeRestriction.body (p:=C.p) (h:=h) i)) 0 at htest
    rw [htest]
    unfold test
    congr 1
  have hW := (V0808GainNormalizedAngularMarks.actual μ hr D (0 : ArraySpace (M C.p h) d→L[ℝ]_) E
    hE hI hX j hD hRead hShift k hk hK b t p hβ y).2.1
  change correction k b t E y=V0808GainNormalizedAngularMarks.wMatrix E (physical j β t) y
    (observedMark k p b E y) at hW
  rw [←hb,hW,ht]
  rfl

private theorem observed_displacement_le (C : Data d) (H : C.H=h+1) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) (E : S C≃S C) (hE : Continuous E)
    (s p : ℝ) (L W : S C→ℝ≥0∞) (hW : Measurable W) :
    (∫⁻ y,W y ∂observed Λ ζ s p H E)≤measureCost C H (1/2) (oneClock C) Λ ζ E s p L W := by
  rw [observed,lintegral_map hW (hE.measurable.comp (VisitStackAuxiliaryFixedLengthObservedLaw.measurable_take H))]
  apply lintegral_mono
  intro y
  exact le_add_self.trans le_self_add

/-- Native W-cost Ω and Av and the pointwise p*+6 rough cap. The
selected native E is the exact E of the existing star lag proof. -/
theorem paid : ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d), Amin≤C.A →
    let h := C.H-1
    ∀ (H : C.H=h+1) (E : State d (M C.p h)≃State d (M C.p h))
      (c : Fin (M C.p h)→ℝ), StarMaterial C H E c →
    ∀ (step : ℕ) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ],
      let ν := heatLaw (gibbs (scaledPotential C.U C.a)) 1
      klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ∀ (k : ℝ→Joint (Space d)→ℝ),
      (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀y,0<k p y) ∧
        (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
          (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) (k p)) →
    ∀ (Ipos : ℝ≥0∞) (ζ : Reduction C.p (h+1)) (θ : Icc (0:ℝ) 1),
      let ζθ : Reduction C.p C.H := H.symm ▸ scaledReduction ζ θ
      let T := fun s p=> ∫⁻ y,cost E (test ζ s) (column (H ▸ ζθ : Reduction C.p (h+1)) s p) (k p) p y
        ∂observed Λ ζθ s p H E
      ((∫⁻ s,∫⁻ p,T s (max 10 p) ∂bracketMeasure C.L ∂survivalMeasure d step)≤
        tableFactor C*ENNReal.ofReal C.a*budget C step Λ ν Ipos) ∧
      ((∫⁻ s,∫⁻ p,T s (max 10 p) ∂bracketMeasure C.L ∂law d step)≤
        (ENNReal.ofReal (cutoffConstant C.L)*tableFactor C+V0808GainTailNumerics.coeff C)*
          ENNReal.ofReal C.a*budget C step Λ ν Ipos) ∧
      ∀ s∈Icc (0:ℝ) (1/16),∀ p∈Icc 10 (endPoint C.L+6),
        T s p≤ENNReal.ofReal (C.q⁻¹^577)*(1+Kex Λ ν) := by
  obtain ⟨Amin,_Bcap,hGeneral⟩ := V0806FullTreeEstimate.assemble
  refine ⟨Amin,?_⟩
  intro d C hA h H E c hStar step Λ iΛ ν hKL k hk Ipos ζ θ ζθ T
  let : IsProbabilityMeasure Λ := iΛ
  obtain ⟨H₀,Cpost,E₀,hChart,_hC,_hI,hC₀,hI₀,hReads,_hOld,hPaid⟩ := hGeneral C hA
  have hEq : E=native E₀ := V0808GainStarChartBinding.actual C H E c hStar E₀ 0 0
    (hChart ▸ hReads 0 0)
  subst E
  let v : ℝ→ℝ→Fin (M C.p h)→ℝ := fun s _=>test ζ s
  have hv (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (p : ℝ) (_hp : 10≤p) :
      ∑ i,(v s p i)^2≤4 :=
    (test_mass C.p1 ζ s).trans ((pow_le_pow_left₀ hs.1 hs.2 2).trans (by norm_num))
  obtain ⟨_,hΩ,hTail⟩ := hPaid step Λ hKL k hk Ipos ζθ v hv
  dsimp only at hΩ hTail
  let W := fun s p=>cost (native E₀) (v s p) (column (H ▸ ζθ : Reduction C.p (h+1)) s p) (k p) p
  have hwm (s p : ℝ) (hp : 10≤p) : Measurable (W s p) :=
    measurable_cost (native E₀) (hC₀.of_le (by norm_num)) hI₀.continuous _ _ (k p)
      (hk p hp).1 (hk p hp).2.1 p
  have hle (s p : ℝ) (hp : 10≤p) (L : State d (M C.p h)→ℝ≥0∞) :
      T s p≤measureCost C H (1/2) (oneClock C) Λ ζθ (native E₀) s p L (W s p) :=
    observed_displacement_le C H Λ ζθ (native E₀) hC₀.continuous s p L (W s p) (hwm s p hp)
  have hΩ₀ : (∫⁻ s,∫⁻ p,T s (max 10 p) ∂bracketMeasure C.L ∂survivalMeasure d step)≤
      tableFactor C*ENNReal.ofReal C.a*budget C step Λ ν Ipos := by
    refine le_trans ?_ hΩ
    exact lintegral_mono (fun s=>lintegral_mono (fun p=>hle s _ (le_max_left ..) _))
  have hRough (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (p : ℝ) (hp : p∈Icc 10 (endPoint C.L+6)) :
      T s p≤ENNReal.ofReal (C.q⁻¹^577)*(1+Kex Λ ν) := by
    refine le_trans ?_ (hTail s hs p hp)
    exact hle s p hp.1 _
  refine ⟨hΩ₀,av_of_bounds C step Λ ν Ipos (tableFactor C) _ hΩ₀ ?_,
    fun s hs p hp=>hRough s hs p hp⟩
  filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioo] with s hs
  have hs' : s∈Icc (0:ℝ) (1/16) := ⟨hs.1.le,hs.2.le⟩
  have hcap (p : ℝ) (hp : p∈Ioc (10:ℝ) (endPoint C.L)) :
      T s (max 10 p)≤ENNReal.ofReal (C.q⁻¹^577)*(1+Kex Λ ν) := by
    rw [max_eq_right hp.1.le]
    exact hRough s hs' p ⟨hp.1.le,by linarith [hp.2]⟩
  let _ : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)) :=
    VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  have hpow : (C.q⁻¹)^577≤(C.q⁻¹)^660 :=
    pow_le_pow_right₀ ((by norm_num : (1:ℝ)≤2).trans (VisitTerminalRoughLagPolynomial.qInv_ge_two C)) (by norm_num)
  calc
    _ ≤ ∫⁻ _ : ℝ,ENNReal.ofReal (C.q⁻¹^577)*(1+Kex Λ ν) ∂bracketMeasure C.L :=
      lintegral_mono_ae ((VisitCoefficientOmegaResidual.supportP C).mono hcap)
    _ = ENNReal.ofReal (C.q⁻¹^577)*(1+Kex Λ ν) := by rw [lintegral_const,measure_univ,mul_one]
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hpow) le_rfl

end
end ColdStartV13.V0808GainStarPaidDisplacement
#assert_standard_axioms ColdStartV13.V0808GainStarPaidDisplacement.charge_point
#assert_standard_axioms ColdStartV13.V0808GainStarPaidDisplacement.paid
#print axioms ColdStartV13.V0808GainStarPaidDisplacement.paid
