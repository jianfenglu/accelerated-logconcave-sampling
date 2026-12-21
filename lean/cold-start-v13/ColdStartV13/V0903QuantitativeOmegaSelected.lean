import ColdStartV13.V0903QuantitativeOmega
import ColdStartV13.V0903SelectedChart
import ColdStartV13.VisitTerminalRoughCanonicalSource

namespace ColdStartV13.V0903QuantitativeOmegaSelected
open Set MeasureTheory ProbabilityTheory
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitStackAuxiliaryFullLabels (M)
open VisitStackAuxiliaryBPNativeShear (shearAmbient shearPack)
open VisitTerminalFullArrayPack (native)
open VisitEdropNativeImpulseMap (chartMap)
open VisitJointPhaseWhite (Joint)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitSparePhysical (precisionGain)
open VisitTerminalCombinedRoughCap (rms)
open VisitTerminalSourceRelativeDensity (dens)
open VisitTerminalSourcePositionFisher (intrinsic)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open ClockSurvivalTablePrice (survivalMeasure)
open OuterTableColumns (bracketMeasure)
open GibbsCurvature
open HeatTail (heatLaw)
open GaussianConvolution (smoothedPotential)
open ClockScheduledHstarPrice.Data (pricePolynomial)
open VisitTerminalAllMarkOmega (charge budget)
open VisitTerminalNativeTail (Kex)
open VisitPrecisionAverage (endPoint)
open RelativeDeBruijn (densityLaw)
open scoped ENNReal ContDiff
noncomputable section

/-- The all-rows energy estimate of §6.4 for the genuine scheduled chart.
All existential selections precede ζ and v. The same k pays both the
single Ω estimate and the extended p-star tail at each length. -/
theorem actual : ∃ Amin : ℕ,∀{d : ℕ}(D : Data d),Amin≤D.A →
    let X := Space d
    let h := D.H-1
    let T := State d (M D.p h)
    let ξ := Precision.ξ D.A D.k D.κ
    let μ := gibbs (scaledPotential D.U D.a)
    let ν := heatLaw μ 1
    let J₀ := smoothedPotential μ 1
    let J₁ := smoothedPotential μ (Real.sqrt (1-(1/2:ℝ)^2))
    ∃ (H : D.H=h+1) (C₀ C : T≃T),
      (⇑C=shearAmbient (p:=D.p) (h:=h) (1/2) ∘ ⇑C₀) ∧
      (∀a b,(C:T→T)=chartMap D.frame a b) ∧
      ∀(hist : ℕ→ℝ×ℝ)(step : ℕ),
      let Λ := phaseLaw D.frame h ξ hist (step+1)
      let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.frame h ξ hist (step+1)).1
      ∃(P : Joint X→ℝ)(k : ℝ→Joint X→ℝ),
        (Λ.map (WithLp.toLp 2)=densityLaw volume P ∧ ContDiff ℝ 2 P ∧ ∀x,0<P x) ∧
        (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
          (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)=
            densityLaw (stdGaussian (Joint X)) (k p)) ∧
        let I := ENNReal.ofReal (rms Λ (intrinsic (dens P) J₀))
        ∀(ζ : Reduction D.p D.H)(v : ℝ→ℝ→Fin (M D.p h)→ℝ),
        (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→∑j,(v s p j)^2≤4) →
        let Q := fun s p=>V0903QuantitativeOmega.native D H Λ ζ C₀ C J₁ (k p) s p (v s p)
        (∫⁻ s,∫⁻ p,Q s (max 10 p) ∂bracketMeasure D.L ∂survivalMeasure d step) ≤
          4*((((ENNReal.ofReal (D.q⁻¹^8)+1)*charge D.q+ENNReal.ofReal (D.q⁻¹^100)*pricePolynomial D.q⁻¹)*
            ENNReal.ofReal D.a*budget D step Λ ν I)+I) ∧
        ∀s∈Icc (0:ℝ) (1/16),∀p∈Icc 10 (endPoint D.L+6),
          Q s p≤4*(ENNReal.ofReal (D.q⁻¹^577)*(1+Kex Λ ν)+I) := by
  obtain ⟨A,hA⟩ := VisitStackOriginalFullArrayRegularOmegaAndTailSelected.actual 0 0
  refine ⟨A,?_⟩
  intro d D hlarge X h T ξ μ ν J₀ J₁
  obtain ⟨H,C,E,eC,hC,hI,cE,iE,rows,rest⟩ := hA D hlarge
  let C₀ := native E
  have fac : ⇑C=shearAmbient (p:=D.p) (h:=h) (1/2) ∘ ⇑C₀ := by
    rw [eC];exact VisitStackAuxiliaryBPNativeShear.factor _ _
  have only := V0903SelectedChart.actual D.frame D.p1 0 0 C (E.trans (shearPack (1/2))) eC rows
  obtain ⟨D₀,_,_,allCharts⟩ := V0903SelectedChart.selected D
  refine ⟨H,C₀,C,fac,fun a b=>only.trans ((allCharts 0 0).symm.trans (allCharts a b)),?_⟩
  intro hist step Λ _
  have hξ : 0<ξ := (VisitPostChartClockRank.parameters D.hA (zero_le_one.trans D.hk) D.hku).2.1
  obtain ⟨_,dJ₀,lJ₀,_,_,P,lP,cP,pP,_⟩ := VisitTerminalRoughCanonicalSource.actual D h hξ hist step
  obtain ⟨dJ₁,_⟩ := VisitTerminalOriginalTargetReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode
    (r:=Real.sqrt (1-(1/2:ℝ)^2)) (by norm_num) (Real.sqrt_le_one.mpr (by norm_num))
  obtain ⟨k,hk,pay⟩ := rest hist step
  refine ⟨P,k,⟨lP,cP,pP⟩,hk,?_⟩
  intro I ζ v hv Q
  let T₀ := fun s p=>V0903QuantitativeOmega.stock D H Λ ζ C₀ C J₀ J₁ (k p) s p (v s p)
  have point (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (p : ℝ) (hp : 10≤p) : Q s p≤4*(T₀ s p+I) :=
    V0903QuantitativeOmega.fixed D H hξ hist step ζ C₀ C fac hC hI cE.continuous iE.continuous
      J₀ J₁ (dJ₀.differentiable (by norm_num)) (dJ₁.differentiable (by norm_num)) lJ₀
      P (k p) cP.continuous (fun z=>(pP z).le) (hk p hp).1 (hk p hp).2.1 hs hp (v s p) D.p1 lP (hk p hp).2.2
  have eB := pay I ζ v hv
  let paid : ℝ≥0∞ :=
    ((ENNReal.ofReal (D.q⁻¹^8)+1)*charge D.q+ENNReal.ofReal (D.q⁻¹^100)*pricePolynomial D.q⁻¹)*
      ENNReal.ofReal D.a*budget D step Λ ν I
  have hsum : (∫⁻ s,∫⁻ p,T₀ s (max 10 p) ∂bracketMeasure D.L ∂survivalMeasure d step)≤paid := by
    dsimp only [T₀,V0903QuantitativeOmega.stock,C₀]
    rw [eC]
    exact eB.1
  constructor
  · have hav := V0903QuantitativeOmega.average (d:=d) (step:=step) (L:=(D.L:ℝ))
      (by exact_mod_cast D.pars.2.2) Q T₀ I point
    exact hav.trans (mul_le_mul_right (add_le_add hsum le_rfl) 4)
  · intro s hs p hp
    have htail : T₀ s p≤ENNReal.ofReal (D.q⁻¹^577)*(1+Kex Λ ν) := by
      dsimp only [T₀,V0903QuantitativeOmega.stock,C₀]
      rw [eC]
      exact eB.2 s hs p hp
    exact (point s hs p hp.1).trans (mul_le_mul_right (add_le_add htail le_rfl) 4)
end
end ColdStartV13.V0903QuantitativeOmegaSelected
#assert_standard_axioms ColdStartV13.V0903QuantitativeOmegaSelected.actual
