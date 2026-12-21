import ColdStartV13.V0903QuantitativeDiagonalRead
import ColdStartV13.V0903QuantitativePaddedPayoff
import ColdStartV13.V0903QuantitativeUpperReference
import ColdStartV13.V0903OldPhysicalKL

/-! Pointwise first entropy loss on the same tape as the two native
rates. The upper and diagonal entropies below are their literal
probability laws, not abstract functions equipped with a loss bound. -/
namespace ColdStartV13.V0903QuantitativeFirstStage
open Real MeasureTheory ProbabilityTheory InformationTheory WithLp
open VisitTerminalBetaFullNativeB0Law (X S B)
open VisitTerminalBPPaddedMomentum (Old New)
open VisitTerminalPaddedFrame (rho ncol ldir act dirs)
open VisitTerminalRankLift (gain L)
open VisitTerminalActualUpperLaw (pack)
open VisitTerminalCalibratedDirect (lo hi)
open VisitNativeTraceRead (peek)
open VisitTerminalComplementLift (vec lift)
open VisitJointPhaseWhite (Joint)
open VisitSubarrayCoordinates (spareCompletion)
open VisitSparePhysical (observedColumn)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitFiniteGaussianProjection (TameRatio)
open RelativeDeBruijn (densityLaw)
open GibbsCurvature HeatTail
open ExponentialSquareMoment ComparisonMomentStep
open scoped ENNReal
noncomputable section
variable {m d : ℕ}

/-- Reassociation changes neither the KL nor the selected Gibbs and
two independent standard Gaussian reference factors. -/
theorem reassoc {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (P : Measure ((A×B)×C)) [IsProbabilityMeasure P]
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure B) [IsProbabilityMeasure ν]
    (κ : Measure C) [IsProbabilityMeasure κ] :
    klDiv (P.map MeasurableEquiv.prodAssoc) (μ.prod (ν.prod κ))=klDiv P ((μ.prod ν).prod κ) := by
  let Q:=((μ.prod ν).prod κ)
  let E:=(MeasurableEquiv.prodAssoc : (A×B)×C≃ᵐA×(B×C))
  have he : Q.map E=μ.prod (ν.prod κ) := (measurePreserving_prodAssoc μ ν κ).map_eq
  rw [←he]
  apply le_antisymm (klDiv_map_le P Q E.measurable)
  have h:=klDiv_map_le (P.map E) (Q.map E) E.symm.measurable
  rw [Measure.map_map E.symm.measurable E.measurable,Measure.map_map E.symm.measurable E.measurable,
    show (⇑E.symm ∘ ⇑E)=id from funext E.symm_apply_apply,Measure.map_id,Measure.map_id] at h
  exact h

theorem actual (μ Γ : Measure (S m d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure Γ]
    (η : Fin m→ℝ) (i:Fin m) (hη:∑j,(η j)^2≤1/128) {p:ℝ} (hp:10≤p)
    (prior:Measure (X d)) [IsProbabilityMeasure prior] {t:ℝ} (ht:0<t)
    (V:X d→ℝ) (hV:ContDiff ℝ 1 V) (iv:Integrable (fun x=>exp (-V x)) volume)
    (hπ:heatLaw prior t=gibbs V)
    (C:S m d≃S m d) (k:Joint (X d)→ℝ) (g:S m d→ℝ) (cg:ContDiff ℝ 2 g)
    (pg:∀z,0<g z) (tg:TameRatio g 1) (hm:HasMoment Γ)
    (lg:Γ=densityLaw ((volume:Measure (X d)).prod (volume:Measure (B m d))) g) :
    let γ:=stdGaussian (X d)
    let prior':=heatLaw prior t
    let ν:=prior'.prod ((stdGaussian (vec (Fin m×Fin d))).map V0903QuantitativeUpperReference.body)
    let β:=gain p
    let b:=observedColumn (spareCompletion η) (Fin.last m) β
    let x:=peek (Fin.last m) (d:=d)
    let s:=fun z:S m d=>(pack z).1
    let δ:=(rho η)⁻¹
    let H:=hi (fun z:S m d=>z.1) (fun z j=>peek j.castSucc z) x η p
    let F:=lo (fun z:S m d=>z.1) (fun z j=>peek j.castSucc z) x η i (1/p) p
    let E:=V0903QuantitativeArray.E g V k p b C
    let Kf:=klDiv (V0903SpareKLReduction.upper μ s x p δ) (ν.prod (γ.prod γ))
    let K₁:=klDiv (((μ.prod γ).prod γ).map F) ((prior'.prod γ).prod γ)
    Γ.map pack=(μ.prod γ).map H → Measurable (observedMark k p b C) →
    Kf≠⊤ ∧ K₁≠⊤ ∧ 0≤Kf.toReal-K₁.toReal ∧
      ENNReal.ofReal (Kf.toReal-K₁.toReal)≤ENNReal.ofReal (1/2)*(∫⁻z,ENNReal.ofReal (‖E z‖^2) ∂Γ) := by
  intro γ prior' ν β b x s δ H F E Kf K₁ hG mz
  let U:=V0903QuantitativePaddedKL.rotate (d:=d) η i hη p hp
  let W:=V0903QuantitativePaddedLaw.push U
  let P:=(Γ.prod γ).map W
  let : IsProbabilityMeasure prior' := HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff W.continuous.measurable.aemeasurable).2 inferInstance
  have hP := V0903QuantitativePaddedLaw.actual U Γ g cg pg tg lg
  obtain ⟨c,_,lp,_,pP,tP⟩:=hP
  have f := V0903OldPhysicalKL.finite_packed prior P
    (map_lipschitz W.toContinuousLinearMap.lipschitzWith (prod_hasMoment hm std_hasMoment)) ht _ lp tP pP
  have eTop := V0903QuantitativeUpperReference.full U prior' μ Γ η i hη hp hG
  have hh := V0903QuantitativeDiagonalRead.full μ Γ η i hη hp hG
  have low := V0903QuantitativeDiagonalRead.projection μ η i hη p hp P hh
  let n:=ncol η i
  let l:=L (ldir η) p (δ^2) (act η)
  let row:=β⁻¹ • l
  let R₁:=fun z:X d×New m d=>((z.1,(lift n).adjoint z.2),(lift row).adjoint z.2)
  let R₂:=fun z:X d×New m d=>(z.1,(lift n).adjoint z.2,(lift row).adjoint z.2)
  have mR₁ : Measurable R₁ := by dsimp [R₁];fun_prop
  have eLow : klDiv (P.map R₂) (prior'.prod (γ.prod γ))=K₁ := by
    have er : R₂=MeasurableEquiv.prodAssoc ∘ R₁ := rfl
    rw [er,←Measure.map_map MeasurableEquiv.prodAssoc.measurable mR₁,low]
    let mF : Measurable F := by
      let T:=fun z:S m d=>fun j:Fin m=>peek j.castSucc z
      have mT : Measurable T := Measurable.of_eval (fun j : Fin m=>(peek j.castSucc).continuous.measurable)
      have mx : Measurable x := (peek (Fin.last m) (d:=d)).continuous.measurable
      exact (VisitTerminalCalibratedDirect.measurable_lo (fun z:S m d=>z.1) measurable_fst T mT x mx
        η i (1/p)).comp (measurable_const.prodMk measurable_id)
    let : IsProbabilityMeasure (((μ.prod γ).prod γ).map F) :=
      (Measure.isProbabilityMeasure_map_iff mF.aemeasurable).2 inferInstance
    exact reassoc _ prior' γ γ
  change klDiv P (prior'.prod (stdGaussian (New m d)))=Kf at eTop
  have hF:Kf≠⊤ := eTop ▸ f
  have hV₀ : klDiv P ((gibbs V).prod (stdGaussian (New m d)))≠⊤ := hπ ▸ f
  obtain ⟨hB,hn,hb⟩:=V0903QuantitativePaddedKL.actual η i hη hp Γ g cg pg tg lg V hV iv
    (observedMark k p b C) mz hV₀
  have eqA : klDiv P ((gibbs V).prod (stdGaussian (New m d)))=Kf := hπ ▸ eTop
  have eqB : klDiv (P.map R₂) ((gibbs V).prod (γ.prod γ))=K₁ := hπ ▸ eLow
  change 0≤(klDiv P _).toReal-(klDiv (P.map R₂) _).toReal at hn
  rw [eqA,eqB] at hn hb
  have hK : K₁≠⊤ := eqB ▸ hB
  refine ⟨hF,hK,hn,hb.trans_eq ?_⟩
  apply congrArg (ENNReal.ofReal (1/2)*·)
  apply lintegral_congr
  intro z
  exact congrArg (fun a:ℝ=>ENNReal.ofReal (a^2))
    (V0903QuantitativePaddedPayoff.norm g cg pg V hV.differentiable_one k p b C z)
end
end ColdStartV13.V0903QuantitativeFirstStage
#assert_standard_axioms ColdStartV13.V0903QuantitativeFirstStage.reassoc
#assert_standard_axioms ColdStartV13.V0903QuantitativeFirstStage.actual
