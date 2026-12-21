import ColdStartV13.VisitTerminalNativeSameLowerRead
import ColdStartV13.VisitTerminalOriginalLowerMassCurve
namespace ColdStartV13.VisitTerminalNativeLowerObservationFubini
open Filter MeasureTheory ProbabilityTheory Set Real ContinuousLinearMap
open ColdStartV13.VisitTerminalPhysicalFixedSideReadLaw (readKernel readKernel_apply)
open ColdStartV13.VisitTerminalRowLikelihood (var)
open ColdStartV13.VisitTerminalPaidField (observation)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw)
open scoped ProbabilityTheory MeasureTheory
noncomputable section
set_option maxHeartbeats 950000
variable {X K:Type*}
 [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]

/-- The pointwise actual nuisance-prior observation in the signed h
fibre is the conditional output of the literal lower physical law.
Consequently its fixed-N Fubini integral is the original joint lower
integral, using only integrability within this one side. -/
theorem actual (ρ:Measure (X×K))[IsProbabilityMeasure ρ](g:X×K→ℝ){j:ℕ}(hT:TameRatio g j)
    (hρ:ρ=densityLaw ((volume:Measure X).prod (volume:Measure K)) g)
    (C:X×K→L[ℝ]X)(R:K→X×X){s β χ p h:ℝ}
    (hσ:√(1-s^2)=√(var β χ p h))
    (hc:∀y k,s • C (y,k)=ColdStartV13.VisitTerminalMarkedBayes.center β h (R k))
    (F:X×X→ℝ):
    let ν:=ρ.fst
    let lowLaw:=(ρ.prod (stdGaussian X)).map
      (fun z:(X×K)×X=>(z.1.1,s • C z.1+√(1-s^2) • z.2))
    let prior:=fun y:X=>densityLaw (volume:Measure K) (fun k=>g (y,k)/(∫u:K,g (y,u)))
    let L:=fun y:X=>∫o,F (y,o) ∂observation (prior y) R β χ p h
    Integrable F lowLaw → Integrable L ν ∧ (∫y,L y ∂ν)=∫o,F o ∂lowLaw:=by
  intro ν lowLaw prior L hI
  let K₀:=ρ.condKernel
  let κ:=((Kernel.id (α:=X)).prod K₀).map C
  let _:IsProbabilityMeasure ν:=inferInstance
  let _:IsMarkovKernel K₀:=inferInstance
  let _:IsMarkovKernel κ:=Kernel.IsMarkovKernel.map _ C.continuous.measurable
  have cr(x:X):κ x=(K₀ x).map (fun k=>C (x,k)):=by
    change (((Kernel.id (α:=X)).prod K₀).map C) x=_
    rw [Kernel.map_apply _ C.continuous.measurable,Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,
      Measure.map_map C.continuous.measurable measurable_prodMk_left]
    rfl
  have law:lowLaw=ν ⊗ₘ readKernel κ s:=
    VisitTerminalPhysicalFixedSideReadLaw.actual ρ ν K₀ (ρ.disintegrate K₀).symm κ C C.continuous.measurable cr s
  have eK:∀ᵐ y∂ν,K₀ y=prior y:=VisitTerminalFixedSideKernel.actual
    (volume:Measure X) g hT ρ hρ
  have eO:∀ᵐ y∂ν,readKernel κ s y=observation (prior y) R β χ p h:=by
    filter_upwards [eK] with y hy
    let _:IsProbabilityMeasure (prior y):=(VisitTerminalActualNuisanceSlice.actual g hT y).1
    rw [readKernel_apply,retainedLaw,cr y,hy,observation]
    have mC:Measurable (fun k:K=>C (y,k)):=C.continuous.measurable.comp measurable_prodMk_left
    have M:Measurable (fun z:X×X=>s • z.1+√(1-s^2) • z.2):=by fun_prop
    have eP:((prior y).map (fun k=>C (y,k))).prod (stdGaussian X)=
        ((prior y).prod (stdGaussian X)).map (Prod.map (fun k=>C (y,k)) id):=by
      simpa only [Measure.map_id] using Measure.map_prod_map (prior y) (stdGaussian X) mC measurable_id
    rw [eP,Measure.map_map M (mC.prodMap measurable_id)]
    congr 1
    funext z
    change s • C (y,z.1)+√(1-s^2) • z.2=_
    rw [hc,hσ]
  have hI':Integrable F (ν ⊗ₘ readKernel κ s):=law ▸ hI
  have e:(fun y=>∫o,F (y,o) ∂readKernel κ s y)=ᵐ[ν] L:=
    eO.mono (fun y hy=>by dsimp only [L];rw [hy])
  refine ⟨hI'.integral_compProd.congr e,?_⟩
  exact (integral_congr_ae e.symm).trans ((Measure.integral_compProd hI').symm.trans
    (congrArg (fun m=>∫o,F o ∂m) law.symm))
end
end ColdStartV13.VisitTerminalNativeLowerObservationFubini
#print axioms ColdStartV13.VisitTerminalNativeLowerObservationFubini.actual
