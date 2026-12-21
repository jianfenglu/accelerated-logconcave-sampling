import ColdStartV13.VisitTerminalGlobalBayesFrameRead
import ColdStartV13.VisitTerminalExactMarkedTransport
namespace ColdStartV13.VisitTerminalRawNFrameRead
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitTerminalObservedImpulseEnvelope (shear)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity stdDensity_contDiff)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ProbabilityTheory MeasureTheory ContDiff
noncomputable section
set_option maxHeartbeats 950000
variable {A X K V:Type*}[MeasurableSpace A]
 [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]
 [NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][CompleteSpace V][MeasurableSpace V][BorelSpace V]
local notation "S" => X×X
local notation "H" => Measure.prod (Measure.prod (volume:Measure X) (volume:Measure X)) (volume:Measure K)
local notation "Γ" => stdGaussian X

/-- Read the canonical fixed-N signed mark directly on the original raw
tape paired with its original fresh observation noise. The transfer is a
joint observation-and-old-source push on this very tape. -/
theorem actual (μ:Measure A)[IsProbabilityMeasure μ](P:A→S×K)(mP:Measurable P)
    (g:S×K→ℝ)(hμ:μ.map P=densityLaw H g)(hg:ContDiff ℝ ω g)
    (hg0:∀z,0<g z)(hT:TameRatio g 1)
    (e:ℕ→ℕ)(hR:∀n,∃C≥0,∀z,‖iteratedFDeriv ℝ n g z‖≤C*(1+‖z‖)^(e n)*g z)
    (F:S×K→V)(hF:ContDiff ℝ ∞ F)(iF:Integrable F (μ.map P))
    (C₀:S×K→L[ℝ]X)(C:X×K→L[ℝ]X)(hC:∀y n k,C₀ ((y,n),k)=C (y,k))
    {σ:ℝ}(hσ:0<σ)(m:X→ℝ)(mm:Measurable m)(hm:∀n,0<m n)
    (O:A×X→S×X)(hO:∀z,O z=((P z.1).1,C₀ (P z.1)+σ • z.2)):
    let ρ:=μ.prod Γ
    let T:=(shear C σ hσ.ne').symm
    let gₙ:=fun n (z:X×K)=>g ((z.1,n),z.2)/m n
    let Fₙ:=fun n (z:X×K)=>F ((z.1,n),z.2)
    let φ:=fun n (z:S)=>(∫k:K,pairDensity (gₙ n) (T (z,k)))⁻¹ •
      (∫k:K,pairDensity (gₙ n) (T (z,k)) • Fₙ n (T (z,k)).1)
    ρ[(fun z=>F (P z.1))|MeasurableSpace.comap O inferInstance]=ᵐ[ρ]
      (fun z=>φ (O z).1.2 ((O z).1.1,(O z).2)):=by
  intro ρ T gₙ Fₙ φ
  let ν:=μ.map P
  let ρ₀:=ν.prod Γ
  let U:=fun z:((S×K)×X)=>(z.1.1,C₀ z.1+σ • z.2)
  let B:=Prod.map P (id:X→X)
  let Q:=fun o:S×X=>φ o.1.2 (o.1.1,o.2)
  let :IsProbabilityMeasure ν:=(Measure.isProbabilityMeasure_map_iff mP.aemeasurable).2 inferInstance
  have mU:Measurable U:=by dsimp [U];fun_prop
  have mO:Measurable O:=by
    rw [show O=U ∘ B from funext hO]
    exact mU.comp (mP.prodMap measurable_id)
  have hB:ρ.map B=ρ₀:=by
    change (μ.prod Γ).map (Prod.map P (id:X→X))=(μ.map P).prod Γ
    rw [←Measure.map_prod_map μ Γ mP measurable_id,Measure.map_id]
  have J:ρ.map (fun z=>(O z,P z.1))=ρ₀.map (fun z=>(U z,z.1)):=by
    rw [←hB,Measure.map_map (mU.prodMk measurable_fst) (mP.prodMap measurable_id)]
    congr 1
    exact funext (fun z=>Prod.ext (hO z) rfl)
  have E:=VisitTerminalGlobalBayesFrameRead.actual ν g hμ hg hg0 hT e hR F hF iF C₀ C hC hσ m hm
  let L:=fun z:(S×X)×K=>T (((z.1.1.1,z.1.2),z.2))
  let C':=(fun z:(S×X)×K=>(((L z).1.1,z.1.1.2),(L z).1.2))
  have mL:Measurable L:=T.continuous.measurable.comp (by fun_prop)
  have mN:Measurable (fun z:(S×X)×K=>z.1.1.2):=by fun_prop
  have mC':Measurable C':=by
    exact (((measurable_fst.comp measurable_fst).comp mL).prodMk mN).prodMk
      ((measurable_snd.comp measurable_fst).comp mL)
  have mW:Measurable (fun z:(S×X)×K=>pairDensity (gₙ z.1.1.2) (L z)):=by
    change Measurable (fun z=>(g (C' z)/m z.1.1.2)*stdDensity (L z).2)
    exact ((hg.continuous.measurable.comp mC').div (mm.comp mN)).mul
      (stdDensity_contDiff.continuous.measurable.comp (measurable_snd.comp mL))
  have qM:StronglyMeasurable Q:=
    ((mW.stronglyMeasurable.integral_prod_right'.measurable.inv).smul
      ((mW.smul (hF.continuous.measurable.comp mC')).stronglyMeasurable.integral_prod_right'.measurable)).stronglyMeasurable
  exact VisitTerminalSameMarkedObservation.same ρ ρ₀ O (P ∘ Prod.fst) U Prod.fst mO
    (mP.comp measurable_fst) mU measurable_fst J F Q hF.continuous.stronglyMeasurable qM (iF.comp_fst Γ) E
end
end ColdStartV13.VisitTerminalRawNFrameRead
#print axioms ColdStartV13.VisitTerminalRawNFrameRead.actual
