import ColdStartV13.V0808MixedHeldNormalizedPosteriorScore
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Conditional expectation on the original high-position/high-spare
law times its one fresh Gaussian, at a.e. original erased array. The
only unpriced input is the integrability of the genuine high mark. -/
namespace ColdStartV13.V0808MixedHeldOriginalCondExp
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ENNReal MeasureTheory ProbabilityTheory BigOperators
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitSparePhysical (basis)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw)
open ColdStartV13.VisitFullArrayChart (replaceRow)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff paddedCoeff_mass)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced reduced_mass)
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock clock_image_positive)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.HeatEquation (density gaussian_density_contDiff_pos)
open ColdStartV13.V0808InitialUnitInputEnvelope (unitInput)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialHeldSideHaar (face)
open ColdStartV13.V0808InitialHeldSideFactor (retainedSwap retainedSwap_prob)
open ColdStartV13.V0808InitialHeldUnitRows (unitSpare)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe)
open ColdStartV13.V0808InitialHeldScheduledUpper (NativeFactor)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized carrier)
open ColdStartV13.V0808MixedHeldNormalizedSideLaw (sideLaw sideKernel)
open ColdStartV13.V0808MixedHeldNativeOUTriple
  (triple triple_measurable dropHigh dropHigh_measurable)
open ColdStartV13.V0808MixedHeldNativeOUHaarJoint
  (hiBase swapSpares densityLo densityLo_measurable)
open ColdStartV13.V0808MixedHeldNativeOUBayes (mass posterior measurable_mass)
open ColdStartV13.V0808MixedHeldNativeOUPositionDerivative (positionJet)
open ColdStartV13.V0808MixedHeldNormalizedPositionRead
  (Reads normalized_smooth normalized_value_bound)
open ColdStartV13.V0808MixedHeldNormalizedPosteriorScore (U)
noncomputable section

/-- Transport the posterior mean all the way back to the original tape.
The two observed maps are unchanged and its kernel is forced a.e. by
its exact pushed joint law. -/
theorem kernel_transport {T Q O E : Type*}
    [MeasurableSpace T] [MeasurableSpace Q] [MeasurableSpace O]
    [StandardBorelSpace O] [Nonempty O] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure T) [IsFiniteMeasure μ]
    (D : T→Q) (B : T→O) (hD : Measurable D) (hB : Measurable B)
    (K : Kernel Q O) [IsMarkovKernel K]
    (hLaw : μ.map (fun z=>(D z,B z))=μ.map D ⊗ₘ K)
    (u : Q×O→E) (hU : Integrable u (μ.map (fun z=>(D z,B z))))
    (l : Q→E) (hMean : ∀ᵐ q ∂μ.map D,l q=∫ o,u (q,o) ∂K q) :
    μ[fun z=>u (D z,B z) | (inferInstance : MeasurableSpace Q).comap D] =ᵐ[μ]
      fun z=>l (D z) := by
  have hK := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hD hB hLaw
  have hM : ∀ᵐ q ∂μ.map D,(∫ o,u (q,o) ∂condDistrib B D μ q)=l q := by
    filter_upwards [hK,hMean] with q hq hm
    rw [hq,hm]
  exact (condExp_prod_ae_eq_integral_condDistrib' hD hB.aemeasurable hU).trans
    (ae_of_ae_map hD.aemeasurable hM)

variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => X×X
local notation "V" => (volume : Measure X)
local notation "Y" => State d n

def lowRead (s : ℝ) (z : S×X) : S := dropHigh (triple s z)
def highSpare (z : S×X) : X := z.1.2
def pairRead (s : ℝ) (z : S×X) : S×X := (lowRead s z,highSpare z)
def recoverHigh (z : S×X) : S := (z.1.1,z.2)

theorem lowRead_measurable (s : ℝ) : Measurable (lowRead (d:=d) s) :=
  dropHigh_measurable.comp (triple_measurable s)

theorem pairRead_measurable (s : ℝ) : Measurable (pairRead (d:=d) s) :=
  (lowRead_measurable s).prodMk measurable_fst.snd

theorem map_recover_high (μ : Measure S) (s : ℝ) :
    (((μ.prod (stdGaussian X)).map (pairRead s)).map recoverHigh)=μ := by
  have hM : Measurable (recoverHigh (d:=d)) := measurable_fst.fst.prodMk measurable_snd
  rw [Measure.map_map hM (pairRead_measurable s)]
  change (μ.prod (stdGaussian X)).map Prod.fst=μ
  exact (measurePreserving_fst (μ:=μ) (ν:=stdGaussian X)).map_eq

theorem on_tape {s : ℝ} (hs : 0<s) (F G : S→ℝ) (J : X→ℝ)
    (hF : ContDiff ℝ 1 F) (hFP : ∀q,0<F q) (hGP : ∀q,0<G q)
    (hJ : Differentiable ℝ J) (hSec : ∀x : X,Integrable (fun o : X=>F (x,o)) V)
    (hRead : Reads s F G)
    (hDom : ∀x₀ : X,∃ B : X→ℝ,Integrable B V ∧ ∀ x∈Metric.closedBall x₀ 1,∀ o : X,
      ‖positionJet F x o‖≤B o) :
    let hi := (hiBase V).withDensity (fun q=>ENNReal.ofReal (F q))
    let μ := hi.prod (stdGaussian X)
    IsProbabilityMeasure hi → Integrable (fun q : S=>U F J q.1 q.2) hi →
    μ[fun z : S×X=>U F J z.1.1 z.1.2 | (inferInstance : MeasurableSpace S).comap (lowRead s)]
      =ᵐ[μ] fun z=>U G J (lowRead s z).1 (lowRead s z).2 := by
  intro hi μ hProb hU
  let : IsProbabilityMeasure hi := hProb
  let τ := μ.map (triple s)
  let f := fun q : S=>ENNReal.ofReal (F q)
  let d₀ := densityLo s f
  let K := posterior V d₀
  obtain ⟨hK,hJoint,hPost⟩ := V0808MixedHeldNormalizedPosteriorScore.actual hs F G J
    hF hFP hGP hJ hSec hRead hDom
  let : IsMarkovKernel K := hK
  have hObs : μ.map (lowRead s)=τ.map dropHigh :=
    (Measure.map_map dropHigh_measurable (triple_measurable s)).symm
  have hPair : μ.map (pairRead s)=τ.map swapSpares :=
    (Measure.map_map swapSpares.measurable (triple_measurable s)).symm
  have hLaw : μ.map (fun z=>(lowRead s z,highSpare z))=μ.map (lowRead s) ⊗ₘ K := by
    change μ.map (pairRead s)=μ.map (lowRead s) ⊗ₘ K
    rw [hPair,hObs]
    exact hJoint
  have hHF : ∀x : X,(∫⁻ o,f (x,o) ∂V)≠⊤ := by
    change ∀x : X,(∫⁻ o,ENNReal.ofReal (F (x,o)) ∂V)≠⊤
    intro x
    rw [←ofReal_integral_eq_lintegral_ofReal (hSec x) (ae_of_all _ (fun o=>(hFP (x,o)).le))]
    exact ENNReal.ofReal_ne_top
  have hf : Measurable f := hF.continuous.measurable.ennreal_ofReal
  obtain ⟨_,hLow,_⟩ := V0808MixedHeldNativeOUBayes.actual V hs f hf
    (fun q=>ENNReal.ofReal_pos.mpr (hFP q)) hHF
  have hTrueLow : τ.map dropHigh=(hiBase V).withDensity (mass V d₀) := hLow
  have hV : ∀ᵐ q : S ∂(V).prod V,
      U G J q.1 q.2=∫ o,U F J q.1 o ∂K q :=
    ((Measure.quasiMeasurePreserving_snd (μ:=V) (ν:=V)).ae hPost).mono
      (fun q hq=>hq q.1)
  have hMean : ∀ᵐ q ∂μ.map (lowRead s),U G J q.1 q.2=∫ o,U F J q.1 o ∂K q := by
    rw [hObs,hTrueLow]
    exact (ae_withDensity_iff (measurable_mass V d₀ (densityLo_measurable s f hf))).mpr
      (hV.mono (fun _ hq _=>hq))
  let W : S×X→X := fun q=>U F J q.1.1 q.2
  have hM : Measurable (recoverHigh (d:=d)) := measurable_fst.fst.prodMk measurable_snd
  have hMap : (μ.map (pairRead s)).map (recoverHigh (d:=d))=hi := map_recover_high hi s
  have hU' : Integrable (fun q : S=>U F J q.1 q.2) ((μ.map (pairRead s)).map recoverHigh) := by
    rw [hMap]
    exact hU
  have hZ : Integrable W (μ.map (pairRead s)) := hU'.comp_measurable hM
  exact kernel_transport μ (lowRead s) highSpare (lowRead_measurable s) measurable_fst.snd
    K hLaw W hZ (fun q=>U G J q.1 q.2) hMean

/-- The upper-field L¹ input is taken under the full original observed
array, not under a substituted retained kernel. Extract the integrable
Haar slices using the exact original disintegration. -/
theorem anchored_integrable (j : Fin n) {β : ℝ} (Γ₁ Γ : Measure Y)
    (rf : NativeFactor j β Γ₁ Γ) (J : A→X→ℝ)
    (h : Integrable (fun q : A×S=>U (normalized j rf.fullDensity q.1) (J q.1)
      q.2.1 q.2.2) (Γ.map (face j))) :
    ∀ᵐ a ∂Γ.map (fun y=>(face j y).1),
      Integrable (fun q : S=>U (normalized j rf.fullDensity a) (J a) q.1 q.2)
        (sideLaw j rf.fullDensity a) := by
  let ν := (Γ₁.map (split j)).fst
  let R := retainedSwap ν
  let κ := unitSpare j rf.unitDensity
  let : IsProbabilityMeasure ν := rf.retainedProb
  let : IsProbabilityMeasure R := retainedSwap_prob ν
  let : IsMarkovKernel κ := rf.unitSpareMarkov
  have hFace : Γ.map (face j)=R.fst ⊗ₘ sideKernel R κ β :=
    V0808InitialHeldSideFactor.actual j Γ ν (observe κ β) rf.fullSplit
  rw [hFace] at h
  have hSec := ((Measure.integrable_compProd_iff h.aestronglyMeasurable).mp h).1
  obtain ⟨C,b,hC,hb,hEnv⟩ := rf.fullUpper
  have hLaw := V0808MixedHeldNormalizedSideLaw.side_identify j Γ ν rf.fullDensity
    rf.fullSmooth.continuous rf.fullPos hC hb hEnv rf.fullLaw κ β rf.fullSplit
  rw [rf.sideMarginal]
  filter_upwards [hLaw,hSec] with a ha hMa
  rw [←ha]
  exact hMa

theorem heatRef_smooth (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (t : ℝ) (R : X→L[ℝ]A) (a : A) :
    ContDiff ℝ 1 (fun x : X=>-Real.log (density P r (x+t • R.adjoint a))) := by
  obtain ⟨hC,hP⟩ := gaussian_density_contDiff_pos P hr
  have hT : ContDiff ℝ 1 (fun x : X=>x+t • R.adjoint a) := contDiff_id.add contDiff_const
  exact (((hC.of_le (by norm_num)).comp hT).log (fun x=>(hP (x+t • R.adjoint a)).ne')).neg


/-- Receiver for the exact scheduled chart. The high-field Integrable
input is the original Γ pushed through its literal face read. It is the
separate quantitative obligation, not a substitution for the target. -/
theorem scheduled_receiver (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge C.p)) (hpaths : Function.Injective paths)
    (P : Measure X) [IsProbabilityMeasure P]
    {t p v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p) (hpv : p<v) :
    let n := (paddedRows C.p H nw g₁ g₂).length
    ∀ ζ : Fin n→ℝ, (∀i,0≤ζ i) → (∀i,ζ i≤1) →
    let M := State d (n+1)
    let i : Fin (n+1) := 0
    let j := Fin.last n
    let R := lift (d:=d) (basis i)
    let η := reduced (paddedCoeff C.p H nw g₁ g₂) ζ
    let c := ∑k,(η k)^2
    let s := ouPrecisionClock c v p
    let J := fun (a : ArraySpace (n+1) d) (x : X)=>
      -Real.log (density P (1-t^2) (x+t • R.adjoint a))
    ∀ E : M≃M, (∀y,E y=replaceRow R
      (fun x z=>initialMomentumAt C.frame C.p1 ((2*t,x),z)) y) →
    let Γ := fun q=>(rawLaw C.frame depth ξ hist step H nw time g₁ g₂ paths ζ q).map E
    let Γ₁ := (unitInput C.frame depth ξ hist step H nw time g₁ g₂ paths ζ).map E
    ∀ (rp : NativeFactor j (absoluteGain c p) Γ₁ (Γ p))
      (rv : NativeFactor j (absoluteGain c v) Γ₁ (Γ v)),
      Integrable (fun q : ArraySpace (n+1) d×S=>
        U (normalized j rv.fullDensity q.1) (J q.1) q.2.1 q.2.2) ((Γ v).map (face j)) →
      ∀ᵐ a ∂(Γ v).map (fun y=>(face j y).1),
        let F := normalized j rv.fullDensity a
        let G := normalized j rp.fullDensity a
        let μ := (sideLaw j rv.fullDensity a).prod (stdGaussian X)
        μ[fun z : S×X=>U F (J a) z.1.1 z.1.2 | (inferInstance : MeasurableSpace S).comap (lowRead s)]
          =ᵐ[μ] fun z=>U G (J a) (lowRead s z).1 (lowRead s z).2 := by
  intro n ζ hζ₀ hζ₁ M i j R η c s J E he Γ Γ₁ rp rv hInt
  have hC₀ : 0≤c := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hC₁ : c≤1/128 :=
    (reduced_mass _ ζ hζ₀ hζ₁).trans (paddedCoeff_mass C.p H nw C.p1 g₁ g₂)
  have hs : 0<s := clock_image_positive hC₀ hC₁ hp le_rfl hpv ⟨p,⟨le_rfl,le_rfl⟩,rfl⟩
  have hr : 0<1-t^2 := by
    nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hSide := V0808MixedHeldNormalizedSideLaw.actual j Γ₁ (Γ p) (Γ v)
    hC₀ hC₁ hp hpv.le hs rp rv
  have hJet := V0808MixedHeldNormalizedScheduledJet.actual C depth hξ hist step H nw time g₁ g₂
    paths hpaths ht (hp.trans hpv.le) ζ hζ₀ hζ₁ E he rv
  have hRead := V0808MixedHeldNormalizedPositionRead.actual C depth hξ hist step H nw time g₁ g₂
    paths hpaths ht hp hpv ζ hζ₀ hζ₁ E he rp rv
  have hU := anchored_integrable j Γ₁ (Γ v) rv J hInt
  obtain ⟨C₀,b,hC,hb,hEnv⟩ := rv.fullUpper
  filter_upwards [carrier j (Γ v),hSide,hJet,hRead,hU] with a ha hLaw hD hV hI
  let F := normalized j rv.fullDensity a
  let G := normalized j rp.fullDensity a
  have hF : ContDiff ℝ 1 F := normalized_smooth j rv.fullDensity
    (rv.fullSmooth.of_le (by norm_num)) a
  have hFP (q : S) : 0<F q := div_pos (rv.fullPos _) (rv.sideMassPos a)
  have hGP (q : S) : 0<G q := div_pos (rp.fullPos _) (rp.sideMassPos a)
  obtain ⟨B,hB,hBnd⟩ := normalized_value_bound j rv.fullDensity a ha hC hb hEnv
    (rv.sideMassPos a)
  have hSec (x : X) : Integrable (fun o : X=>F (x,o)) V := by
    have hPair : Continuous (fun o : X=>(x,o)) := continuous_const.prodMk continuous_id
    have hMeas := hF.continuous.comp hPair
    exact hB.mono' hMeas.aestronglyMeasurable (ae_of_all _ (fun o=>by
      rw [Real.norm_of_nonneg (hFP (x,o)).le]
      exact hBnd (x,o)))
  have hJ : Differentiable ℝ (J a) := (heatRef_smooth P hr t R a).differentiable_one
  exact on_tape hs F G (J a) hF hFP hGP hJ hSec hV hD hLaw.1 hI

end
end ColdStartV13.V0808MixedHeldOriginalCondExp
#assert_standard_axioms ColdStartV13.V0808MixedHeldOriginalCondExp.on_tape
#print axioms ColdStartV13.V0808MixedHeldOriginalCondExp.on_tape
#assert_standard_axioms ColdStartV13.V0808MixedHeldOriginalCondExp.anchored_integrable
#print axioms ColdStartV13.V0808MixedHeldOriginalCondExp.anchored_integrable
#assert_standard_axioms ColdStartV13.V0808MixedHeldOriginalCondExp.scheduled_receiver
#print axioms ColdStartV13.V0808MixedHeldOriginalCondExp.scheduled_receiver
