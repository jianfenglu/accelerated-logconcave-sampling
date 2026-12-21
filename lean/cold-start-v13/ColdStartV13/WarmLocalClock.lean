import ColdStartV13.ClockCorrectedPair
import ColdStartV13.WarmClockFibre
import ColdStartV13.LocalZeroGainExpectation

/-! The expected RN clock derivative under a warmed conditional fibre for
the actual manuscript Φ⁰. This is the exact local pairing; global
disintegration, verification of the analytic envelopes, and the
quantitative aggregate estimate are separate. -/
namespace ColdStartV13.WarmLocalClock
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainRN
open ColdStartV13.LocalZeroGainLag ColdStartV13.LocalZeroGainClock
open ColdStartV13.LocalZeroGainExpectation ColdStartV13.ClockDefectDerivative
open ColdStartV13.ClockLagDifferential ColdStartV13.ClockWeightedDivergence
open ColdStartV13.ClockWeightedPair ColdStartV13.ClockWeightedSkew ColdStartV13.ClockCorrectedPair
open ColdStartV13.WarmClockFibre ColdStartV13.ComparisonTableTree
open scoped ContDiff NNReal

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι]
variable {p : ℕ} {q L r : ℝ}

set_option maxHeartbeats 2500000 in
theorem actual_warm_phi0_clock
    (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1)
    (hF : ∀ s : ℝ, 0<s → s≤1 → ContDiff ℝ 2 (F.force s)) (x : E)
    {k : NNReal} (hLip : ∀ s∈Icc (0:ℝ) 1, LipschitzWith k (correction F hr hr1 s)) (hk : k<1)
    (ell : E→ℝ) (v₀ : E) {β g : ℝ} (hβ : β≠0)
    (zβ : E×E→E)
    (hell : Differentiable ℝ ell)
    (hScoreExact : ∀ z, fderiv ℝ ell (gainRead v₀ (g/β) z) = β • innerSL ℝ (zβ z))
    (hZ : Integrable (fun a => Real.exp (ell (gainRead v₀ (g/β) a))) (reference E))
    (hμ : Integrable (fun z : E×E => ‖z‖^2) (warm ell v₀ (g/β)))
    (b : Module.Basis ι ℝ (E×E)) (K : (E×E)→(E×E)→L[ℝ](E×E))
    (hK : Differentiable ℝ K)
    {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    let μ := warm ell v₀ (g/β)
    let U := warmPotential ell v₀ (g/β)
    let R := referencePotential (E:=E)
    let T := fun y : ℝ×(E×E) => phi0 F hr hr1 y.1 (x,y.2)
    let Φ := fun a => T (t,a)
    let M := inverseFibre Φ
    let v := fun a => velocity T (t,a)
    let ψ := scoreTest Φ R U R
    let A := fun s z => fderiv ℝ (fun w => T (s,w)) z
    let j := fun s z => Real.log (referenceDensity z)-Real.log (referenceDensity (T (s,z)))-
      Real.log (A s z).det
    let Δ := fun a => v a-fderiv ℝ Φ a (skewVelocity b U K a)
    let pA := fun a : E×E => (g • innerSL ℝ (zβ a)).comp (ContinuousLinearMap.snd ℝ E E)
    ContDiff ℝ 2 ψ →
    MemLp (fderiv ℝ U) 2 μ →
    MemLp (pull M v) 2 μ →
    Integrable (fun a => ‖fderiv ℝ (pull M v) a‖) μ →
    Integrable (traceVelocity M v) μ →
    Integrable (fun a => fderiv ℝ R (Φ a) (v a)) μ →
    (∀ z i j, b.coord i (K z (b j)) = -b.coord j (K z (b i))) →
    (∀ i, MemLp (flux b K ψ i) 2 μ) →
    (∀ i, Integrable (fun z => fderiv ℝ (flux b K ψ i) z (b i)) μ) →
    Integrable (fun a => pairedScore Φ U R M a (Δ a)) μ ∧
    HasDerivAt (fun s => ∫ z,j s z ∂μ) (∫ a,pairedScore Φ U R M a (Δ a) ∂μ) t ∧
    (∀ a w, pairedScore Φ U R M a w = pA a w +
      (fderiv ℝ R (Φ a) w-fderiv ℝ R a w-
        weightedAdjointPair (fderiv ℝ R a) (pA a) (fun z => M z-1) a w)) := by
  intro μ U R T Φ M v ψ A j Δ pA hTest hScore hPull hDP hTr hWV hSk hFℓ hFDeriv
  let : IsProbabilityMeasure (reference E) := by unfold reference; infer_instance
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  obtain ⟨hμU,hUZ⟩ := warm_Gibbs_product ell v₀ (g/β) hZ
  have hUG : μ = law (base E) U := hμU
  let : (base E).IsAddHaarMeasure := by unfold base; infer_instance
  have hu (a : E×E) : fderiv ℝ U a = fderiv ℝ R a-pA a := by
    have he := (warmPotential_hasFDerivAt ell v₀ (g/β) a (hell _)).fderiv
    rw [physical_relative_score ell v₀ hβ a (zβ a) (hScoreExact a),← (refPotential_derivative a).fderiv] at he
    exact he
  have hTestU : Differentiable ℝ U := fun a =>
    (warmPotential_hasFDerivAt ell v₀ (g/β) a (hell _)).differentiableAt
  have hR : Differentiable ℝ R := fun a => (refPotential_derivative a).differentiableAt
  have hT : ContDiff ℝ 2 T := phi0_clock_contDiff F hr hr1 hF x
  have hΦ : ContDiff ℝ 2 Φ := hT.comp (contDiff_const.prodMk contDiff_id)
  have hv : Differentiable ℝ v := ((ContinuousLinearMap.apply ℝ (E×E) ((1,0):ℝ×(E×E))).contDiff.comp
    ((hT.fderiv_right (show (1:ℕ∞ω)+1≤2 by norm_num)).comp
        (contDiff_const.prodMk contDiff_id))).differentiable one_ne_zero
  have hPos (a : E×E) : 0<(fderiv ℝ Φ a).det :=
    (fibreDerivative F hr hr1 t (hLip t ⟨ht.1.le,ht.2.le⟩) hk
      (fun s hs hs' => (hF s hs hs').of_le (by norm_num)) x a).2
  have hInv (a : E×E) : (fderiv ℝ Φ a).IsInvertible := by
    let e := LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr (hPos a).ne')
    refine ⟨e.toContinuousLinearEquiv,ContinuousLinearMap.ext ?_⟩
    intro z
    change e z = fderiv ℝ Φ a z
    exact LinearMap.equivOfIsUnitDet_apply _ _
  rw [hUG] at hScore hPull hDP hTr hWV hFℓ hFDeriv
  obtain ⟨hPairI,hPair⟩ := weighted_skew_corrected_clock (base E) b Φ R U R v K
    hΦ hInv hPos hR hTestU hR hv hK hTest hUZ hScore hPull hDP hTr hWV hSk hFℓ hFDeriv
  rw [← hUG] at hPairI hPair
  obtain ⟨_,_,hder⟩ := actual_one_node_expectation F hr hr1 hF x hLip hk μ hμ ht
  have hrw (a : E×E) : referenceCovector (T (t,a))=fderiv ℝ R (Φ a) :=
    (refPotential_derivative (T (t,a))).fderiv.symm
  change HasDerivAt (fun s => ∫ z,j s z ∂μ)
    (∫ z,referenceCovector (T (t,z)) (v z)-traceVelocity M v z ∂μ) t at hder
  simp_rw [hrw] at hder
  refine ⟨hPairI,?_,?_⟩
  · rw [← hPair]
    exact hder
  · intro a w
    have hDiv : rowDivergence (fun z => M z-1) a w=rowDivergence M a w := by
      unfold rowDivergence
      have he : (fun z => (M z-1) w) = fun z => M z w-w := by
        funext z
        simp
      rw [he,fderiv_sub_const]
    rw [pairedScore,weightedAdjointPair,hDiv,hu]
    change fderiv ℝ R (Φ a) w - (fderiv ℝ R a-pA a) (M a w)+rowDivergence M a w =
      pA a w + (fderiv ℝ R (Φ a) w-fderiv ℝ R a w-
        (fderiv ℝ R a (M a w-w)-pA a (M a w-w)-rowDivergence M a w))
    simp only [sub_apply,map_sub]
    ring

end
end ColdStartV13.WarmLocalClock
