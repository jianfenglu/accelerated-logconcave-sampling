import ColdStartV13.ClockWeightedPair
import ColdStartV13.ClockWeightedSkew
import ColdStartV13.ClockJacobi

/-! Eliminate the actual weighted skew correction from the local
clock integral. The correct skew test is j+V-U, not j on its own
unless the input relative score vanishes. -/
namespace ColdStartV13.ClockCorrectedPair
open MeasureTheory Filter Set
open ColdStartV13.ClockLagDifferential ColdStartV13.ClockWeightedDivergence
open ColdStartV13.ClockWeightedPair ColdStartV13.ClockWeightedSkew
open ColdStartV13.ClockJacobi
open scoped ContDiff
noncomputable section
variable {B ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [MeasurableSpace B] [BorelSpace B] [CompleteSpace B] [Fintype ι]

def inverseFibre (Φ : B→B) (z : B) : B→L[ℝ] B := Ring.inverse (fderiv ℝ Φ z)

def scoreTest (Φ : B→B) (V U W : B→ℝ) (z : B) : ℝ := defect Φ V W z+V z-U z

omit [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B] in
theorem inverseFibre_differentiableAt {Φ : B→B} {z : B} (h : ContDiffAt ℝ 2 Φ z)
    (hInv : (fderiv ℝ Φ z).IsInvertible) : DifferentiableAt ℝ (inverseFibre Φ) z := by
  obtain ⟨A,hA⟩ := hInv
  let e : (B→L[ℝ]B)ˣ := ⟨A,A.symm,by ext; simp,by ext; simp⟩
  have he : (e : B→L[ℝ]B) = fderiv ℝ Φ z := hA
  have hh := (hasFDerivAt_ringInverse (𝕜:=ℝ) e).differentiableAt
  rw [he] at hh
  change DifferentiableAt ℝ (Ring.inverse ∘ fderiv ℝ Φ) z
  exact hh.comp z ((h.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero)

omit [MeasurableSpace B] [BorelSpace B] in
set_option maxHeartbeats 1000000 in
theorem paired_on_image {Φ : B→B} {V U W : B→ℝ} {z : B}
    (hΦ : ContDiffAt ℝ 2 Φ z) (hInv : (fderiv ℝ Φ z).IsInvertible) (hP : 0<(fderiv ℝ Φ z).det)
    (hV : DifferentiableAt ℝ V z) (hU : DifferentiableAt ℝ U z)
    (hW : DifferentiableAt ℝ W (Φ z)) (v : B) :
    pairedScore Φ U W (inverseFibre Φ) z (fderiv ℝ Φ z v) =
      fderiv ℝ (scoreTest Φ V U W) z v := by
  let p := fderiv ℝ V z-fderiv ℝ U z
  let M := inverseFibre Φ
  let w := fderiv ℝ Φ z v
  have hL := exact_lag_differential hΦ hInv hP hV hW p v
  have hM := inverseFibre_differentiableAt hΦ hInv
  have hJ : DifferentiableAt ℝ (defect Φ V W) z := by
    have hT := hΦ.differentiableAt (by norm_num)
    have hD := (hΦ.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
    have hLd : DifferentiableAt ℝ ((fun a : B→L[ℝ]B => a.det) ∘ fderiv ℝ Φ) z :=
      (det_differentiable _).comp z hD
    have hLL := (Real.differentiableAt_log hP.ne').comp z hLd
    change DifferentiableAt ℝ (W ∘ Φ - V - Real.log ∘ (fun a : B→L[ℝ]B => a.det) ∘
      fderiv ℝ Φ) z
    exact ((hW.comp z hT).sub hV).sub hLL
  have hDiv : rowDivergence (fun y => M y-1) z w = rowDivergence M z w := by
    unfold rowDivergence
    change LinearMap.trace ℝ B (fderiv ℝ (fun y => M y w-w) z).toLinearMap = _
    rw [fderiv_sub_const]
  have he : fderiv ℝ (scoreTest Φ V U W) z v =
      fderiv ℝ (defect Φ V W) z v + fderiv ℝ V z v-fderiv ℝ U z v := by
    change fderiv ℝ (defect Φ V W+V-U) z v = _
    rw [fderiv_sub (hJ.add hV) hU,fderiv_add hJ hV,sub_apply,add_apply]
  rw [he]
  change pairedScore Φ U W M z w = _
  change fderiv ℝ (defect Φ V W) z v =
    fderiv ℝ W (Φ z) w - fderiv ℝ V z w -
      weightedAdjointPair (fderiv ℝ V z) p (fun y => M y-1) z w + p (w-v) at hL
  rw [hL,pairedScore,weightedAdjointPair,hDiv]
  change _ - _ + _ =
    _ - _ - (fderiv ℝ V z (M z w-w)-p (M z w-w)-_)+p (w-v)+_ - _
  simp only [map_sub,p,sub_apply]
  ring


omit [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B] [CompleteSpace B] in
theorem paired_sub {Φ : B→B} {U W : B→ℝ} {M : B→B→L[ℝ] B} {z : B}
    (hM : DifferentiableAt ℝ M z) (a b : B) :
    pairedScore Φ U W M z (a-b) =
      pairedScore Φ U W M z a - pairedScore Φ U W M z b := by
  have he (w : B) : fderiv ℝ (fun y => M y w) z =
      (ContinuousLinearMap.apply ℝ B w).comp (fderiv ℝ M z) :=
    ((ContinuousLinearMap.apply ℝ B w).hasFDerivAt.comp z hM.hasFDerivAt).fderiv
  have hs : (ContinuousLinearMap.apply ℝ B (a-b)).comp (fderiv ℝ M z) =
      (ContinuousLinearMap.apply ℝ B a).comp (fderiv ℝ M z) -
      (ContinuousLinearMap.apply ℝ B b).comp (fderiv ℝ M z) := by
    ext w
    change fderiv ℝ M z w (a-b) = fderiv ℝ M z w a - fderiv ℝ M z w b
    exact map_sub _ _ _
  unfold pairedScore rowDivergence
  simp_rw [he,hs,map_sub,ContinuousLinearMap.toLinearMap_sub,(LinearMap.trace ℝ B).map_sub]
  ring

set_option maxHeartbeats 1300000 in
/-- Exact warmed law clock balance with the skew part removed. The same
quantity `pairedScore` is tested at the rendered velocity and at Delta. -/
theorem weighted_skew_corrected_clock (base : Measure B) [base.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ B) (Φ : B→B) (V U W : B→ℝ) (v : B→B) (K : B→B→L[ℝ] B)
    (hΦ : ContDiff ℝ 2 Φ)
    (hInv : ∀ z, (fderiv ℝ Φ z).IsInvertible) (hPos : ∀ z, 0<(fderiv ℝ Φ z).det)
    (hV : Differentiable ℝ V) (hU : Differentiable ℝ U) (hW : Differentiable ℝ W)
    (hv : Differentiable ℝ v) (hK : Differentiable ℝ K)
    (hTest : ContDiff ℝ 2 (scoreTest Φ V U W))
    (hZ : Integrable (fun z => Real.exp (-U z)) base)
    (hScore : MemLp (fderiv ℝ U) 2 (law base U))
    (hPull : MemLp (pull (inverseFibre Φ) v) 2 (law base U))
    (hDP : Integrable (fun z => ‖fderiv ℝ (pull (inverseFibre Φ) v) z‖) (law base U))
    (hTr : Integrable (traceVelocity (inverseFibre Φ) v) (law base U))
    (hWV : Integrable (fun z => fderiv ℝ W (Φ z) (v z)) (law base U))
    (hSk : ∀ z i j, b.coord i (K z (b j)) = -b.coord j (K z (b i)))
    (hF : ∀ i, MemLp (flux b K (scoreTest Φ V U W) i) 2 (law base U))
    (hFD : ∀ i, Integrable (fun z => fderiv ℝ (flux b K (scoreTest Φ V U W) i) z (b i))
      (law base U)) :
    let Δ := fun z => v z-fderiv ℝ Φ z (skewVelocity b U K z)
    Integrable (fun z => pairedScore Φ U W (inverseFibre Φ) z (Δ z)) (law base U) ∧
    (∫ z, fderiv ℝ W (Φ z) (v z)-traceVelocity (inverseFibre Φ) v z ∂law base U) =
      ∫ z, pairedScore Φ U W (inverseFibre Φ) z (Δ z) ∂law base U := by
  intro Δ
  let M := inverseFibre Φ
  have hM : Differentiable ℝ M := fun z => inverseFibre_differentiableAt hΦ.contDiffAt (hInv z)
  obtain ⟨hvI,hvE⟩ := actual_weighted_clock_pair base Φ U W M v
    hU hM hv hZ hScore hPull hDP hTr hWV
  obtain ⟨hsI,hsE⟩ := skew_stationary_gibbs base b U K (scoreTest Φ V U W)
    hU hK hTest hZ hSk hScore hF hFD
  have he (z : B) : pairedScore Φ U W M z (Δ z) =
      pairedScore Φ U W M z (v z)-fderiv ℝ (scoreTest Φ V U W) z (skewVelocity b U K z) := by
    change pairedScore Φ U W M z (v z-fderiv ℝ Φ z (skewVelocity b U K z)) = _
    rw [paired_sub (hM z),paired_on_image hΦ.contDiffAt (hInv z) (hPos z) (hV z) (hU z) (hW _)]
  refine ⟨(hvI.sub hsI).congr (Eventually.of_forall fun z => (he z).symm),?_⟩
  change (∫ z, fderiv ℝ W (Φ z) (v z)-traceVelocity M v z ∂law base U) =
    ∫ z, pairedScore Φ U W M z (Δ z) ∂law base U
  have hsub := integral_sub hvI hsI
  change (∫ z, pairedScore Φ U W M z (v z)-fderiv ℝ (scoreTest Φ V U W) z (skewVelocity b U K z) ∂law base U) = _ at hsub
  simp_rw [he]
  rw [hsub,hsE,sub_zero]
  exact hvE

end
end ColdStartV13.ClockCorrectedPair
