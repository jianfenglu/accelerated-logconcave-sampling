import ColdStartV13.ActualWarmHistory
import ColdStartV13.WarmPackedArray
import ColdStartV13.WarmFibreTail

/-! Source-level local disintegration for the physical conditional
Gaussian replacement followed by exact row reassociation. -/
namespace ColdStartV13.ActualPhysicalWarmFibre
open MeasureTheory ProbabilityTheory
open ColdStartV13.WarmBlockReassociate ColdStartV13.WarmPackedArray
open ColdStartV13.WarmClockFibre ColdStartV13.WarmHistoryKernel
open ColdStartV13.WarmFibreTail ColdStartV13.LocalZeroGainRN
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.ParametricRetainedLikelihood
open ColdStartV13.ActualWarmHistory ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian
open scoped ProbabilityTheory ENNReal
noncomputable section
variable {H : Type*} [MeasurableSpace H] {m d : ℕ}

theorem actual_physical_warm_fibre (σ : Measure H) [SFinite σ]
    (P : Kernel H (Space d)) [IsMarkovKernel P] {β : H→ℝ}
    (hβ : Measurable β) (hβ₀ : ∀ h, (β h)^2<1)
    (k : Fin (m+2)→ℝ) (hunit : ∑ j,k j^2=1)
    (iG : Fin (m+2)) (iW : Fin (m+1)) (hW : k (iG.succAbove iW)=0)
    (hG : (k iG)^2<1) :
    let J := lift (d:=d) k
    let η := ((σ ⊗ₘ retainedKernel P β).prod (stdGaussian (ArraySpace (m+2) d))).map
      (fun u : (H×Space d)×ArraySpace (m+2) d => (u.1.1,replaceProjection J u.1.2 u.2))
    let lawSplit := η.map (packedSplit (H:=H) (d:=d) iG iW)
    let e := fun h : H×(Fin m→Space d) => ell (P h.1) (β h.1)
    let y := fun h : H×(Fin m→Space d) => prefixRead k iG iW h.2
    lawSplit = lawSplit.fst ⊗ₘ historyKernel e y (k iG) := by
  intro J η lawSplit e y
  have he := parametric_ell_measurable P hβ
  have hi := retained_array_true_likelihood σ P hβ hβ₀ J (lift_isometry k hunit)
  have hZ (h : H×(Fin m→Space d)) :
    Integrable (fun a => Real.exp (ell (P h.1) (β h.1) (gainRead (y h) (k iG) a))) (reference (Space d)) :=
      (warm_normalizer_and_exp_moment _ (ell_contDiff (P h.1) (hβ₀ h.1)).continuous.measurable
        (y h) hG (ell_upper (P h.1) (hβ₀ h.1))).1
  change η = _ at hi
  dsimp only [lawSplit]
  rw [hi]
  exact physical_array_given_remaining σ k iG iW hW (fun h => ell (P h) (β h)) he hZ

end
end ColdStartV13.ActualPhysicalWarmFibre
