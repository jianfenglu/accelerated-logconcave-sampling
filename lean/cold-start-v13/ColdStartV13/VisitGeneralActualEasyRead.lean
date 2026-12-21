import ColdStartV13.VisitGeneralEasyGram
import ColdStartV13.VisitGeneralLiteralGram
import ColdStartV13.VisitHardSourceWindow

namespace ColdStartV13.VisitGeneralActualEasyRead
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitMomentumClock ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
open ColdStartV13.VisitLiteralShiftedEasyTerm ColdStartV13.VisitKernelOUScoreMeasurability
open scoped MeasureTheory ProbabilityTheory
noncomputable section

variable {I : Type*} [Fintype I]
local notation "E" => V I
local notation "Γ" => stdGaussian E
local notation "Ω" => E×(E×E)
local notation "S" => E×E

open ColdStartV13.VisitMixedOperatorCoordinates ColdStartV13.VisitEasyMixedTerm
open ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionAugmentedHessian (hNPos)
open ColdStartV13.GibbsCurvature (gibbs)
open scoped Gradient RealInnerProductSpace MeasureTheory ProbabilityTheory
variable {K : Type*} [Fintype K] [DecidableEq I] [DecidableEq K]
local notation "F" => V K

open ColdStartV13.VisitEasyActualGram (raw_read_map)
open ColdStartV13.VisitGeneralEasyGram ColdStartV13.VisitGeneralLiteralEasy ColdStartV13.VisitGeneralLiteralGram
open ColdStartV13.VisitGeneralGainClock

open ColdStartV13.VisitRetainedOUProjection ColdStartV13.VisitPositionAugmentedHessian
open Set Filter
omit [DecidableEq I] in
theorem generic_projection_derivative
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure E) [IsProbabilityMeasure ν] (κ : Kernel E E) [IsMarkovKernel κ]
    (U l : S → G) (hm : StronglyMeasurable U) (hi : Integrable U (ν ⊗ₘ κ))
    (t : ℝ→ℝ) (p : ℝ) (ht : 0 < t p)
    (hcont : ∀ᵐ x ∂ν, Continuous (fun o => l (x,o))) :
    let μ := ν ⊗ₘ κ.prod (Kernel.const E Γ)
    let Z := fun z : Ω => (z.1,observedPair (t p) z.2)
    let M := (inferInstance : MeasurableSpace S).comap Z
    (μ[fun q : Ω => U (q.1,q.2.1) | M] =ᵐ[μ] fun q => l (Z q)) →
    ∀ᵐ q ∂μ, fderiv ℝ (fun o => l (q.1,o)) (Z q).2 = markDerivative κ U t (p,q) := by
  intro μ Z M hCE
  dsimp only [M] at hCE
  clear M
  have h := VisitExactOUProjectionDerivative.physical_projected_derivative_identification
    ν κ (t:=t p) ht hm hi hcont hCE
  have he := (integrableFibreMark_spec ν κ U hm hi).2.2.1
  have hFst : MeasurePreserving (Prod.fst : Ω→E) μ ν :=
    ⟨measurable_fst,Measure.fst_compProd ν _⟩
  have ha : ∀ᵐ x ∂ν, ∀ z : E×E, fderiv ℝ (fun o => l (x,o)) (observedPair (t p) z) =
      markDerivative κ U t (p,(x,z)) := by
    filter_upwards [h,he] with x hx heq
    intro z
    unfold markDerivative
    rw [heq]
    exact congrFun hx.2 (observedPair (t p) z)
  have hp : ∀ᵐ q ∂μ, ∀ z : E×E, fderiv ℝ (fun o => l (q.1,o)) (observedPair (t p) z) =
      markDerivative κ U t (p,(q.1,z)) := hFst.quasiMeasurePreserving.tendsto_ae ha
  exact hp.mono (fun q hq => hq q.2)


structure ProjectedMark {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure E) (κ : Kernel E E) [IsMarkovKernel κ] (a : ℝ) (t : ℝ→ℝ)
    (F₀ : S→G) (f : ℝ→S→G) : Prop where
  highMeas : StronglyMeasurable F₀
  highL2 : MemLp F₀ 2 (ν ⊗ₘ κ)
  fibreCont : ∀ᵐ p ∂(volume : Measure ℝ).restrict (Icc a (a+1)), ∀ᵐ x ∂ν,
    Continuous (fun o => f p (x,o))
  condExp : let μ := ν ⊗ₘ κ.prod (Kernel.const E Γ)
            let read := fun p (z : Ω) => (z.1,observedPair (t p) z.2)
            ∀ᵐ p ∂(volume : Measure ℝ).restrict (Icc a (a+1)),
               μ[fun z : Ω => F₀ (z.1,z.2.1) | (inferInstance : MeasurableSpace S).comap (read p)]
                 =ᵐ[μ] fun z => f p (read p z)

def easy (L : ℝ→S→ℝ) (N : E→F→L[ℝ]E) (f : ℝ→S→F) (p : ℝ) (z : S) : ℝ :=
  pair (fun k : K×I => (fderiv ℝ (fun y : E => (N y).adjoint (momScore (L p) (y,z.2))) z.1 (std k.2)) k.1)
    (fun k : K×I => fderiv ℝ (fun o => f p (z.1,o)) z.2 (std k.2) k.1)

set_option maxHeartbeats 700000 in
theorem actual_easy_retained (ν : Measure E) [IsProbabilityMeasure ν] (κ : Kernel E E) [IsMarkovKernel κ]
    (J : E→ℝ) (hJ : ContDiff ℝ 2 J) (hPSD : ∀x z, 0≤fderiv ℝ (fderiv ℝ J) x z z)
    (N : E→F→L[ℝ] E) (hN : ContDiff ℝ 1 N) (hN1 : ∀ x, ‖N x‖≤1)
    (L : ℝ→S→ℝ) (uh : S→E) (Fh : S→F) (f : ℝ→S→F)
    {gain speed : ℝ→ℝ} {a v m : ℝ}
    (w : Window gain speed a v m) (ht₀ : Measurable (time gain v))
    (hu : ProjectedMark ν κ a (time gain v) uh (fun p => posScore (L p)))
    (hf : ProjectedMark ν κ a (time gain v) Fh f) (W : ℝ)
    (hw : Measurable (fun s : ℝ×S => momScore (L s.1) s.2))
    (hLc : ∀p∈Icc a (a+1), ContDiff ℝ 2 (L p))
    (hMeasy : ∀p∈Icc a (a+1), Measurable (easy L N f p)) :
    let ζ := (volume : Measure ℝ).restrict (Icc a (a+1))
    let _μ := ν ⊗ₘ κ.prod (Kernel.const E Γ)
    let t := time gain v
    let _Z := fun p (z : Ω) => (z.1,observedPair (t p) z.2)
    let M := hNRoot J hJ N
    (∀ᵐ p ∂ζ, let ρ := retainedLower (ν ⊗ₘ κ) (t p)
      let m := fun z : S => M z.1 (momScore (L p) z)
      MemLp m 2 ρ ∧ (∫ z, ‖m z‖^2 ∂ρ)≤W) →
    (∫p, |∫z, easy L N f p z ∂retainedLower (ν ⊗ₘ κ) (t p)| ∂ζ) ≤
      (Real.sqrt (v^2/m/2)*Real.sqrt (∫z, ‖uh z‖^2 ∂ν ⊗ₘ κ) + Real.sqrt W)*
      (Real.sqrt (v^2/m/2)*Real.sqrt (∫z, ‖Fh z‖^2 ∂ν ⊗ₘ κ)) := by
  intro ζ μ t Z M hW
  let low := fun s : ℝ×Ω => momScore (L s.1) (Z s.1 s.2)
  have hz : Measurable (fun s : ℝ×Ω => (s.1,Z s.1 s.2)) := by
    unfold Z observedPair clock
    have ht' : Measurable t := ht₀
    fun_prop
  have hlM : StronglyMeasurable low := (hw.comp hz).stronglyMeasurable
  obtain ⟨hInt,hPrice⟩ := gram_raw_budget ν κ a t ht₀ J hJ hPSD N hN (fun p => momScore (L p)) hw W hW
  let D := fun (s : ℝ×Ω) i => fderiv ℝ N s.2.1 (std i)
  have hd (i : I) : StronglyMeasurable (fun s : ℝ×Ω => D s i) :=
    (((ContinuousLinearMap.apply ℝ (F →L[ℝ] E) (std i)).continuous.comp
      (hN.continuous_fderiv one_ne_zero)).stronglyMeasurable).comp_measurable
        (measurable_fst.comp measurable_snd)
  let G := fun s : ℝ×Ω => ∑ i, inner ℝ ((D s i) ((D s i).adjoint (low s))) (low s)
  have he (B : F →L[ℝ] E) (w : E) : inner ℝ (B (B.adjoint w)) w = ‖B.adjoint w‖^2 := by
    rw [← B.adjoint_inner_right,real_inner_self_eq_norm_sq]
  have hi : Integrable G (ζ.prod μ) := by simpa only [G,D,he] using hInt
  have hp : (∫ s, G s ∂ζ.prod μ) ≤ W := by simpa only [G,D,he] using hPrice
  have hsmall := literal_shifted_easy_gram_term ν κ uh Fh hu.highMeas hf.highMeas hu.highL2 hf.highL2 w ht₀
    (fun s => N s.2.1)
    (hN.continuous.stronglyMeasurable.comp_measurable (measurable_fst.comp measurable_snd))
    (fun s => hN1 s.2.1) D low hd hlM hi
  dsimp only at hsmall
  have hh := hsmall.trans (mul_le_mul_of_nonneg_right
    (add_le_add (le_refl _) (Real.sqrt_le_sqrt hp)) (by positivity))
  refine (le_of_eq ?_).trans hh
  apply integral_congr_ae
  have ht : ∀ᵐ p ∂ζ, 0 < t p := (ae_restrict_mem measurableSet_Icc).mono (fun p hp =>
    (attenuation w hp).1)
  filter_upwards [ht,ae_restrict_mem measurableSet_Icc,hf.fibreCont,hu.condExp,hf.condExp] with p htp hp hfcon huce hfce
  have hl := hLc p hp
  apply congrArg abs
  have hmap := raw_read_map ν κ (t p)
  have eq := integral_map_of_stronglyMeasurable hmap.measurable (μ:=μ) (hMeasy p hp).stronglyMeasurable
  rw [hmap.map_eq] at eq
  refine eq.trans (integral_congr_ae ?_)
  have hCo : ∀ᵐ x ∂ν, Continuous (fun o => posScore (L p) (x,o)) :=
    Filter.Eventually.of_forall (fun x => (posScore_smooth (L p) hl).continuous.comp
      (continuous_const.prodMk continuous_id))
  have hS := generic_projection_derivative ν κ uh (posScore (L p))
    hu.highMeas (hu.highL2.integrable (by norm_num)) t p htp hCo huce
  have hF := generic_projection_derivative ν κ Fh (f p)
    hf.highMeas (hf.highL2.integrable (by norm_num)) t p htp hfcon hfce
  filter_upwards [hS,hF] with z hs hfd
  unfold easy
  apply congrArg₂ pair
  · funext k
    rw [VisitShiftedActualScoreJet.actual_shifted_score_product (L p) hl N hN.differentiable_one (Z p z) k]
    change acted _ (fun j i => fderiv ℝ (fun o => posScore (L p) (z.1,o)) (Z p z).2 (std j) i) k +
        differentiated _ (fun j => momScore (L p) (Z p z) j) k = _
    rw [hs]
    rfl
  · funext k
    rw [hfd]
    rfl

end
end ColdStartV13.VisitGeneralActualEasyRead
#print axioms ColdStartV13.VisitGeneralActualEasyRead.actual_easy_retained

