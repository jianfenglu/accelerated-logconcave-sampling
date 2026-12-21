import ColdStartV13.VisitActualPriceOU

/-! Terminal-window coarse curvature bound of §6.2: start the actual spare OU
at p+2, estimate the unweighted unit window, and pay only joint entropy.
This is pointwise in the base precision and in the coefficient path parameter,
not an exponential bracket estimate. -/
namespace ColdStartV13.VisitTerminalCurvature
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Set Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualSpareFibreEntropy ColdStartV13.VisitActualSpareHistoryInterval
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitSpareEndpointScore
open scoped ENNReal
noncomputable section
variable {I A : Type*} [Fintype I] [MeasurableSpace A]
local notation "X" => V I
local notation "γ" => (stdGaussian X)

theorem frame_window
    (K : Kernel A X) [IsMarkovKernel K] (ρ : Measure A) [IsProbabilityMeasure ρ]
    (Orig : ℝ≥0∞) (hOrig : Orig≠∞) (hEntropy : (∫⁻ x,klDiv (K x) γ ∂ρ)≤Orig)
    {c B a : ℝ} (hc : 0≤c) (hc1 : c≤1/128) (hB : 0≤B) (ha : 10≤a)
    {M : Type*} [Fintype M] (u : M→A→X) (hu : ∀ i,Measurable (u i))
    (hFrame : ∀ x (F : X→L[ℝ]ℝ), (∑ i,‖F (u i x)‖^2)≤B*‖F‖^2) :
    let Q := fun p : ℝ=>∫⁻ x,∑ i,directionalCurvaturePrice K c (u i) p x ∂ρ
    let Z := fun p : ℝ=>∫⁻ x,∑ i,directionalMarkPrice K c (u i) p x ∂ρ
    (∫⁻ p in Icc a (a+1), Z p + Q p) ≤
      ENNReal.ofReal (5*B*(a+2)+40*B*(a+2)^3)*Orig := by
  classical
  intro Q Z
  have hZM : Measurable Z := (Finset.measurable_sum _ (fun i _ =>
      directionalMarkPrice_measurable K hc hc1 (hu i))).lintegral_prod_right'
  have hK : ∀ᵐ x ∂ρ, klDiv (K x) γ ≠∞ := by
    have hM : Measurable (fun x=>klDiv (K x) γ) := by
      simpa only [Kernel.const_apply] using Kernel.measurable_klDiv K (Kernel.const A γ)
    exact (ae_lt_top hM (hEntropy.trans_lt hOrig.lt_top).ne).mono fun _ h=>h.ne
  let v := a+2
  have hv : 10≤v := by dsimp [v]; linarith
  have hZ (p : ℝ) (hp : 10≤p) : Z p ≤ ENNReal.ofReal (5*B*p)*Orig :=
    spare_history_mark_endpoint K ρ Orig hOrig hEntropy hc hc1 hp hB u hFrame
  have hQ : (∫⁻ p in Icc a (a+1), Q p) ≤ ENNReal.ofReal (8*v^2)*Z v := by
    change (∫⁻ p in Icc a (a+1), ∫⁻ x,∑ i, _ ∂ρ) ≤ _
    have hQx (p : ℝ) (i : M) : Measurable (directionalCurvaturePrice K c (u i) p) := by
      simpa only [Function.comp_def,Function.uncurry_apply_pair] using ((directionalCurvaturePrice_measurable K hc hc1 (hu i)).comp
        (measurable_const.prodMk measurable_id : Measurable (fun x : A=>(p,x))))
    have hZx (i : M) : Measurable (directionalMarkPrice K c (u i) v) := by
      simpa only [Function.comp_def,Function.uncurry_apply_pair] using ((directionalMarkPrice_measurable K hc hc1 (hu i)).comp
        (measurable_const.prodMk measurable_id : Measurable (fun x : A=>(v,x))))
    have hQi (i : M) : Measurable (fun p=>∫⁻ x,directionalCurvaturePrice K c (u i) p x ∂ρ) :=
      (directionalCurvaturePrice_measurable K hc hc1 (hu i)).lintegral_prod_right'
    simp_rw [lintegral_finsetSum' _ (fun i _=>(hQx _ i).aemeasurable)]
    rw [lintegral_finsetSum' _ (fun i _=>(hQi i).aemeasurable)]
    dsimp only [Z]
    rw [lintegral_finsetSum' _ (fun i _=>(hZx i).aemeasurable),Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _=>source_history_directional_interval K ρ hK hc hc1 ha
      (by linarith) (by dsimp [v]; linarith) (hu i))
  have huvol : volume (Icc a (a+1)) = 1 := by rw [Real.volume_Icc]; simp
  have hZI : (∫⁻ p in Icc a (a+1),Z p) ≤ ENNReal.ofReal (5*B*v)*Orig := by
    calc
      _ ≤ ∫⁻ _ in Icc a (a+1), ENNReal.ofReal (5*B*v)*Orig := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc (μ:=volume)] with p hp
        refine (hZ p (ha.trans hp.1)).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        exact mul_le_mul_of_nonneg_left (show p≤v by dsimp [v]; linarith [hp.2]) (by positivity)
      _ = _ := by simp [huvol]
  rw [lintegral_add_left hZM]
  refine (add_le_add hZI (hQ.trans (mul_le_mul_right (hZ v hv) _))).trans_eq ?_
  rw [←mul_assoc,←add_mul,←ENNReal.ofReal_mul (by positivity : 0≤8*v^2),
    ←ENNReal.ofReal_add (by have := hv; positivity) (by have := hv; positivity)]
  unfold v
  ring_nf

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Literal source Bayesian retained kernel; no extra prior moment and no
uniform conditional entropy. The row count does not enter the bound. -/
theorem actual_frame_window
    (μ : Measure X) [IsProbabilityMeasure μ] (hKL : klDiv μ γ≠∞)
    (J : X→L[ℝ]Y) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X)
    {r B a : ℝ} (hr : r^2≤1/128) (hB : 0≤B) (ha : 10≤a)
    {M : Type*} [Fintype M] (u : M→Y→X) (hu : ∀ i,Measurable (u i))
    (hFrame : ∀ x (F : X→L[ℝ]ℝ), (∑ i,‖F (u i x)‖^2)≤B*‖F‖^2) :
    let c := r^2
    let ρ := (sourceRetainedJoint μ J r).fst
    let K := standardizedBayes μ J r
    let Q := fun p : ℝ=>∫⁻ x,∑ i,directionalCurvaturePrice K c (u i) p x ∂ρ
    let Z := fun p : ℝ=>∫⁻ x,∑ i,directionalMarkPrice K c (u i) p x ∂ρ
    (∫⁻ p in Icc a (a+1), Z p + Q p) ≤
      ENNReal.ofReal (5*B*(a+2)+40*B*(a+2)^3)*klDiv μ γ := by
  intro c ρ K Q Z
  have hr1 : r^2<1 := by linarith
  let : IsMarkovKernel K := standardizedBayes_markov μ J hr1
  exact frame_window K ρ _ hKL (actual_retained_conditional_entropy μ J hJ hr1).1 (sq_nonneg _) hr hB ha u hu hFrame

end
end ColdStartV13.VisitTerminalCurvature
#print axioms ColdStartV13.VisitTerminalCurvature.actual_frame_window
