import ColdStartV13.VisitClockCancellation

/-! The exact skew-clock gain fit, in a real Banach norm. The only
analytic assumptions are the chosen ideal output-force slice's
derivative certificate and fitted output-row discrepancy. -/
namespace ColdStartV13.VisitClockFit

noncomputable section

open ColdStartV13.Quadrature ColdStartV13.QuadratureTail ColdStartV13.QuadratureExact
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitCoefficients
open ColdStartV13.VisitClockCancellation
open Finset
open scoped BigOperators
open ColdStartV13.QuadratureTensor ColdStartV13.QuadratureError
open MeasureTheory Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem continuous_mode (j : ℕ) : Continuous (mode j) :=
  (Polynomial.continuous _).comp (continuous_const.sub (continuous_const.mul continuous_id))

omit [CompleteSpace V] in
private theorem continuous_interpolate (n : ℕ) (f : ℝ → V) : Continuous (interpolate n f) := by
  unfold interpolate gridRead
  exact continuous_finsetSum _ fun j _ => (continuous_mode j).smul continuous_const

theorem weighted_samples_eq_integral {p : ℕ} (hp : 1 ≤ p) (f : ℝ → V) :
    ForceTree.mean (outputWeight p) (fun i => f (node ((2^p)^2) i)) =
      ∫ u in (0:ℝ)..1, interpolate ((2^p)^2) f u := by
  let n := (2^p)^2
  have h (i : Clock p) : outputWeight p i = datumWeight n (moments (fun _=>1) 1) i :=
    (time_primitive_weight hp i).symm
  unfold ForceTree.mean
  simp only [h]
  change (∑ i : Fin (n+1), datumWeight n (moments (fun _=>1) 1) i • f (node n i)) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => datumWeight n (moments (fun _=>1) 1) i • f (node n i)),← gridRead_eq]
  let b := fun j : ℕ => (2*endpointFactor n j/(n:ℝ)) •
    (∑ i ∈ Finset.range (n+1), (endpointFactor n i*Real.cos ((j:ℝ)*angle n i)) • f (node n i))
  change (∑ j ∈ Finset.range (n+1), moments (fun _ => 1) 1 j • b j) =
    ∫ u in (0:ℝ)..1, ∑ j ∈ Finset.range (n+1), mode j u • b j
  rw [intervalIntegral.integral_finsetSum (f:=fun j u => mode j u • b j)
    (fun j _ => ((continuous_mode j).smul continuous_const).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_smul_const]
  simp [moments]

theorem endpoint_quadrature_error {p M k : ℕ} (hp : 1 ≤ p)
    (hM : M ≤ (2^p)^2+1) (hFreq : 2*(k+4) ≤ M)
    {f : ℝ → V} {B : ℝ} (hB : 0 ≤ B) (cert : SliceCertificate k f B) :
    ‖(∫ u in (0:ℝ)..1, f u)-
      ForceTree.mean (outputWeight p) (fun i => f (node ((2^p)^2) i))‖ ≤
      (1+valueNorm ((2^p)^2))*baseError M k B := by
  rw [weighted_samples_eq_integral hp]
  have hf : ContinuousOn f (Icc (0:ℝ) 1) := by
    rw [← cert.value_eq]
    exact cert.continuous 0 (by omega)
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc zero_le_one)
    ((continuous_interpolate _ f).intervalIntegrable _ _)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun u => f u-interpolate ((2^p)^2) f u)
    (a:=(0:ℝ)) (b:=1) (C:=(1+valueNorm ((2^p)^2))*baseError M k B)
    (fun u hu => by
      rw [uIoc_of_le zero_le_one] at hu
      exact (interpolate_rates (by positivity) hM hFreq hB cert (Ioc_subset_Icc_self hu)).1)
  simpa using h

theorem clock_fit_of_output_error {p M k : ℕ} (hp : 1 ≤ p)
    (hM : M ≤ (2^p)^2+1) (hFreq : 2*(k+4) ≤ M)
    (G Qzero : V) (δ : ℝ) (Q : Cube p → V)
    (hZero : ∀ i : Clock p, Q (startIndex i)=Qzero)
    {f : ℝ → V} {B D : ℝ} (hB : 0 ≤ B) (cert : SliceCertificate k f B)
    (hOut : ∀ i : Clock p, ‖Q (outIndex i)-f (node ((2^p)^2) i)‖ ≤ D) :
    ‖(G+δ • (∑ j, gRow p 1 j • Q j))-
      (G+δ • (Qzero-(∫ u in (0:ℝ)..1, f u)))‖ ≤
      |δ| * (D+(1+valueNorm ((2^p)^2))*baseError M k B) := by
  rw [fitted_clock_endpoint hp δ G Qzero Q hZero,add_sub_add_left_eq_sub,← smul_sub,
    sub_sub_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  let h := fun i : Clock p => f (node ((2^p)^2) i)
  let Q' := fun i : Clock p => Q (outIndex i)
  have hw : ∑ i : Clock p, outputWeight p i = 1 := by
    unfold outputWeight
    rw [Fin.sum_univ_eq_sum_range]
    change ∑ i ∈ range ((2^p)^2+1), clenshawCurtis (gridN p) i = 1
    rw [← order_gridN p hp]
    exact weight_mass_one _ _
  have hn i : 0 ≤ outputWeight p i := (clenshawCurtis_bounds _ _).1.le
  have hQ : ‖ForceTree.mean (outputWeight p) Q'-ForceTree.mean (outputWeight p) h‖ ≤ D := by
    rw [← ForceTree.mean_sub]
    exact ForceTree.norm_mean_le (outputWeight p) hn hw _ hOut
  change ‖(∫ u in (0:ℝ)..1, f u)-ForceTree.mean (outputWeight p) Q'‖ ≤ _
  rw [show (∫ u in (0:ℝ)..1, f u)-ForceTree.mean (outputWeight p) Q' =
      (ForceTree.mean (outputWeight p) h-ForceTree.mean (outputWeight p) Q')+
      ((∫ u in (0:ℝ)..1, f u)-ForceTree.mean (outputWeight p) h) by abel]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_rev _ _).trans_le hQ)
    (endpoint_quadrature_error hp hM hFreq hB cert))


/-- The exact skew-clock gain is the primitive of the endpoint force
difference. Its derivative is the second component in
`GainActualForwardClock.v13_actual_forward_clock`. -/
theorem gain_endpoint_eq_integral {k : ℕ} {f : ℝ → V} {B : ℝ}
    (cert : SliceCertificate k f B) (Gstar : ℝ → V) (Qzero : V) (δ : ℝ)
    (hd : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt Gstar (δ • (Qzero-f u)) u) :
    Gstar 1 = Gstar 0+δ • (Qzero-(∫ u in (0:ℝ)..1, f u)) := by
  have hf : ContinuousOn f (Icc (0:ℝ) 1) := by
    rw [← cert.value_eq]
    exact cert.continuous 0 (by omega)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=Gstar) (f':=fun u=>δ • (Qzero-f u))
    (fun u hu => hd u (by simpa only [Set.uIcc_of_le zero_le_one] using hu))
    ((continuousOn_const.sub hf).const_smul δ |>.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_smul,intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable_of_Icc zero_le_one),
    intervalIntegral.integral_const,sub_zero,one_smul] at hi
  rw [hi]
  abel

theorem clock_fit_of_exact_gain {p M k : ℕ} (hp : 1 ≤ p)
    (hM : M ≤ (2^p)^2+1) (hFreq : 2*(k+4) ≤ M)
    (Gstar : ℝ → V) (Qzero : V) (δ : ℝ) (Q : Cube p → V)
    (hZero : ∀ i : Clock p, Q (startIndex i)=Qzero)
    {f : ℝ → V} {B D : ℝ} (hB : 0 ≤ B) (cert : SliceCertificate k f B)
    (hd : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt Gstar (δ • (Qzero-f u)) u)
    (hOut : ∀ i : Clock p, ‖Q (outIndex i)-f (node ((2^p)^2) i)‖ ≤ D) :
    ‖(Gstar 0+δ • (∑ j, gRow p 1 j • Q j))-Gstar 1‖ ≤
      |δ| * (D+(1+valueNorm ((2^p)^2))*baseError M k B) := by
  rw [gain_endpoint_eq_integral cert Gstar Qzero δ hd]
  exact clock_fit_of_output_error hp hM hFreq (Gstar 0) Qzero δ Q hZero hB cert hOut


end
end ColdStartV13.VisitClockFit
