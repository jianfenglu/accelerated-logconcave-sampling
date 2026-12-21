import ColdStartV13.GibbsLowerCurvatureTransport
import ColdStartV13.GibbsMode

/-! # Exact T₂ for every probability numerator
A continuous strongly convex reference has a mode and a squared-exponential
moment. Finite canonical KL transfers a second moment to any numerator, so
the finite-moment duality formulation entails the usual all-laws inequality.
-/
namespace ColdStartV13.GibbsTransportAllLaws
open MeasureTheory InformationTheory Filter Set InnerProductSpace
open ColdStartV13.GibbsMode ColdStartV13.GibbsCurvature
open ColdStartV13.GibbsLowerCurvatureTransport ColdStartV13.TransportFromLSI
open ColdStartV13.TauCetiPort
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [Nontrivial E] in
theorem numerator_memLp_two_of_entropy_exp_moment (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hcp : klDiv p q ≠ ∞) {a : ℝ} (ha : 0 < a) (x₀ : E)
    (hExp : Integrable (fun x => Real.exp (a*‖x-x₀‖^2)) q) :
    MemLp (id : E → E) 2 p := by
  let g (x : E) := a*‖x-x₀‖^2
  let gN (N : ℕ) (x : E) := min (g x) (N:ℝ)
  have hg : Continuous g := by unfold g; fun_prop
  have hgN (N : ℕ) : Continuous (gN N) := hg.min continuous_const
  have hg0 (x : E) : 0 ≤ g x := by dsimp [g]; positivity
  have hgn0 (N : ℕ) (x : E) : 0 ≤ gN N x := le_min (hg0 x) (by positivity)
  let C := (klDiv p q).toReal + Real.log (∫ x, Real.exp (g x) ∂q)
  have hbound (N : ℕ) : ∫ x, gN N x ∂p ≤ C := by
    have hI : Integrable (gN N) p := Integrable.of_bound (hgN N).aestronglyMeasurable (N:ℝ)
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hgn0 N x)]; exact min_le_right _ _)
    have hExpN : Integrable (fun x => Real.exp (gN N x)) q := by
      refine hExp.mono' ((hgN N).rexp.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (min_le_left _ _)
    have hle := ofReal_integral_sub_log_integral_exp_le_klDiv hI hExpN
    have hle' := ENNReal.toReal_mono hcp hle
    rw [ENNReal.toReal_ofReal'] at hle'
    have hlog : Real.log (∫ x, Real.exp (gN N x) ∂q) ≤ Real.log (∫ x, Real.exp (g x) ∂q) :=
      Real.log_le_log (integral_exp_pos hExpN) (integral_mono hExpN hExp
        (fun x => Real.exp_le_exp.mpr (min_le_left _ _)))
    dsimp [C]
    linarith only [hlog, hle', le_max_left ((∫ x, gN N x ∂p) - Real.log (∫ x, Real.exp (gN N x) ∂q)) 0]
  have hInf : (∫⁻ x, ENNReal.ofReal (g x) ∂p) ≤ ENNReal.ofReal C := by
    have hEq (x : E) : ENNReal.ofReal (g x) = ⨆ N, ENNReal.ofReal (gN N x) := by
      refine le_antisymm ?_ (iSup_le fun N => ENNReal.ofReal_le_ofReal (min_le_left _ _))
      obtain ⟨N,hN⟩ := exists_nat_gt (g x)
      exact le_iSup_of_le N (by dsimp [gN]; rw [min_eq_left hN.le])
    simp_rw [hEq]
    rw [lintegral_iSup (fun N => (hgN N).measurable.ennreal_ofReal)]
    · refine iSup_le fun N => ?_
      have hI : Integrable (gN N) p := Integrable.of_bound (hgN N).aestronglyMeasurable (N:ℝ)
        (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hgn0 N x)]; exact min_le_right _ _)
      rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall (hgn0 N))]
      exact ENNReal.ofReal_le_ofReal (hbound N)
    · intro i j hij x
      exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hij))
  have hgI : Integrable g p :=
    ⟨hg.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hg0)).mpr (hInf.trans_lt ENNReal.ofReal_lt_top)⟩
  have hI : Integrable (fun x => ‖x-x₀‖^2) p := by
    convert hgI.div_const a using 1
    funext x
    dsimp [g]
    field_simp
  have hp : MemLp (fun x => x-x₀) 2 p :=
    (memLp_two_iff_integrable_sq_norm (continuous_id.sub continuous_const).aestronglyMeasurable).mpr hI
  convert hp.add (memLp_const x₀) using 1
  ext x
  simp

omit [Nontrivial E] in
private theorem gibbs_exp_quadratic_of_mode {U : E → ℝ} {m : ℝ} (hm : 0 < m)
    (hU : Continuous U) (hsc : StrongConvexOn Set.univ m U)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) :
    Integrable (fun x => Real.exp (m/8*‖x-x₀‖^2)) (gibbs U) := by
  have hIU := gibbs_integrable_of_mode hm hsc hU x₀ hmode
  let B (x : E) := U x₀+(m/8)*‖x-x₀‖^2
  have hBi : Integrable (fun x => Real.exp (-B x)) (volume : Measure E) := by
    have hBconv : StrongConvexOn Set.univ (m/4) B := by
      refine (strongConvexOn_iff_convex).mpr ?_
      let T : E →L[ℝ] ℝ := (-(m/4)) • innerSL ℝ x₀
      have he : (fun x => B x-(m/4)/2*‖x‖^2) = (fun x => T x + (U x₀+(m/8)*‖x₀‖^2)) := by
        funext x
        dsimp [B,T]
        rw [norm_sub_sq_real]
        simp only [smul_apply,smul_eq_mul,innerSL_apply_apply,real_inner_comm x x₀]
        ring
      rw [he]
      exact (T.toLinearMap.convexOn convex_univ).add_const _
    apply gibbs_integrable_of_mode (by positivity : 0 < m/4) hBconv (by unfold B; fun_prop) x₀
    intro x
    unfold B
    simp only [sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,add_zero]
    exact le_add_of_nonneg_right (by positivity)
  rw [gibbs,integrable_tilted_iff hIU]
  refine hBi.mono' (hU.neg.rexp.mul (show Continuous (fun x => Real.exp (m/8*‖x-x₀‖^2)) by fun_prop)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [smul_eq_mul,Real.norm_of_nonneg (by positivity), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by dsimp [B]; linarith only [mode_quadratic hsc x₀ hmode x])

/-- The exact source-faithful T₂ inequality for a continuous strongly
log-concave law, for every probability numerator. -/
theorem gibbs_quadraticTransport_all (p : Measure E) [IsProbabilityMeasure p]
    {U : E → ℝ} {m : ℝ} (hm : 0 < m) (hU : Continuous U)
    (hsc : StrongConvexOn Set.univ m U) :
    ENNReal.ofReal m * primalHalfW2Sq p (gibbs U) ≤ klDiv p (gibbs U) := by
  by_cases htop : klDiv p (gibbs U) = ∞
  · rw [htop]
    exact le_top
  obtain ⟨x₀,hmode⟩ := exists_strongConvexMode hm hU hsc
  let : IsProbabilityMeasure (gibbs U) := gibbs_probability (gibbs_integrable_of_mode hm hsc hU x₀ hmode)
  have hp := numerator_memLp_two_of_entropy_exp_moment p (gibbs U) htop
    (by positivity : 0 < m/8) x₀ (gibbs_exp_quadratic_of_mode hm hU hsc x₀ hmode)
  exact gibbs_lowerOnly_quadraticTransport p hm hU hsc x₀ hmode hp

end
end ColdStartV13.GibbsTransportAllLaws
