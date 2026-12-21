import ColdStartV13.HeatRightDeBruijn
import ColdStartV13.Reuse.TauCeti.EntropyDual

/-!
# A moment-free integrable entropy envelope for the wider heat law

A convex Gibbs reference has an exponential moment of its own
nonnegative shifted potential. Finite KL transfers the corresponding
first moment of that observable, without a position second moment.
-/

namespace ColdStartV13.HeatFisherEntropyEnvelope

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution
open ColdStartV13.HeatTail ColdStartV13.HeatEquation ColdStartV13.HeatEndpoint
open ColdStartV13.HeatShortTimeDrops ColdStartV13.HeatPosteriorLowerOnly ColdStartV13.TauCetiPort
open scoped ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Lean Elab Term Meta in
local elab "checked_entropy_envelope%" ns:ident nm:ident : term => do
  let mod := `ColdStartV13 ++ ns.getId
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ nm.getId))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A nonnegative continuous observable with a finite reference exponential
moment has a finite expectation under any probability with finite KL. -/
theorem integrable_of_entropy_exp_moment (p q : Measure E)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] {g : E → ℝ}
    (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (hK : klDiv p q ≠ ∞) (hExp : Integrable (fun x => Real.exp (g x)) q) :
    Integrable g p := by
  let gN := fun n : ℕ => fun x => min (g x) (n:ℝ)
  have hgN (n : ℕ) : Continuous (gN n) := hg.min continuous_const
  have hgn0 (n : ℕ) (x : E) : 0 ≤ gN n x := le_min (hg0 x) (Nat.cast_nonneg n)
  let C := (klDiv p q).toReal + Real.log (∫ x, Real.exp (g x) ∂q)
  have hI (n : ℕ) : Integrable (gN n) p :=
    Integrable.of_bound (hgN n).aestronglyMeasurable (n:ℝ)
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hgn0 n x)]; exact min_le_right _ _)
  have hbound (n : ℕ) : ∫ x, gN n x ∂p ≤ C := by
    have hExpN : Integrable (fun x => Real.exp (gN n x)) q := by
      refine hExp.mono' ((hgN n).rexp.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (min_le_left _ _)
    have hle := ENNReal.toReal_mono hK (ofReal_integral_sub_log_integral_exp_le_klDiv (hI n) hExpN)
    rw [ENNReal.toReal_ofReal'] at hle
    have hLog := Real.log_le_log (integral_exp_pos hExpN)
      (integral_mono hExpN hExp (fun x => Real.exp_le_exp.mpr (min_le_left _ _)))
    dsimp [C]
    linarith only [hLog,hle,le_max_left ((∫ x, gN n x ∂p)-Real.log (∫ x, Real.exp (gN n x) ∂q)) 0]
  refine ⟨hg.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg0)).mpr ?_⟩
  have hEq (x : E) : ENNReal.ofReal (g x) = ⨆ n, ENNReal.ofReal (gN n x) := by
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n,hn⟩ := exists_nat_gt (g x)
    exact le_iSup_of_le n (by dsimp [gN]; rw [min_eq_left hn.le])
  simp_rw [hEq]
  rw [lintegral_iSup (fun n => (hgN n).measurable.ennreal_ofReal)]
  · apply lt_of_le_of_lt (b:=ENNReal.ofReal C) _ ENNReal.ofReal_lt_top
    refine iSup_le fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hI n) (Eventually.of_forall (hgn0 n))]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  · intro i j hij x
    exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hij))

/-- A convex reference's potential halves under affine contraction; its
normalized Gibbs law has a squared-root density exponential moment. -/
theorem convex_gibbs_shiftedPotential_exp_half {V : E → ℝ} (hV : Continuous V)
    (hVc : ConvexOn ℝ univ V)
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (c : ℝ) : Integrable (fun x => Real.exp ((V x+c)/2)) (gibbs V) := by
  apply (integrable_tilted_iff hIV _).2
  have hs : Integrable (fun x => Real.exp (-V ((1/2:ℝ) • x))) (volume : Measure E) :=
    hIV.comp_smul (by norm_num : (1/2:ℝ) ≠ 0)
  refine (hs.const_mul (Real.exp ((V 0+c)/2))).mono'
    (hV.neg.rexp.mul (((hV.add continuous_const).div_const _).rexp)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [smul_eq_mul,Real.norm_of_nonneg (by positivity),← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hx := hVc.2 (mem_univ x) (mem_univ 0) (show 0 ≤ (1/2:ℝ) by norm_num)
    (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  simp only [smul_zero,add_zero,smul_eq_mul] at hx
  linarith only [hx]

/-- The wider negative log-normalizer is integrable against the actual
wider numerator heat law for every finite-KL initial probability. -/
theorem heat_log_normalizer_integrable [Nontrivial E] (p : Measure E)
    [IsProbabilityMeasure p] {W : E → ℝ} {h T : ℝ}
    (hW : Continuous W) (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 ≤ h) (hsc : StrongConvexOn univ h W) (hT : 0 < T)
    (hK : klDiv p (gibbs W) ≠ ∞) :
    Integrable (fun x => -Real.log (normalizer (gibbs W) T x)) (heatLaw p T) := by
  let q := gibbs W
  let V := smoothedPotential q (Real.sqrt T)
  let C := Real.log (prefactor E T)
  let : IsProbabilityMeasure q := gibbs_probability hIW
  let : IsProbabilityMeasure (heatLaw p T) := isProbabilityMeasure_heatLaw p T
  let : IsProbabilityMeasure (heatLaw q T) := isProbabilityMeasure_heatLaw q T
  obtain ⟨hIV,heq⟩ := heatLaw_eq_gibbs_smoothed q hT
  have hVC := smoothedPotential_contDiff q (Real.sqrt_pos.mpr hT)
  have hH : ColdStartV13.CurvatureBridge.HessianBounds V 0 T⁻¹ := by
    intro x u
    constructor
    · rw [zero_mul]
      exact (by positivity : 0 ≤ h/(1+h*T)*‖u‖^2).trans
        (by simpa only [Real.sq_sqrt hT.le] using
          smoothed_gibbs_hessian_lowerOnly hW hIW hh hsc (Real.sqrt_pos.mpr hT) x u)
    · have hv := posterior_hessian_eq q (Real.sqrt_pos.mpr hT) x u u
      rw [real_inner_self_eq_norm_sq,Real.sq_sqrt hT.le] at hv
      change fderiv ℝ (fderiv ℝ V) x u u ≤ _
      rw [hv]
      exact sub_le_self _ (mul_nonneg (by positivity) (covarianceBilin_self_nonneg u))
  have hVs : StrongConvexOn univ 0 V :=
    (checked_entropy_envelope% GibbsLowerCurvatureTransport strongConvex_of_hessian) hVC hH
  have hVc : ConvexOn ℝ univ V := hVs.convexOn (fun _ => by positivity)
  have hcEq : (fun x => -Real.log (normalizer q T x)) = fun x => V x+C := by
    funext x
    have hneg := congrFun
      ((checked_entropy_envelope% HeatPositiveCurvatureDeBruijn actual_negLogDensity_eq) q hT) x
    change -Real.log (density q T x) = V x at hneg
    rw [← hneg,density,Real.log_mul
      ((checked_entropy_envelope% HeatEquation prefactor_pos) (E:=E) hT).ne'
      ((checked_entropy_envelope% HeatEquation normalizer_pos) q hT x).ne']
    dsimp only [C]
    ring
  have hExp := convex_gibbs_shiftedPotential_exp_half hVC.continuous hVc hIV C
  rw [← heq] at hExp
  change Integrable (fun x => Real.exp ((V x+C)/2)) (heatLaw q T) at hExp
  simp_rw [← congrFun hcEq] at hExp
  have hnn (x : E) : 0 ≤ -Real.log (normalizer q T x)/2 := by
    have hn : normalizer q T x ≤ 1 := by
      unfold normalizer
      calc
        (∫ y, weight T x y ∂q) ≤ ∫ _y, (1:ℝ) ∂q :=
          integral_mono ((checked_entropy_envelope% HeatEquation integrable_weight) q hT x)
            (integrable_const _) ((checked_entropy_envelope% HeatEquation weight_le_one) hT x)
        _ = 1 := by simp
    have hl := Real.log_nonpos ((checked_entropy_envelope% HeatEquation normalizer_pos) q hT x).le hn
    linarith
  have hC : Continuous (fun x => -Real.log (normalizer q T x)/2) := by
    rw [show (fun x => -Real.log (normalizer q T x)/2) = fun x => (V x+C)/2 from
      funext fun x => congrArg (· / 2) (congrFun hcEq x)]
    exact (hVC.continuous.add continuous_const).div_const _
  have hK' := ne_of_lt ((heatLaw_klDiv_le p q T).trans_lt hK.lt_top)
  have hi := integrable_of_entropy_exp_moment (heatLaw p T) (heatLaw q T) hC hnn hK' hExp
  convert hi.const_mul 2 using 1
  funext x
  ring

end
end ColdStartV13.HeatFisherEntropyEnvelope
