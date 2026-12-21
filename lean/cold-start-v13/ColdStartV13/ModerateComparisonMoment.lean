import ColdStartV13.GibbsLowerCurvatureTransport
import ColdStartV13.ModerateDecoderMoments
import ColdStartV13.ModerateInitializationEntropy
import ColdStartV13.HeatReferenceCurvature

/-!
# The comparison-chain moment bound from finite relative entropy

This is the manuscript's use of T₂ in (three). The estimate uses the
actual transport infimum over couplings. No optimal coupling selector is
required. The single-step laws enter through their measurable phase laws
and entropy bound; no contraction proof is asserted here.
-/
namespace ColdStartV13.ModerateComparisonMoment

open Set Filter MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.TransportFromLSI ColdStartV13.GibbsCurvature
open ColdStartV13.ModerateInitializationEntropy ColdStartV13.HeatTail ColdStartV13.ExactLMCMixing
open scoped NNReal ENNReal ProbabilityTheory RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def moment2 (p : Measure E) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂p

theorem moment2_le_coupling (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    moment2 p ≤ 4*primalHalfW2Sq p q + 2*moment2 q := by
  let C := {π : Measure (E × E) // π.fst = p ∧ π.snd = q}
  let f := fun π : C => ∫⁻ z, ENNReal.ofReal (halfQuadraticCost z.1 z.2) ∂π.1
  let : Nonempty C := ⟨⟨p.prod q,Measure.fst_prod,Measure.snd_prod⟩⟩
  change moment2 p ≤ 4*(⨅ π : C, f π)+2*moment2 q
  rw [ENNReal.mul_iInf (fun h _ => False.elim ((by norm_num : (4:ℝ≥0∞) ≠ ⊤) h)),
    ENNReal.iInf_add]
  apply le_iInf
  intro π
  have hM : Measurable (fun x : E => ENNReal.ofReal (‖x‖^2)) := by fun_prop
  have hC : Measurable (fun z : E × E => ENNReal.ofReal (halfQuadraticCost z.1 z.2)) := by
    exact ENNReal.measurable_ofReal.comp
      (((continuous_fst.sub continuous_snd).norm.pow 2).div_const 2).measurable
  have hF : (∫⁻ z : E×E, ENNReal.ofReal (‖z.1‖^2) ∂π.1) = moment2 p := by
    rw [← lintegral_map hM measurable_fst, ← Measure.fst,π.2.1]
    rfl
  have hS : (∫⁻ z : E×E, ENNReal.ofReal (‖z.2‖^2) ∂π.1) = moment2 q := by
    rw [← lintegral_map hM measurable_snd, ← Measure.snd,π.2.2]
    rfl
  rw [← hF,← hS]
  unfold f
  have hMp : Measurable (fun z : E × E => ENNReal.ofReal (‖z.2‖^2)) := hM.comp measurable_snd
  rw [← lintegral_const_mul 4 hC, ← lintegral_const_mul 2 hMp,
    ← lintegral_add_left (hC.const_mul 4)]
  apply lintegral_mono
  intro z
  change ENNReal.ofReal (‖z.1‖^2) ≤ 4*ENNReal.ofReal (halfQuadraticCost z.1 z.2) +
    2*ENNReal.ofReal (‖z.2‖^2)
  rw [← ENNReal.ofReal_ofNat (n:=4),← ENNReal.ofReal_ofNat (n:=2),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_add (by unfold halfQuadraticCost; positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h := norm_le_norm_sub_add z.1 z.2
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  unfold halfQuadraticCost
  nlinarith only [hsq,sq_nonneg (‖z.1-z.2‖-‖z.2‖)]

theorem moment2_le_entropy (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {m : ℝ} (hm : 0 < m)
    (hT : ENNReal.ofReal m * primalHalfW2Sq p q ≤ klDiv p q) :
    moment2 p ≤ 4*(klDiv p q/ENNReal.ofReal m)+2*moment2 q := by
  have h : primalHalfW2Sq p q ≤ klDiv p q/ENNReal.ofReal m :=
    (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)).2
      (by rwa [mul_comm])
  refine (moment2_le_coupling p q).trans ?_
  gcongr

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem moment2_toReal (p : Measure E)
    (h : Integrable (fun x : E => ‖x‖^2) p) :
    moment2 p = ENNReal.ofReal (∫ x, ‖x‖^2 ∂p) :=
  (ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall fun _ => sq_nonneg _)).symm

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem moment2_integrable (p : Measure E) (h : moment2 p ≠ ⊤) :
    Integrable (fun x : E => ‖x‖^2) p :=
  (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (Eventually.of_forall fun _ => sq_nonneg _)).1 h

def phaseMoment2 (ν : Measure (E × E)) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (‖w.1‖^2+‖w.2‖^2) ∂ν

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem phaseMoment2_eq (ν : Measure (E × E)) :
    phaseMoment2 ν = moment2 ν.fst + moment2 ν.snd := by
  have hM : Measurable (fun x : E => ENNReal.ofReal (‖x‖^2)) := by fun_prop
  unfold phaseMoment2 moment2
  simp_rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  have hMp : Measurable (fun z : E × E => ENNReal.ofReal (‖z.1‖^2)) := hM.comp measurable_fst
  rw [lintegral_add_left hMp, ← lintegral_map hM measurable_fst,
    ← lintegral_map hM measurable_snd]
  rfl

/-- One phase law, relative to the independent position/momentum reference.
`m ≤ 1` is exactly the normalized source curvature restriction.
The explicit assumptions are precisely the two T₂ comparisons. -/
theorem phase_moment2_le_entropy (p : Measure (E × E)) [IsProbabilityMeasure p]
    (q : Measure E) [IsProbabilityMeasure q] {m : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1)
    (hX : ENNReal.ofReal m * primalHalfW2Sq p.fst q ≤ klDiv p.fst q)
    (hP : primalHalfW2Sq p.snd (stdGaussian E) ≤ klDiv p.snd (stdGaussian E))
    (hq : moment2 q ≤ ENNReal.ofReal ((Module.finrank ℝ E:ℝ)/m)) :
    phaseMoment2 p ≤ 8*(klDiv p (q.prod (stdGaussian E))/ENNReal.ofReal m) +
      ENNReal.ofReal (4*(Module.finrank ℝ E:ℝ)/m) := by
  let γ := stdGaussian E
  let ρ := q.prod γ
  let H := klDiv p ρ
  have hx : klDiv p.fst q ≤ H := by
    have h := klDiv_map_le p ρ measurable_fst
    change klDiv p.fst ρ.fst ≤ H at h
    simpa only [ρ,Measure.fst_prod] using h
  have hp : klDiv p.snd γ ≤ H := by
    have h := klDiv_map_le p ρ measurable_snd
    change klDiv p.snd ρ.snd ≤ H at h
    simpa only [ρ,Measure.snd_prod] using h
  have hi := ApproxLMCTransfer.stdGaussian_squared_norm (E:=E)
  have hG : moment2 γ ≤ ENNReal.ofReal ((Module.finrank ℝ E:ℝ)/m) := by
    rw [moment2_toReal _ hi.1,hi.2]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ hm).2
    have hh := mul_le_mul_of_nonneg_left hm₁ (by positivity : 0 ≤ (Module.finrank ℝ E:ℝ))
    simpa only [mul_one] using hh
  have hm' : ENNReal.ofReal m ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hm₁
  have ht : ENNReal.ofReal m * primalHalfW2Sq p.snd γ ≤ klDiv p.snd γ := by
    calc
      _ ≤ (1:ℝ≥0∞)*primalHalfW2Sq p.snd γ := by gcongr
      _ = _ := one_mul _
      _ ≤ _ := hP
  have hA := moment2_le_entropy p.fst q hm hX
  have hB := moment2_le_entropy p.snd γ hm ht
  rw [phaseMoment2_eq]
  refine (add_le_add hA hB).trans ?_
  have hu : 4*(klDiv p.fst q/ENNReal.ofReal m) ≤ 4*(H/ENNReal.ofReal m) := by gcongr
  have hv : 4*(klDiv p.snd γ/ENNReal.ofReal m) ≤ 4*(H/ENNReal.ofReal m) := by gcongr
  have hq' : 2*moment2 q ≤ 2*ENNReal.ofReal ((Module.finrank ℝ E:ℝ)/m) := by gcongr
  have hG' : 2*moment2 γ ≤ 2*ENNReal.ofReal ((Module.finrank ℝ E:ℝ)/m) := by gcongr
  exact (add_le_add (add_le_add hu hq') (add_le_add hv hG')).trans_eq (by
      rw [show (4*(Module.finrank ℝ E:ℝ))/m = 4*((Module.finrank ℝ E:ℝ)/m) by ring,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4), ENNReal.ofReal_ofNat]
      rw [add_add_add_comm,← add_mul,← add_mul]
      norm_num
      rfl)

open Lean Elab Term Meta in
local elab "checked_hessian_strongconvex%" : term => do
  let mod := `ColdStartV13.GibbsLowerCurvatureTransport
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod (mod ++ `strongConvex_of_hessian))

omit [MeasurableSpace E] [BorelSpace E] in
/-- A differentiable strongly convex function on finite-dimensional
Euclidean space attains its minimum. We do not assert that the mode
is the prior mode after smoothing. -/
theorem exists_strongConvex_mode [CompleteSpace E] {J' : E → ℝ}
    (hJ : Differentiable ℝ J') {m : ℝ} (hm : 0 < m)
    (hSC : StrongConvexOn univ m J') : ∃ x₀, ∀ x, J' x₀ ≤ J' x := by
  let R : ℝ := (2/m)*‖fderiv ℝ J' (0:E)‖+1
  have hR0 : 0 ≤ R := by unfold R; positivity
  have hz : (0:E) ∈ Metric.closedBall (0:E) R := Metric.mem_closedBall_self hR0
  obtain ⟨x₀,hx₀,hx⟩ := (isCompact_closedBall (0:E) R).exists_isMinOn
    ⟨0,hz⟩ hJ.continuous.continuousOn
  refine ⟨x₀,fun x => ?_⟩
  by_cases hR : x ∈ Metric.closedBall (0:E) R
  · exact hx hR
  refine (hx hz).trans ?_
  have hlarge : R < ‖x‖ := by
    rw [Metric.mem_closedBall,dist_zero_right,not_le] at hR
    exact hR
  have hG := ProxEllipsoid.strong_tangent hSC hJ (0:E) x
  rw [sub_zero] at hG
  have hnorm := (fderiv ℝ J' (0:E)).le_opNorm x
  rw [Real.norm_eq_abs] at hnorm
  have hn := (neg_le_abs (fderiv ℝ J' (0:E) x)).trans hnorm
  have hc : ‖fderiv ℝ J' (0:E)‖ ≤ (m/2)*‖x‖ := by
    have hmul := mul_le_mul_of_nonneg_left hlarge.le (show 0 ≤ m/2 by positivity)
    have he : (m/2)*R = ‖fderiv ℝ J' (0:E)‖+m/2 := by
      unfold R
      field_simp [hm.ne']
    rw [he] at hmul
    linarith only [hm,hmul]
  nlinarith only [hG,hn,mul_le_mul_of_nonneg_right hc (norm_nonneg x)]

/-- Exact source heat-smoothed reference: once the comparison marginals
have finite second moments, actual T₂ and entropy data processing give
the uniform phase bound. No reference self-centering assumption is used. -/
theorem source_phase_moment2_le_entropy [CompleteSpace E] [Nontrivial E]
    (p : Measure (E × E)) [IsProbabilityMeasure p] {F : E → ℝ}
    (hF : Differentiable ℝ F) {a : ℝ≥0} (ha : 0 < a) {κ : ℝ} (hκ : 1 ≤ κ)
    (hSC : StrongConvexOn univ ((a:ℝ)/κ) F) (hmode : ∀ x, F 0 ≤ F x)
    (hLip : LipschitzWith a (gradient F))
    (hpX : MemLp (id : E → E) 2 p.fst) (hpP : MemLp (id : E → E) 2 p.snd) :
    let μ := heatLaw (gibbs F) 1
    let m := (a:ℝ)/(κ+a)
    phaseMoment2 p ≤ 8*(klDiv p (μ.prod (stdGaussian E))/ENNReal.ofReal m) +
      ENNReal.ofReal (4*(Module.finrank ℝ E:ℝ)/m) := by
  intro μ m
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hk : 0 < κ := by linarith
  have hα : 0 < (a:ℝ)/κ := div_pos ha' hk
  have hαa : (a:ℝ)/κ ≤ a := div_le_self ha'.le hκ
  have hm : 0 < m := by unfold m; positivity
  have hm₁ : m ≤ 1 := by
    unfold m
    exact (div_le_one (by positivity)).2 (by linarith)
  have hi := gibbs_integrable_of_mode hα hSC hF.continuous 0 hmode
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hi
  let : IsProbabilityMeasure μ := HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  have hD := PosteriorMoments.lipschitz_fderiv_of_gradient hLip
  have hFD (x y : E) : ‖fderiv ℝ F x-fderiv ℝ F y‖ ≤ (a:ℝ)*‖x-y‖ := by
    simpa only [dist_eq_norm] using hD.dist_le_mul x y
  have hHeat := HeatReferenceCurvature.heat_hessian_bounds hα hαa (t:=1) one_pos hSC hF hFD hi
  obtain ⟨hJ,hJH⟩ := hHeat
  have hC : (a:ℝ)/κ/(1+(a:ℝ)/κ*1) = m := by
    unfold m
    field_simp [hk.ne',show κ+(a:ℝ) ≠ 0 by positivity]
  rw [hC] at hJH
  change ContDiff ℝ 2 (J F) at hJ
  change CurvatureBridge.HessianBounds (J F) m ((a:ℝ)/(1+(a:ℝ)*1)) at hJH
  have hJS : StrongConvexOn univ m (J F) := (checked_hessian_strongconvex%) hJ hJH
  obtain ⟨x₀,hx₀⟩ := exists_strongConvex_mode (hJ.differentiable (by norm_num)) hm hJS
  have ⟨_,_,hμ⟩ := heat_potential_density hi
  have hT : ENNReal.ofReal m*primalHalfW2Sq p.fst μ ≤ klDiv p.fst μ := by
    rw [show μ = gibbs (J F) from hμ]
    exact GibbsLowerCurvatureTransport.gibbs_lowerOnly_quadraticTransport
      p.fst hm hJ.continuous hJS x₀ hx₀ hpX
  have hP : primalHalfW2Sq p.snd (stdGaussian E) ≤ klDiv p.snd (stdGaussian E) := by
    rw [gaussian_eq_gibbs_quadratic]
    have h := GibbsLowerCurvatureTransport.gibbs_lowerOnly_quadraticTransport
      p.snd one_pos (by unfold quadratic; fun_prop) (quadratic_strongConvex 1) (0:E)
      (fun x => by unfold quadratic; simp only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]; positivity) hpP
    simpa only [ENNReal.ofReal_one,one_mul] using h
  have hRef := ModerateDecoderMoments.observation_sharp_second hF ha hκ hSC hmode hLip
  rw [observation_eq_heat] at hRef
  change Integrable (fun x : E => ‖x‖^2) μ ∧ (∫ x, ‖x‖^2 ∂μ) ≤ _ at hRef
  have hq := (moment2_toReal μ hRef.1).trans_le (ENNReal.ofReal_le_ofReal hRef.2)
  exact phase_moment2_le_entropy p μ hm hm₁ hT hP hq


end
end ColdStartV13.ModerateComparisonMoment
