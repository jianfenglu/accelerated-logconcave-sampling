import ColdStartV13.V0903TimeJointDomain
import ColdStartV13.V0903TimeJointIBP
import ColdStartV13.V0903TimeBorelEntropy
import ColdStartV13.V0903QuantitativeLengthDominance

namespace ColdStartV13.V0903TimeTerminalWindow
open Real MeasureTheory Set
open VisitLengthDensity VisitLengthEnds VisitLengthOmega VisitLengthBounds VisitLengthHazard
open V0903ActualLengthWindow (densitySlope densitySlope_abs lo_lt_hi)
open V0903QuantitativeLengthDominance (base)
open VisitPrecisionAverage (endPoint)
open OuterTableColumns (bracketMeasure)
open ClockSurvivalTablePrice (survivalMeasure)
open scoped ENNReal
noncomputable section

/-- Integrate the physical signed entropy equation against the genuine
controller and precision laws. Only the actual canonical D and T
must be Borel; the upper witness U can be an arbitrary payoff from a
pointwise selection. The rough cap of T is deliberately absent from
the conclusion. -/
theorem actual (d j:ℕ){L:ℝ}(hL:1≤L)(D T:ℝ→ℝ→ℝ)(U:ℝ→ℝ≥0∞)(B:ℝ)
    (mD:Measurable (fun w:Ioo lo hi×Ici (10:ℝ)=>D w.1.val w.2.val))
    (mT:Measurable (fun w:Ioo lo hi×Ici (10:ℝ)=>T w.1.val w.2.val))
    (der:∀p,10≤p→ContinuousOn (fun s=>D s p) (Icc lo hi) ∧
      (∀s∈Ioo lo hi,DifferentiableAt ℝ (fun t=>D t p) s) ∧ IntervalIntegrable (deriv (fun s=>D s p)) volume lo hi)
    (cap:∀s∈Ioo 0 hi,U s≤ENNReal.ofReal B)
    (tCap:∃R,∀s∈Ioo lo hi,(∫⁻p,ENNReal.ofReal |T s p| ∂bracketMeasure L)≤ENNReal.ofReal R):
    let C:=fun s p=>deriv (fun t=>D t p) s-(1/2:ℝ)*T s p
    (∀s∈Ioo lo hi,(∫⁻p,ENNReal.ofReal |D s p| ∂bracketMeasure L)≤U s ∧
      (∫⁻p,ENNReal.ofReal |C s p| ∂bracketMeasure L)≤U s) →
    ENNReal.ofReal (∫s,∫p,T s p ∂bracketMeasure L ∂law d j)≤2*
      (ENNReal.ofReal (cutoffConstant L)*(∫⁻s,U s ∂survivalMeasure d j)+
        ENNReal.ofReal (tailConstant L)*(ENNReal.ofReal B*ENNReal.ofReal hi)) := by
  intro C bounds
  let P:=law d j
  let Q:=bracketMeasure L
  let W:=Ioo lo hi
  let baseS:=volume.restrict W
  let :IsFiniteMeasure baseS:=⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo];exact ENNReal.ofReal_lt_top⟩
  let :IsProbabilityMeasure Q:=VisitBracketProbability.bracket_probability hL
  have inBase {s:ℝ}(hs:s∈W):s∈Ioo 0 hi:=⟨(show (0:ℝ)<lo by norm_num [lo]).trans hs.1,hs.2⟩
  have mk:=V0903TimeBorelEntropy.rate lo_lt_hi (fun p:Ici (10:ℝ)=>fun s=>D s p.val) mD
    (fun s hs p=>(der p p.property).2.1 s hs)
  have mC:Measurable (fun w:W×Ici (10:ℝ)=>C w.1.val w.2.val):=mk.sub (measurable_const.mul mT)
  obtain ⟨R,u⟩:=tCap
  have it:=V0903TimeJointDomain.native d j hL T mT u
  have ic:=V0903TimeJointDomain.native d j hL C mC (fun s hs=>((bounds s hs).2).trans (cap s (inBase hs)))
  have md:=V0903TimeJointDomain.finite baseS (ae_restrict_mem measurableSet_Ioo) hL D mD
    (fun s hs=>((bounds s hs).1).trans (cap s (inBase hs)))
  have mS:Measurable densitySlope:=by
    apply Measurable.indicator _ measurableSet_Ioo
    unfold slopeFormula precision lengthX
    fun_prop
  have sB(s):‖densitySlope s‖≤5529600*exp 1:=by
    have h:=pointwise_length_comparison d j (L:=0) le_rfl s
    norm_num [cutoffConstant,tailConstant] at h
    rw [Real.norm_eq_abs,densitySlope_abs];linarith [density_nonneg s]
  have iS:Integrable (fun w:ℝ×ℝ=>densitySlope w.1*D w.1 w.2) ((volume.restrict (Ioc lo hi)).prod Q):=by
    rw [←restrict_Ioo_eq_restrict_Ioc]
    exact md.bdd_mul (mS.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun w=>sB w.1)
  have rate:∀ᵐp ∂Q, ContinuousOn (fun s=>D s p) (Icc lo hi) ∧ (∀s∈Ioo lo hi,
      HasDerivAt (fun t=>D t p) ((1/2:ℝ)*T s p+C s p) s) ∧ IntervalIntegrable (deriv (fun s=>D s p)) volume lo hi:=by
    filter_upwards [V0903TimeJointDomain.precision_support L] with p hp
    obtain ⟨a,b,c⟩:=der p hp.1.le
    exact ⟨a,fun s hs=>((b s hs).hasDerivAt.congr_deriv (by dsimp only [C];ring)),c⟩
  have ib:=V0903TimeJointIBP.actual d j Q D T C rate it ic iS
  have innerBound (f:ℝ→ℝ):ENNReal.ofReal |∫p,f p ∂Q|≤∫⁻p,ENNReal.ofReal |f p| ∂Q:=by
    simpa only [←ofReal_norm,Real.norm_eq_abs] using enorm_integral_le_lintegral_enorm (μ:=Q) f
  let A:=∫s in lo..hi,densitySlope s*(∫p,D s p ∂Q)
  let G:=∫s,∫p,C s p ∂Q ∂P
  have pG:ENNReal.ofReal |G|≤∫⁻s,U s ∂P:=by
    apply (show ENNReal.ofReal |G|≤_ from ?_).trans
    · exact lintegral_mono_ae ((V0903TimeJointDomain.length_support d j).mono (fun s hs=>(innerBound (C s)).trans (bounds s hs).2))
    · simpa only [G,←ofReal_norm,Real.norm_eq_abs] using enorm_integral_le_lintegral_enorm (μ:=P) (fun s=>∫p,C s p ∂Q)
  have pA:ENNReal.ofReal |A|≤∫⁻s,U s ∂V0903QuantitativeLengthDominance.slope:=by
    dsimp only [A]
    rw [intervalIntegral.integral_of_le lo_lt_hi.le,integral_Ioc_eq_integral_Ioo,V0903QuantitativeLengthDominance.slope,
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ absSlope_measurable.ennreal_ofReal
        (ae_of_all _ fun _=>ENNReal.ofReal_lt_top) U]
    apply (show ENNReal.ofReal |∫s in W,densitySlope s*(∫p,D s p ∂Q)|≤
      ∫⁻s in W,ENNReal.ofReal |densitySlope s*(∫p,D s p ∂Q)| from ?_).trans
    · apply (lintegral_mono_ae ?_).trans (lintegral_mono_set (show W⊆Ioo 0 hi from fun _ hs=>inBase hs))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      simp only [Pi.mul_apply,abs_mul,densitySlope_abs,ENNReal.ofReal_mul (absSlope_nonneg _)]
      exact mul_le_mul' le_rfl ((innerBound (D s)).trans (bounds s hs).1)
    · simpa only [←ofReal_norm,Real.norm_eq_abs] using enorm_integral_le_lintegral_enorm (μ:=baseS) (fun s=>densitySlope s*(∫p,D s p ∂Q))
  have n:(∫s,∫p,T s p ∂Q ∂P)≤2*(|A|+|G|):=by
    change (1/2:ℝ)*(∫s,∫p,T s p ∂Q ∂P)= -A-G at ib
    linarith only [ib,neg_le_abs A,neg_le_abs G]
  have b:=V0903QuantitativeLengthDominance.price d j (zero_le_one.trans hL) U (ENNReal.ofReal B) cap
  apply (ENNReal.ofReal_le_ofReal n).trans
  rw [ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  rw [add_comm (ENNReal.ofReal |A|) (ENNReal.ofReal |G|)]
  exact mul_le_mul' le_rfl ((add_le_add pG pA).trans b)
end
end ColdStartV13.V0903TimeTerminalWindow
#assert_standard_axioms ColdStartV13.V0903TimeTerminalWindow.actual
