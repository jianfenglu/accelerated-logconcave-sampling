import ColdStartV13.VisitMeanForceRawCouplingLift

namespace ColdStartV13.VisitMeanForceSameRawPressureCost
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

variable {Ω E F : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
private theorem square_triangle (a b c : F) :
    ‖a-c‖^2 ≤ 2*‖a-b‖^2+2*‖b-c‖^2 := by
  have h : ‖a-c‖≤‖a-b‖+‖b-c‖ := by
    rw [show a-c=(a-b)+(b-c) by abel]
    exact norm_add_le _ _
  have H := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [H,sq_nonneg (‖a-b‖-‖b-c‖)]

/-- The actual dynamic read and the static fitted-reference coupling
act on exactly one original raw sample. No new choice of raw law, no
optimal joint-selection assumption, and no unweighted surrogate cost. -/
theorem actual (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω→E) (hf : Measurable f)
    (T : Ω→Ω) (hT : Measurable T) (ψ : E→F) {L : ℝ≥0} (hψ : LipschitzWith L ψ)
    (π : Measure (E×E)) [IsProbabilityMeasure π] (hπ : π.fst=μ.map f)
    (A B : ℝ≥0∞)
    (hA : (∫⁻ z, ENNReal.ofReal (‖ψ (f (T z))-ψ (f z)‖^2) ∂μ)≤A)
    (hB : (∫⁻ z, ENNReal.ofReal (‖z.1-z.2‖^2) ∂π)≤B) :
    ∃ J : Measure (Ω×E), IsProbabilityMeasure J ∧ J.fst=μ.map T ∧ J.snd=π.snd ∧
      (∫⁻ z, ENNReal.ofReal (‖ψ (f z.1)-ψ z.2‖^2) ∂J) ≤
        2*A+ENNReal.ofReal (2*(L:ℝ)^2)*B := by
  obtain ⟨J₀,hRaw,hRef,hPaid⟩ := VisitMeanForceRawCouplingLift.actual μ f hf π hπ
  let _ : IsProbabilityMeasure J₀ := ⟨by rw [←Measure.fst_univ,hRaw,measure_univ]⟩
  let M := fun z:Ω×E=>(T z.1,z.2)
  have hM : Measurable M := (hT.comp measurable_fst).prodMk measurable_snd
  let J := J₀.map M
  let hJ : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).2 inferInstance
  have hJ₀ : J.fst=μ.map T := by
    change (J₀.map M).map Prod.fst=μ.map T
    rw [Measure.map_map measurable_fst hM]
    change J₀.map (T ∘ Prod.fst)=_
    rw [←Measure.map_map hT measurable_fst]
    exact congrArg (fun ν : Measure Ω=>ν.map T) hRaw
  have hJ₁ : J.snd=π.snd := by
    change (J₀.map M).map Prod.snd=π.snd
    rw [Measure.map_map measurable_snd hM]
    exact hRef
  refine ⟨J,hJ,hJ₀,hJ₁,?_⟩
  let dyn := fun z:Ω=>ENNReal.ofReal (‖ψ (f (T z))-ψ (f z)‖^2)
  let stat := fun z:E×E=>ENNReal.ofReal (‖z.1-z.2‖^2)
  let cost := fun z:Ω×E=>ENNReal.ofReal (‖ψ (f z.1)-ψ z.2‖^2)
  let P := fun z:Ω×E=>(f z.1,z.2)
  let c := ENNReal.ofReal (2*(L:ℝ)^2)
  have hψM : Measurable ψ := hψ.continuous.measurable
  have hd : Measurable dyn := by unfold dyn; fun_prop
  have hs : Measurable stat := by unfold stat; fun_prop
  have hp : Measurable P := (hf.comp measurable_fst).prodMk measurable_snd
  have hc : Measurable cost := by unfold cost; fun_prop
  have hDyn : (∫⁻ z, dyn z.1 ∂J₀)≤A := by
    have h := lintegral_map hd measurable_fst (μ:=J₀)
    change (∫⁻ z,dyn z ∂J₀.fst)=_ at h
    rw [hRaw] at h
    exact h.symm.le.trans hA
  have hStat : (∫⁻ z, stat (P z) ∂J₀)≤B := by
    have h := lintegral_map hs hp (μ:=J₀)
    rw [hPaid] at h
    exact h.symm.le.trans hB
  change (∫⁻ z,cost z ∂J₀.map M)≤2*A+c*B
  rw [lintegral_map hc hM]
  have hpt (z:Ω×E) : cost (M z)≤2*dyn z.1+c*stat (P z) := by
    have h := square_triangle (ψ (f (T z.1))) (ψ (f z.1)) (ψ z.2)
    have hL := hψ.norm_sub_le (f z.1) z.2
    have hL₂ := pow_le_pow_left₀ (norm_nonneg _) hL 2
    rw [mul_pow] at hL₂
    have H : ‖ψ (f (T z.1))-ψ z.2‖^2≤
        2*‖ψ (f (T z.1))-ψ (f z.1)‖^2+(2*(L:ℝ)^2)*‖f z.1-z.2‖^2 := by
      nlinarith only [h,hL₂]
    have HH := ENNReal.ofReal_le_ofReal H
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ)),
      ENNReal.ofReal_mul (by positivity : 0≤2*(L:ℝ)^2)] at HH
    simpa only [ENNReal.ofReal_ofNat,c,cost,M,dyn,stat,P] using HH
  calc
    (∫⁻ z,cost (M z) ∂J₀)≤∫⁻ z,2*dyn z.1+c*stat (P z) ∂J₀ := lintegral_mono hpt
    _=2*(∫⁻ z,dyn z.1 ∂J₀)+c*(∫⁻ z,stat (P z) ∂J₀) := by
      have h₂ : (2:ℝ≥0∞)≠⊤ := by simp
      have hc' : c≠⊤ := ENNReal.ofReal_ne_top
      let U := fun z:Ω×E=>dyn z.1
      let V := fun z:Ω×E=>stat (P z)
      have hU : Measurable U := hd.comp measurable_fst
      change (∫⁻ z,2*U z+c*V z ∂J₀)=2*(∫⁻ z,U z ∂J₀)+c*(∫⁻ z,V z ∂J₀)
      calc
        _ = (∫⁻ z,2*U z ∂J₀)+(∫⁻ z,c*V z ∂J₀) := lintegral_add_left (hU.const_mul 2) _
        _ = _ := congrArg₂ (·+·) (lintegral_const_mul' 2 U h₂) (lintegral_const_mul' c V hc')
    _≤2*A+c*B := add_le_add (mul_le_mul' le_rfl hDyn) (mul_le_mul' le_rfl hStat)
end
end ColdStartV13.VisitMeanForceSameRawPressureCost
#print axioms ColdStartV13.VisitMeanForceSameRawPressureCost.actual
