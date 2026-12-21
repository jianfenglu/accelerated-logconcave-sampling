import ColdStartV13.StandardAxiomAudit
import ColdStartV13.OuterTableColumnBridges

/-! The source's exact exponential bracket of the union of unit windows,
obtained by translating the upper windows by two. -/
namespace ColdStartV13.VisitActualWeightedPrecision
open MeasureTheory Set Filter Finset
open ColdStartV13.VisitPrecisionAverage ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section

private def ew (p : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-p))

private theorem ew_measurable : Measurable ew := by unfold ew; fun_prop

private theorem ew_antitone : Antitone ew := fun _ _ h =>
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg h))

private theorem ew_translate_3 (p : ℝ) : ew p = ENNReal.ofReal (Real.exp 3)*ew (p+3) := by
  unfold ew
  rw [←ENNReal.ofReal_mul (Real.exp_nonneg _),←Real.exp_add]
  congr 2
  ring

set_option maxHeartbeats 250000 in
private theorem exp_weighted_window (Q K : ℝ→ℝ≥0∞) (hQ : Measurable Q) (hK : Measurable K)
    (a : ℝ) (C : ℝ≥0∞)
    (hW : ∀ v ∈ Ioc (a+2) (a+3), (∫⁻ p in Ioc a (a+1), Q p) ≤ C*K v) :
    (∫⁻ p in Ioc a (a+1), ew p*Q p) ≤
      (C*ENNReal.ofReal (Real.exp 3))*(∫⁻ p in Ioc (a+2) (a+3),ew p*K p) := by
  let U := Ioc (a+2) (a+3)
  let R := ∫⁻ p in Ioc a (a+1), Q p
  have hU : (volume : Measure ℝ).restrict U univ = 1 := by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,show U=Ioc (a+2) (a+3) from rfl,
      Real.volume_Ioc,show a+3-(a+2)=1 by ring,ENNReal.ofReal_one]
  calc
    _ ≤ ∫⁻ p in Ioc a (a+1), ew a*Q p := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc (μ:=volume)] with p hp
      exact mul_le_mul_left (ew_antitone hp.1.le) _
    _ = ew a*R := lintegral_const_mul _ hQ
    _ = ∫⁻ _ in U, ew a*R := by rw [lintegral_const,hU,mul_one]
    _ ≤ ∫⁻ v in U,(C*ENNReal.ofReal (Real.exp 3))*(ew v*K v) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet U from measurableSet_Ioc)] with v hv
      have hWv : R ≤ C*K v := hW v hv
      have hA : ew a ≤ ENNReal.ofReal (Real.exp 3)*ew v := by
        rw [ew_translate_3 a]
        exact mul_le_mul_right (ew_antitone hv.2) _
      calc
        _ ≤ (ENNReal.ofReal (Real.exp 3)*ew v)*(C*K v) := mul_le_mul' hA hWv
        _ = _ := by ac_rfl
    _ = _ := lintegral_const_mul _ (ew_measurable.mul hK)

private theorem exp_windows (Q K : ℝ→ℝ≥0∞) (hQ : Measurable Q) (hK : Measurable K)
    (a : ℝ) (N : ℕ) (C : ℝ≥0∞)
    (hW : ∀ j : ℕ, j<N → ∀ v ∈ Ioc (a+j+2) (a+j+3),
      (∫⁻ p in Ioc (a+j) (a+j+1), Q p) ≤ C*K v) :
    (∫⁻ p in Ioc a (a+N), ew p*Q p) ≤
      (C*ENNReal.ofReal (Real.exp 3))*(∫⁻ p in Ioc (a+2) (a+N+2), ew p*K p) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hn : (0:ℝ)≤n := by positivity
    have hQ' := ih (fun j hj => hW j (hj.trans (Nat.lt_succ_self n)))
    have hJ := exp_weighted_window Q K hQ hK (a+n) C (hW n (Nat.lt_succ_self n))
    have hQunion : Ioc a (a+n) ∪ Ioc (a+n) (a+n+1) = Ioc a (a+n+1) :=
      Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)
    have hKunion : Ioc (a+2) (a+n+2) ∪ Ioc (a+n+2) (a+n+3) = Ioc (a+2) (a+n+3) :=
      Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)
    rw [Nat.cast_succ,show a+((n:ℝ)+1)=a+n+1 by ring,
      ←hQunion,lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      show a+(n:ℝ)+1+2=a+n+3 by ring,
      ←hKunion,lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),mul_add]
    exact add_le_add hQ' hJ

set_option maxHeartbeats 350000 in
theorem shifted_precision_bracket_integral_tail
    (Q K : ℝ→ℝ≥0∞) (hQ : Measurable Q) (hK : Measurable K)
    (L : ℕ) (hL : 1≤L) (C B : ℝ≥0∞)
    (hW : ∀ j : ℕ, j<100*L → ∀ v : ℝ, v ∈ Ioc (10+(j:ℝ)+2) (10+(j:ℝ)+3) →
      (∫⁻ p in Ioc (10+(j:ℝ)) (10+(j:ℝ)+1), Q p) ≤ C*K v)
    (hB : (∫⁻ v in Ioc (endPoint L) (endPoint L+2), K v) ≤ 2*B) :
    (∫⁻ p, Q p ∂bracketMeasure L) ≤ (C*ENNReal.ofReal (Real.exp 3))*
      ((∫⁻ p, K p ∂bracketMeasure L) + ENNReal.ofReal (2*Real.exp (1-100*(L:ℝ)))*B) := by
  let P := endPoint L
  let N := normalization L
  let c := C*ENNReal.ofReal (Real.exp 3)
  let n := ENNReal.ofReal N
  have hL' : (1:ℝ)≤L := by exact_mod_cast hL
  have hn : 0<N := normalization_pos hL'
  have hP : (10:ℝ)≤P := by unfold P endPoint; linarith
  have hW' := exp_windows Q K hQ hK 10 (100*L) C hW
  push_cast at hW'
  change (∫⁻ p in Ioc 10 P, ew p*Q p) ≤ c*(∫⁻ p in Ioc ((10:ℝ)+2) (P+2), ew p*K p) at hW'
  have hSp : (∫⁻ p in Ioc ((10:ℝ)+2) (P+2), ew p*K p) ≤
      (∫⁻ p in Ioc 10 P, ew p*K p) + ENNReal.ofReal (2*Real.exp (-P))*B := by
    calc
      _ ≤ ∫⁻ p in Ioc 10 (P+2), ew p*K p :=
        lintegral_mono_set (Ioc_subset_Ioc_left (by norm_num))
      _ = (∫⁻ p in Ioc 10 P, ew p*K p) + ∫⁻ p in Ioc P (P+2), ew p*K p := by
        rw [←Ioc_union_Ioc_eq_Ioc hP (by linarith : P≤P+2),
          lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
      _ ≤ _ := by
        apply add_le_add_right
        calc
          _ ≤ ∫⁻ v in Ioc P (P+2), ew P*K v := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioc (μ:=volume)] with v hv
            exact mul_le_mul_left (ew_antitone hv.1.le) _
          _ = ew P*(∫⁻ v in Ioc P (P+2), K v) := lintegral_const_mul _ hK
          _ ≤ ew P*(2*B) := mul_le_mul' le_rfl hB
          _ = ENNReal.ofReal (2*Real.exp (-P))*B := by
            rw [←mul_assoc,mul_comm (ew P),←ENNReal.ofReal_ofNat,ew,
              ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
  have hbr (f : ℝ→ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ p, f p ∂bracketMeasure L) = n⁻¹*(∫⁻ p in Ioc 10 P, ew p*f p) := by
    have hD : Measurable (fun p : ℝ => ENNReal.ofReal (Real.exp (-p)/N)) := by fun_prop
    unfold bracketMeasure
    change (∫⁻ p, f p ∂((volume.restrict (Ioc 10 P)).withDensity
      (fun t => ENNReal.ofReal (Real.exp (-t)/N)))) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hD hf]
    have hMF : Measurable (fun p => ew p*f p) := ew_measurable.mul hf
    rw [←lintegral_const_mul _ hMF]
    apply lintegral_congr
    intro p
    change ENNReal.ofReal (Real.exp (-p)/N)*f p = n⁻¹*(ew p*f p)
    rw [ENNReal.ofReal_div_of_pos hn,div_eq_mul_inv]
    change (ew p*n⁻¹)*f p = n⁻¹*(ew p*f p)
    ac_rfl
  have hEnd : n⁻¹*ENNReal.ofReal (2*Real.exp (-P)) ≤ ENNReal.ofReal (2*Real.exp (1-100*(L:ℝ))) := by
    rw [mul_comm,←div_eq_mul_inv]
    change ENNReal.ofReal (2*Real.exp (-P))/ENNReal.ofReal N ≤ _
    rw [←ENNReal.ofReal_div_of_pos hn]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ hn).2
    calc
      _ = (2*Real.exp (1-100*(L:ℝ)))*Real.exp (-11) := by
        rw [mul_assoc,←Real.exp_add]
        congr 2
        unfold P endPoint
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (normalization_lower hL') (by positivity)
  rw [hbr Q hQ,hbr K hK]
  calc
    _ ≤ n⁻¹*(c*((∫⁻ p in Ioc 10 P, ew p*K p)+ENNReal.ofReal (2*Real.exp (-P))*B)) :=
      mul_le_mul_right (hW'.trans (mul_le_mul_right hSp c)) _
    _ = c*(n⁻¹*(∫⁻ p in Ioc 10 P, ew p*K p)+(n⁻¹*ENNReal.ofReal (2*Real.exp (-P)))*B) := by
      rw [mul_left_comm,mul_add,←mul_assoc]
    _ ≤ _ := mul_le_mul_right (add_le_add_right (mul_le_mul_left hEnd B) _) _

end
end ColdStartV13.VisitActualWeightedPrecision
#assert_standard_axioms ColdStartV13.VisitActualWeightedPrecision.shifted_precision_bracket_integral_tail
