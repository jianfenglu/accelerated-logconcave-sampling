import ColdStartV13.VisitMixedBracketTail

/-! Unweighted unit-window uncertainty yields a coarse uniform bound under
the original finite precision bracket, rather than assuming pointwise
in precision control of the native Hessian expression. -/
namespace ColdStartV13.VisitImpulseLocalBracketWindow
open Set MeasureTheory Real
open ColdStartV13.VisitPrecisionAverage ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section

theorem unit_cover (F:ℝ→ℝ≥0∞) (B:ℝ≥0∞) (n:ℕ)
    (h:∀j:ℕ,j<n→(∫⁻t in Icc (10+(j:ℝ)) (10+j+1),F t)≤B):
    (∫⁻t in Ioc (10:ℝ) (10+n),F t)≤(n:ℝ≥0∞)*B :=by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0:(10:ℝ)≤10+n:=le_add_of_nonneg_right (Nat.cast_nonneg _)
    have h1:(10:ℝ)+n≤10+n+1:=by linarith
    have h2:(∫⁻t in Ioc (10+(n:ℝ)) (10+n+1),F t)≤B:=
      (lintegral_mono_set Ioc_subset_Icc_self).trans (h n (Nat.lt_succ_self n))
    have h3:=ih (fun j hj=>h j (hj.trans (Nat.lt_succ_self n)))
    rw [show (10:ℝ)+(↑(n+1):ℝ)=10+n+1 by push_cast; ring,
      ←Ioc_union_Ioc_eq_Ioc h0 h1,lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      show ((n+1:ℕ):ℝ≥0∞)=(n:ℝ≥0∞)+1 by simp,add_mul,one_mul]
    exact add_le_add h3 h2

theorem actual (L:ℕ) (hL:1≤L) (F:ℝ→ℝ≥0∞) (hF:Measurable F) (B:ℝ≥0∞)
    (h:∀j:ℕ,j<100*L→(∫⁻p in Icc (10+(j:ℝ)) (10+j+1),F p)≤B):
    (∫⁻p,F p ∂bracketMeasure (L:ℝ))≤
      ENNReal.ofReal (Real.exp 1)*(100*L:ℕ)*B :=by
  let P:=endPoint (L:ℝ)
  let τ:=volume.restrict (Ioc (10:ℝ) P)
  let g:=fun p=>ENNReal.ofReal (Real.exp (-p)/normalization (L:ℝ))
  have hg:Measurable g:=by unfold g; fun_prop
  have hL':(1:ℝ)≤L:=by exact_mod_cast hL
  change (∫⁻p,F p ∂τ.withDensity g)≤_
  rw [lintegral_withDensity_eq_lintegral_mul _ hg hF]
  calc
    _≤∫⁻p,ENNReal.ofReal (Real.exp 1)*F p ∂τ:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
      apply mul_le_mul' _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      have hN:=normalization_pos hL'
      have hg₀:=Real.exp_le_exp.mpr (neg_le_neg hp.1.le)
      apply (div_le_iff₀ hN).2
      calc
        _≤Real.exp (-10):=hg₀
        _=Real.exp 1*Real.exp (-11):=by rw [←Real.exp_add]; norm_num
        _≤_:=mul_le_mul_of_nonneg_left (normalization_lower hL') (Real.exp_pos _).le
    _=ENNReal.ofReal (Real.exp 1)*(∫⁻p,F p ∂τ):=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _≤_:=by
      rw [mul_assoc]
      apply mul_le_mul' le_rfl
      have hP:P=10+((100*L:ℕ):ℝ):=by unfold P endPoint;push_cast;rfl
      change (∫⁻p in Ioc (10:ℝ) P,F p)≤((100*L:ℕ):ℝ≥0∞)*B
      rw [hP]
      exact unit_cover F B (100*L) h

end
end ColdStartV13.VisitImpulseLocalBracketWindow
#print axioms ColdStartV13.VisitImpulseLocalBracketWindow.unit_cover
#print axioms ColdStartV13.VisitImpulseLocalBracketWindow.actual
