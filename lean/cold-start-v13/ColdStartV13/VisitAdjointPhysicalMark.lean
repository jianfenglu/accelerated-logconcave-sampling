import ColdStartV13.VisitPositionBesselMark

namespace ColdStartV13.VisitAdjointPhysicalMark

open InnerProductSpace Real Set ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionBesselMark
open ColdStartV13.VisitRetainedDerivativeBudget (readDerivative)
open scoped ContDiff RealInnerProductSpace
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "S" => V I × V I
local notation "Mark" => I ⊕ (I × I)
local notation "B" => EuclideanSpace.basisFun I ℝ

omit [DecidableEq I] in
private theorem unit_mark (i : I) : ‖B i‖ = 1 := (EuclideanSpace.basisFun I ℝ).orthonormal.norm_eq_one i

private theorem unit_pos (i : I) : ‖posDir i‖ = 1 := by
  simp [posDir, Prod.norm_def]
private theorem unit_mom (i : I) : ‖momDir i‖ = 1 := by
  simp [momDir, Prod.norm_def]

theorem mark_ambient_caps (M : V I → V I →L[ℝ] V I) (w : ℝ → S → V I)
    (p : ℝ) (z : S) (hW : ContDiff ℝ 2 (w p)) (m : Mark) (k : I)
    {bM bW : ℝ} (hM : ‖M z.1‖ ≤ bM) (hbW : 0 ≤ bW)
    (hv : ‖w p z‖ ≤ bW) (h1 : ‖fderiv ℝ (w p) z‖ ≤ bW)
    (h2 : ‖fderiv ℝ (fderiv ℝ (w p)) z‖ ≤ bW) :
    ‖marks M w p m z‖ ≤ (1+bM)*bW ∧
    ‖readDerivative (marks M w p) m k z‖ ≤ (1+bM)*bW := by
  have hbM : 0≤bM := (norm_nonneg _).trans hM
  have hbb : bM*bW ≤ (1+bM)*bW := by nlinarith
  have hbw : bW ≤ (1+bM)*bW := by nlinarith
  have hEntry (i : I) (v : V I) : ‖⟪B i,v⟫_ℝ‖ ≤ ‖v‖ := by
    rw [Real.norm_eq_abs]
    simpa only [unit_mark,one_mul] using abs_real_inner_le_norm (B i) v
  have hApply (q : V I) (hq : ‖q‖ ≤ bW) : ‖M z.1 q‖ ≤ bM*bW :=
    ((M z.1).le_opNorm q).trans (mul_le_mul hM hq (norm_nonneg _) hbM)
  have hDir (D : S →L[ℝ] V I) (d : S) (hd : ‖d‖ = 1) :
      ‖D d‖ ≤ ‖D‖ := by simpa only [hd,mul_one] using D.le_opNorm d
  rcases m with i | ⟨j,i⟩
  · refine ⟨(hEntry _ _).trans ((hApply _ hv).trans hbb),?_⟩
    rw [mark_derivative_curvature M w p hW]
    exact (hEntry _ _).trans ((hApply _ ((hDir _ _ (unit_mom k)).trans h1)).trans hbb)
  · exact ⟨(hEntry _ _).trans (((hDir _ _ (unit_pos j)).trans h1).trans hbw), by
      rw [mark_derivative_spatial_commute M w p hW]
      let D := fderiv ℝ (fderiv ℝ (w p)) z
      have hD : ‖D (posDir j)‖ ≤ ‖D‖ := by simpa only [unit_pos,mul_one] using D.le_opNorm (posDir j)
      exact (hEntry _ _).trans (((hDir _ _ (unit_mom k)).trans hD).trans (h2.trans hbw))⟩

theorem physical_mark_polynomial (M : V I → V I →L[ℝ] V I) (w : ℝ → S → V I)
    (p : ℝ) (z : S) (hW : ContDiff ℝ 2 (w p)) (m : Mark) (k : I)
    (nM nW : ℕ) {CM CW : ℝ} (hCM : 0 ≤ CM) (hCW : 0 ≤ CW)
    (hM : ‖M z.1‖ ≤ CM*(1+‖z.1‖)^nM)
    (hv : ‖w p z‖ ≤ CW*(1+‖z‖)^nW)
    (h1 : ‖fderiv ℝ (w p) z‖ ≤ CW*(1+‖z‖)^nW)
    (h2 : ‖fderiv ℝ (fderiv ℝ (w p)) z‖ ≤ CW*(1+‖z‖)^nW) :
    ‖marks M w p m z‖ ≤ ((1+CM)*CW)*(1+‖z‖)^(nM+nW) ∧
    ‖readDerivative (marks M w p) m k z‖ ≤ ((1+CM)*CW)*(1+‖z‖)^(nM+nW) := by
  have hp : 0 ≤ (1+‖z‖)^nM := by positivity
  have hPow : 1 ≤ (1+‖z‖)^nM := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  have hF : (1+‖z.1‖)^nM ≤ (1+‖z‖)^nM :=
    pow_le_pow_left₀ (by positivity) (add_le_add_right (le_max_left ‖z.1‖ ‖z.2‖) 1) _
  have hM' := hM.trans (mul_le_mul_of_nonneg_left hF hCM)
  obtain ⟨h₀,hD⟩ := mark_ambient_caps M w p z hW m k hM' (by positivity) hv h1 h2
  have h : (1 + CM * (1 + ‖z‖)^nM)*(CW*(1 + ‖z‖)^nW) ≤
      ((1 + CM)*CW)*(1 + ‖z‖)^(nM+nW) := by
    rw [pow_add]
    have hh : 1 + CM * (1 + ‖z‖)^nM ≤ (1+CM)*(1+‖z‖)^nM := by nlinarith
    exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring)
  exact ⟨h₀.trans h,hD.trans h⟩

private theorem ev {Ω P R : Type*} [MeasurableSpace Ω] [NormedAddCommGroup P] [NormedAddCommGroup R]
    [NormedSpace ℝ P] [NormedSpace ℝ R] [MeasurableSpace P] [BorelSpace P]
    [MeasurableSpace R] [BorelSpace R] [MeasurableSpace (P →L[ℝ] R)]
    [BorelSpace (P →L[ℝ] R)] [SecondCountableTopology P]
    [SecondCountableTopology (P →L[ℝ] R)]
    {D : Ω → P →L[ℝ] R} {U : Ω → P}
    (hD : Measurable D) (hU : Measurable U) :
    Measurable (fun q => D q (U q)) :=
  (continuous_fst.clm_apply continuous_snd).measurable.comp
    (hD.prodMk hU)

theorem physical_mark_measurable (M : V I → V I →L[ℝ] V I) (w : ℝ → S → V I)
    (hM : Continuous M) (hW : ∀ p, ContDiff ℝ 2 (w p))
    (h0 : Measurable (fun q : ℝ × S => w q.1 q.2))
    (h1 : Measurable (fun q : ℝ × S => fderiv ℝ (w q.1) q.2))
    (h2 : Measurable (fun q : ℝ × S => fderiv ℝ (fderiv ℝ (w q.1)) q.2))
    (m : Mark) (k : I) :
    Measurable (fun q : ℝ × S => marks M w q.1 m q.2) ∧
    Measurable (fun q : ℝ × S => readDerivative (marks M w q.1) m k q.2) := by
  let F := fun q : ℝ × S => M q.2.1
  have hF : Measurable F := hM.measurable.comp (measurable_fst.comp measurable_snd)
  rcases m with i | ⟨j,i⟩
  · constructor
    · change Measurable (fun q : ℝ × S => ⟪B i,F q (w q.1 q.2)⟫_ℝ)
      exact (continuous_const.inner continuous_id).measurable.comp (ev (P:=V I) (R:=V I) hF h0)
    · simp_rw [mark_derivative_curvature M w _ (hW _)]
      exact (continuous_const.inner continuous_id).measurable.comp
        (ev (P:=V I) (R:=V I) hF (ev (P:=S) (R:=V I) h1 measurable_const))
  · constructor
    · change Measurable (fun q : ℝ × S => ⟪B i,fderiv ℝ (w q.1) q.2 (posDir j)⟫_ℝ)
      exact (continuous_const.inner continuous_id).measurable.comp (ev (P:=S) (R:=V I) h1 measurable_const)
    · simp_rw [mark_derivative_spatial_commute M w _ (hW _)]
      exact (continuous_const.inner continuous_id).measurable.comp
        (ev (P:=S) (R:=V I) (ev (P:=S) (R:=S →L[ℝ] V I) h2 measurable_const) measurable_const)

end
end ColdStartV13.VisitAdjointPhysicalMark



