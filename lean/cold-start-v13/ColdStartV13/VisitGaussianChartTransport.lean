import ColdStartV13.VisitFiniteGaussianProjection

/-! The envelope and score-ratio part of the manuscript's C¹
change-of-density step. The chart used here is the inverse chart; the
density multiplier is its actual Jacobian in the source applications. -/
namespace ColdStartV13.VisitGaussianChartTransport

open ColdStartV13.PrefixCoordinates ColdStartV13.VisitFiniteGaussianProjection

noncomputable section

theorem tame_chart_pullback {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {k : ℕ} {p : S → ℝ}
    (hP : TameRatio p k) (F : T → S) (j : T → ℝ)
    (hF : ContDiff ℝ 1 F) (hj : ContDiff ℝ 1 j)
    {A B E M Jmin Jmax G : ℝ}
    (hA : 0 < A) (hE : 0 < E) (hM : 0 ≤ M)
    (hJmin : 0 < Jmin) (hJmax : 0 < Jmax) (hG : 0 ≤ G)
    (hCo : ∀ x, ‖x‖ ≤ A*‖F x‖+B) (hUp : ∀ x, ‖F x‖ ≤ E*(1+‖x‖))
    (hDF : ∀ x, ‖fderiv ℝ F x‖ ≤ M)
    (hJ : ∀ x, Jmin ≤ j x ∧ j x ≤ Jmax)
    (hDJ : ∀ x, ‖fderiv ℝ j x‖ ≤ G*(1+‖x‖)^k) :
    TameRatio (fun x => p (F x)*j x) k := by
  obtain ⟨hp,C,L,c,b,D,hC,hL,hc,hb,hD,hTop,hLo,hRatio⟩ := hP
  let c' := c/(2*A^2)
  let b' := 2*b*E^2
  let C' := C*Jmax*Real.exp (2*c'*B^2)
  let L' := L*Jmin*Real.exp (-b')
  let D' := D*(1+E)^k*M+G/Jmin
  have hcp : 0 < c' := by dsimp [c']; positivity
  have hbp : 0 < b' := by dsimp [b']; positivity
  have hDp : 0 ≤ D' := by dsimp [D']; positivity
  have hpf : ContDiff ℝ 1 (fun x => p (F x)) := hp.comp hF
  refine ⟨hpf.mul hj,C',L',c',b',D',by dsimp [C']; positivity,
    by dsimp [L']; positivity,hcp,hbp,hDp,?_,?_,?_⟩
  · intro x
    have hSq : ‖x‖^2 ≤ 2*A^2*‖F x‖^2+2*B^2 := by
      have h := pow_le_pow_left₀ (norm_nonneg x) (hCo x) 2
      nlinarith only [h,sq_nonneg (A*‖F x‖-B)]
    have hID : c'*(2*A^2) = c := by dsimp [c']; field_simp
    have hEx : -c*‖F x‖^2 ≤ 2*c'*B^2-c'*‖x‖^2 := by
      have h := mul_le_mul_of_nonneg_left hSq hcp.le
      calc
        -c*‖F x‖^2 = -(c'*(2*A^2))*‖F x‖^2 := by rw [hID]
        _ ≤ _ := by linarith only [h]
    have hpos : 0 ≤ j x := hJmin.le.trans (hJ x).1
    calc
      p (F x)*j x ≤ (C*Real.exp (-c*‖F x‖^2))*Jmax :=
        mul_le_mul (hTop _) (hJ x).2 hpos (by positivity)
      _ ≤ (C*Real.exp (2*c'*B^2-c'*‖x‖^2))*Jmax :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hEx) hC.le)
          hJmax.le
      _ = C'*Real.exp (-c'*‖x‖^2) := by
        dsimp [C']; rw [sub_eq_add_neg,Real.exp_add]; ring
  · intro x
    have hSq : ‖F x‖^2 ≤ 2*E^2*(1+‖x‖^2) := by
      have h := pow_le_pow_left₀ (norm_nonneg (F x)) (hUp x) 2
      have ht := mul_nonneg (sq_nonneg E) (sq_nonneg (‖x‖-1))
      nlinarith only [h,ht]
    have hEx : -b' - b'*‖x‖^2 ≤ -b*‖F x‖^2 := by
      dsimp [b']
      nlinarith only [mul_le_mul_of_nonneg_left hSq hb.le]
    calc
      L'*Real.exp (-b'*‖x‖^2) = (L*Real.exp (-b'-b'*‖x‖^2))*Jmin := by
        dsimp [L']; rw [sub_eq_add_neg,Real.exp_add]; ring
      _ ≤ p (F x)*j x :=
        mul_le_mul ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hEx) hL.le).trans
          (hLo _)) (hJ x).1 hJmin.le ((by positivity : 0 ≤ L*Real.exp (-b*‖F x‖^2)).trans (hLo _))
  · intro x
    have hp0 : 0 ≤ p (F x) := (by positivity : 0 ≤ L*Real.exp (-b*‖F x‖^2)).trans (hLo _)
    have hj0 : 0 ≤ j x := hJmin.le.trans (hJ x).1
    have hQ : (1+‖F x‖)^k ≤ (1+E)^k*(1+‖x‖)^k := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith only [hUp x,norm_nonneg x]
    have hDcomp : ‖fderiv ℝ (fun x => p (F x)) x‖ ≤
        (D*(1+E)^k*M)*(1+‖x‖)^k*p (F x) := by
      have heq := ((hp.differentiable_one (F x)).hasFDerivAt.comp x
        (hF.differentiable_one x).hasFDerivAt).fderiv
      change fderiv ℝ (fun z => p (F z)) x = _ at heq
      rw [heq]
      calc
        _ ≤ ‖fderiv ℝ p (F x)‖*‖fderiv ℝ F x‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (D*(1+‖F x‖)^k*p (F x))*M :=
          mul_le_mul (hRatio _) (hDF x) (norm_nonneg _) (by positivity)
        _ ≤ (D*((1+E)^k*(1+‖x‖)^k)*p (F x))*M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hQ hD) hp0) hM
        _ = _ := by ring
    have hJD : G ≤ (G/Jmin)*j x := by
      calc
        G = (G/Jmin)*Jmin := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hJ x).1 (by positivity)
    have hDf := ((hpf.differentiable_one x).hasFDerivAt.mul
        (hj.differentiable_one x).hasFDerivAt).fderiv
    change fderiv ℝ (fun z => p (F z)*j z) x = _ at hDf
    rw [hDf]
    calc
      _ ≤ ‖p (F x) • fderiv ℝ j x‖ +
          ‖j x • fderiv ℝ (fun z => p (F z)) x‖ := norm_add_le _ _
      _ = p (F x)*‖fderiv ℝ j x‖ +
          j x*‖fderiv ℝ (fun z => p (F z)) x‖ := by
        rw [norm_smul,norm_smul,Real.norm_of_nonneg hp0,Real.norm_of_nonneg hj0]
      _ ≤ p (F x)*(G*(1+‖x‖)^k) +
          j x*((D*(1+E)^k*M)*(1+‖x‖)^k*p (F x)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hDJ x) hp0)
          (mul_le_mul_of_nonneg_left hDcomp hj0)
      _ ≤ p (F x)*(((G/Jmin)*j x)*(1+‖x‖)^k) +
          j x*((D*(1+E)^k*M)*(1+‖x‖)^k*p (F x)) :=
        add_le_add_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hJD (by positivity : 0 ≤ (1+‖x‖)^k)) hp0) _
      _ = _ := by dsimp [D']; ring

#print axioms tame_chart_pullback
end
end ColdStartV13.VisitGaussianChartTransport
