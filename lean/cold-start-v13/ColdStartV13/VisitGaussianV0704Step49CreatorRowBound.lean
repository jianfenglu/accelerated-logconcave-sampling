import ColdStartV13.VisitGaussianOffTreeSolve

namespace ColdStartV13.VisitGaussianV0704Step49CreatorRowBound
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.VisitClockMarkPolynomial
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
noncomputable section
variable {d : ℕ}

private theorem row (C : Data d) : rowBound C.p C.q≤896*(C.q⁻¹)^5 := by
  have hA : 90≤C.A:=by have := C.hA;omega
  exact (actual_velocity_prefactors hA C.k16 (rfl : C.k=2^C.s) C.cut).2.2

private theorem inv_two (C : Data d) : 2≤C.q⁻¹ := by
  have hA : 90≤C.A:=by have := C.hA;omega
  obtain ⟨_,hq,hQ,_,_,_,_⟩:=scheduled_row_inputs hA C.k16 (rfl : C.k=2^C.s) C.cut
  have hq' : 0<C.q:=hq
  have hQ' : C.q≤1/2:=hQ
  have h := (inv_le_inv₀ (by norm_num : (0:ℝ)<1/2) hq').2 hQ'
  norm_num at h
  exact h

private theorem price (C : Data d) : 896*(C.q⁻¹)^21≤(C.q^31)⁻¹ := by
  have h := inv_two C
  have hC : (896:ℝ)≤(C.q⁻¹)^10 :=
    (by norm_num : (896:ℝ)≤2^10).trans (pow_le_pow_left₀ (by norm_num) h _)
  calc
    _ ≤ (C.q⁻¹)^10*(C.q⁻¹)^21 := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by rw [←pow_add,show (10:ℕ)+21=31 by decide,inv_pow]

/-- The contraction's *literal* native auxiliary row bound, rather
than a rough inverse precision scale, fits the power q⁻³¹ used by
the creator-chain RMS absorption. Valid retains arbitrary r,R,δ. -/
theorem auxiliary (C : Data d) {r R δ : ℝ} (h : Valid C r R δ) :
    (bound C h:ℝ)≤(C.q^31)⁻¹ := by
  have hq := C.frame.q_pos
  have hR := ratio_pos C h
  have hRL : C.q^4≤R^2*(C.L:ℝ) := by
    have hh : C.q^4≤R^2 := by
      rw [show (4:ℕ)=2*2 by decide,pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg C.q) h.ratio 2
    have hL : (1:ℝ)≤(C.L:ℝ) := (by norm_num : (1:ℝ)≤2).trans C.frame.L_floor
    exact hh.trans (le_mul_of_one_le_right (sq_nonneg R) hL)
  have hτ : 0≤r*δ:=mul_nonneg (radius_pos C h).le ((by norm_num : (0:ℝ)≤1/2).trans h.speed)
  have hN : (bound C h:ℝ)≤(r*δ)*rowBound C.p C.q := by
    change (Fintype.card (Cube C.p):ℝ)*(112*(r*δ)/(R^2*C.L))≤_
    unfold rowBound
    rw [show r*δ*((Fintype.card (Cube C.p):ℝ)*(112/C.q^4))=
        (Fintype.card (Cube C.p):ℝ)*((112*(r*δ))/C.q^4) by ring]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hτ) (pow_pos hq 4) hRL) (Nat.cast_nonneg _)
  calc
    _ ≤ (r*δ)*rowBound C.p C.q := hN
    _ ≤ (C.q^16)⁻¹*(896*(C.q⁻¹)^5) :=
      mul_le_mul h.scale (row C) (by unfold rowBound;positivity) (by positivity)
    _ = 896*(C.q⁻¹)^21 := by
      rw [←inv_pow,show (21:ℕ)=16+5 by decide,pow_add]
      ring
    _ ≤ _ := price C

/-- Same creator bound for the original initial contraction. -/
theorem root (C : Data d) : (C.frame.rootBound:ℝ)≤(C.q^31)⁻¹ := by
  have h90 : 90≤C.A := by have := C.hA;omega
  have hRoot : (C.frame.rootBound:ℝ)=rowBound C.p C.q := by
    unfold Data.frame ColdStartV13.ScheduledComparisonLaw.posteriorFrame scheduledFrame
    generalize scheduled_row_inputs h90 C.k16 rfl C.cut=hD
    rcases hD with ⟨_,_,_,_,_,_,_⟩
    rfl
  rw [hRoot]
  have hi : 1≤C.q⁻¹ := (by norm_num : (1:ℝ)≤2).trans (inv_two C)
  exact (row C).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hi (show 5≤21 by decide)) (by norm_num)).trans (price C))

end
end ColdStartV13.VisitGaussianV0704Step49CreatorRowBound
#print axioms ColdStartV13.VisitGaussianV0704Step49CreatorRowBound.auxiliary
#print axioms ColdStartV13.VisitGaussianV0704Step49CreatorRowBound.root
