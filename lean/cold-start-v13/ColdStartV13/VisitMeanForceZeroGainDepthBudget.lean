import ColdStartV13.VisitCoefficientPhysicalDyadic

namespace ColdStartV13.VisitMeanForceZeroGainDepthBudget
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitCoefficientPhysicalDyadic
noncomputable section
variable {d : ℕ}

/-- A finite path of the original depth does not turn the two genuine
same-seed fitting prices into an exponential-depth loss. The only
surviving factor is quadratic in the actual inverse q, and the original
epsilon squared floor pays the resulting zero-gain cost. -/
theorem actual (C : Data d) {n target : ℕ} (hn : n≤C.H) (ht : 2≤target) :
    let ε := (base C)⁻¹
    let η := ((C.H:ℝ)⁻¹)
    (1+η)^n*(1+(n:ℝ)*(1+(C.H:ℝ)))*(ε^target)^2
       ≤ Real.exp 1*(4*C.q⁻¹^2)*(C.a*ε^2) := by
  intro ε η
  have hq : 0<C.q := C.frame.q_pos
  have hq₁ : C.q≤1 := by
    have hA₉ : 90≤C.A := by have := C.hA; omega
    obtain ⟨_,_,hq₂,_,_,_,_⟩ := ComparisonTableBounds.scheduled_row_inputs hA₉ C.k16 rfl C.cut
    have h : C.q≤1/2 := hq₂
    exact h.trans (by norm_num)
  have hH : 0<C.H := by
    have hK := C.k16
    unfold Data.H
    omega
  have hHR : 0<(C.H:ℝ) := by exact_mod_cast hH
  have hη : 0<η := inv_pos.mpr hHR
  have hnR : (n:ℝ)≤C.H := by exact_mod_cast hn
  have hε : C.q^(C.k/4)=ε := Precision.ε₀_dyadic C.k16 rfl
  have hε₀ : 0<ε := hε ▸ pow_pos hq _
  have hε₁ : ε≤1 := hε ▸ pow_le_one₀ hq.le hq₁
  have hA₄ : 4≤C.A := by have := C.hA;omega
  have hAK : C.A≤C.k/4 := (Nat.le_div_iff_mul_le (by decide : 0<4)).2
    ((Nat.mul_le_mul_left C.A hA₄).trans (by simpa only [pow_two] using C.cut))
  have hεa : ε≤C.a := by
    rw [←hε]
    exact pow_le_pow_of_le_one hq.le hq₁ hAK
  have hN : C.k≤C.n := by
    have hA₀ : C.A≠0 := by omega
    exact (Nat.le_self_pow (show C.A≠0 from hA₀) _).trans
      (Nat.le_self_pow (by decide : (4:ℕ)≠0) (C.k^C.A))
  have hK : C.k≤C.n^C.k :=
    hN.trans (Nat.le_self_pow (by have := C.k16;omega : C.k≠0) _)
  have hKq : (C.k:ℝ)≤C.q⁻¹ := by
    change (C.k:ℝ)≤((((C.n:ℝ)^C.k)⁻¹)⁻¹)
    rw [inv_inv]
    exact_mod_cast hK
  have hHQ : (C.H:ℝ)≤C.q⁻¹ := by
    exact ((by exact_mod_cast (Nat.div_le_self C.k 2) : (C.H:ℝ)≤C.k)).trans hKq
  have hKone : (1:ℝ)≤(C.k:ℝ) := by
    exact_mod_cast (show 1≤C.k by have := C.k16;omega)
  have hQ : 1≤C.q⁻¹ := hKone.trans hKq
  have hGeom : (1+η)^n≤Real.exp 1 := by
    calc
      (1+η)^n≤(Real.exp η)^n :=
        pow_le_pow_left₀ (by linarith only [hη]) (by linarith [Real.add_one_le_exp η]) n
      _=Real.exp ((n:ℝ)*η) := (Real.exp_nat_mul η n).symm
      _≤Real.exp 1 := Real.exp_le_exp.mpr (by
        calc
          (n:ℝ)*η≤(C.H:ℝ)*η := mul_le_mul_of_nonneg_right hnR hη.le
          _=1 := mul_inv_cancel₀ hHR.ne')
  have hDepth : 1+(n:ℝ)*(1+(C.H:ℝ))≤4*C.q⁻¹^2 := by
    calc
      1+(n:ℝ)*(1+(C.H:ℝ))≤(1+C.q⁻¹)^2 := by
        have hAdd : 1+(C.H:ℝ)≤1+C.q⁻¹ := by linarith only [hHQ]
        have hD := mul_le_mul (hnR.trans hHQ) hAdd
          (show 0≤1+(C.H:ℝ) by positivity) (inv_nonneg.mpr hq.le)
        nlinarith only [hD,hQ]
      _≤4*C.q⁻¹^2 := by
        have hD := pow_le_pow_left₀ (show 0≤1+C.q⁻¹ by positivity)
          (show 1+C.q⁻¹≤2*C.q⁻¹ by linarith only [hQ]) 2
        nlinarith only [hD]
  have he : (ε^target)^2≤C.a*ε^2 := by
    have h₁ := pow_le_pow_left₀ (pow_nonneg hε₀.le _) (pow_le_pow_of_le_one hε₀.le hε₁ ht) 2
    have h₂ := pow_le_pow_of_le_one hε₀.le hε₁ (show 1≤(2:ℕ) by decide)
    rw [pow_one] at h₂
    exact h₁.trans (by
      rw [pow_two (ε^2)]
      exact mul_le_mul_of_nonneg_right (h₂.trans hεa) (sq_nonneg ε))
  exact mul_le_mul
    (mul_le_mul hGeom hDepth (by positivity) (Real.exp_pos _).le)
    he (by positivity) (mul_nonneg (Real.exp_pos _).le (by positivity))
end
end ColdStartV13.VisitMeanForceZeroGainDepthBudget
#print axioms ColdStartV13.VisitMeanForceZeroGainDepthBudget.actual
