import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitTerminalRetainedTail

open ColdStartV13.ClockScheduledHstarPrice
noncomputable section
variable {d : ℕ}

namespace ColdStartV13.VisitImpulseLocalAvTailSize
theorem steps_growth (C:Data d):
    (Precision.steps C.A C.k C.s C.κ:ℝ)≤(Precision.ε₀ C.A C.k)^(-(1/16:ℝ)):=by
  have hW:Precision.size d C.eps≤Precision.W C.k:=(Precision.selected_fit C.A _).2
  have hD:(d:ℝ)≤Precision.W C.k:=(le_max_left _ _).trans ((le_max_left _ _).trans hW)
  have hκ:0≤C.κ:=(show (0:ℝ)≤1 by norm_num).trans C.hk
  have hκu:C.κ≤Precision.W C.k^C.cutoff:=
    C.hku.trans (pow_le_pow_left₀ (by unfold Precision.size; positivity) hW _)
  have hk:32≤C.k:=by have := C.hA; have := C.cut; nlinarith
  exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
    (Precision.small_growth hk rfl C.cut C.hA hD hκ hκu)
end ColdStartV13.VisitImpulseLocalAvTailSize

namespace ColdStartV13.VisitImpulseLocalAvTailAbsorb
theorem dyadic (C:Data d):
    (2:ℝ)^(-30*(C.L:ℝ))*C.q⁻¹^660≤(Precision.ε₀ C.A C.k)^4:=by
  have hA:90≤C.A:=by have := C.hA;omega
  have hP:C.q⁻¹^660≤(2:ℝ)^(19*(C.L:ℝ)):=by
    have he:((19*C.L:ℕ):ℝ)=19*(C.L:ℝ):=by push_cast;rfl
    rw [←he,Real.rpow_natCast]
    exact VisitTerminalTailDyadic.qInv_pow_le (s:=C.s) rfl hA C.cut (by decide)
  have hE : (2:ℝ)^(-4*(C.L:ℝ))=(Precision.ε₀ C.A C.k)^4 :=by
    rw [Precision.ε₀_dyadic C.k16 (s:=C.s) rfl]
    change (2:ℝ)^(-4*(C.L:ℝ))=(((2:ℝ)^C.L)⁻¹)^4
    have he : (((2:ℝ)^C.L)⁻¹)=(2:ℝ)^(-(C.L:ℝ)):=by
      rw [Real.rpow_neg (by norm_num : 0≤(2:ℝ)),Real.rpow_natCast]
    rw [he,←Real.rpow_mul_natCast (by norm_num : 0≤(2:ℝ)) (-(C.L:ℝ)) 4]
    ring_nf
  rw [←hE]
  calc
    _≤(2:ℝ)^(-30*(C.L:ℝ))*(2:ℝ)^(19*(C.L:ℝ)):=mul_le_mul_of_nonneg_left hP (by positivity)
    _=(2:ℝ)^(-11*(C.L:ℝ)):=by rw [←Real.rpow_add (by norm_num : 0<(2:ℝ))]; ring_nf
    _≤_:=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have hL:0≤(C.L:ℝ):=Nat.cast_nonneg _
      linarith only [hL])
end ColdStartV13.VisitImpulseLocalAvTailAbsorb
end
#print axioms ColdStartV13.VisitImpulseLocalAvTailSize.steps_growth
#print axioms ColdStartV13.VisitImpulseLocalAvTailAbsorb.dyadic
