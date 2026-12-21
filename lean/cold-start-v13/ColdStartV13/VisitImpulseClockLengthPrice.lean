import ColdStartV13.VisitImpulseConcreteClockCore
import ColdStartV13.VisitTerminalRetainedTail
import ColdStartV13.VisitLengthEnds

namespace ColdStartV13.VisitImpulseClockLengthPrice
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitImpulseClockCross
open scoped ENNReal

noncomputable section

/-- Applied to the native bracket-average of the two clock squares:
exact sampled-length density splits against original Ω, and its
dyadic tail is paid by the original aT. The error has no inverse
radius, dimension factor, or change of precision law. -/
theorem length_cross {A K s j : ℕ} {κ I B M D : ℝ}
    (hd : K=2^s) (hA : 90≤A) (hCut : A^2≤K) (hj : j≤38000)
    (hL : 1≤Precision.bits A K s) (hκ : 0≤κ) (hI : 0≤I) (hB : 0≤B) (hM : 0≤M)
    (hGrowth : (Precision.steps A K s κ:ℝ) ≤ (Precision.ε₀ A K)^(-(1/16:ℝ)))
    (d step : ℕ) (k C : ℝ→ℝ) (hk : Measurable k)
    (hC : Integrable C (VisitLengthDensity.law d step)) (h₀ : ∀ r,0≤k r)
    (hCap : ∀ r,k r≤(Precision.q A K)⁻¹^j*(1+I+B))
    (hAbs : ∀ r,|C r|≤k r/2) :
    let L := (Precision.bits A K s:ℝ)
    let aT := Precision.a A K*(M+I+Precision.ξ A K κ*B+(Precision.ε₀ A K)^2)
    VisitLengthOmega.omega d step k≤D*aT →
    |∫ r,C r ∂VisitLengthDensity.law d step|≤
      (VisitLengthEnds.cutoffConstant L*D+
        VisitLengthDensity.hi*5529600*Real.exp 1)*aT/2 := by
  intro L aT hO
  let μ := VisitLengthDensity.law d step
  let P := (Precision.q A K)⁻¹^j
  let T₀ := 1+I+B
  have hT : 0≤T₀ := by dsimp [T₀]; positivity
  have hL₀ : 0≤L := Nat.cast_nonneg _
  have hP : P≤(2:ℝ)^(19*L) := by
    have he : ((19*Precision.bits A K s : ℕ):ℝ)=19*L := by
      simp only [L,Nat.cast_mul,Nat.cast_ofNat]
    rw [←he,Real.rpow_natCast]
    exact VisitTerminalTailDyadic.qInv_pow_le hd hA hCut hj
  have hE : (2:ℝ)^(-4*L) = (Precision.ε₀ A K)^4 := by
    rw [Precision.ε₀_dyadic (by nlinarith) hd]
    have he : (((2:ℝ)^Precision.bits A K s)⁻¹)=(2:ℝ)^(-L) := by
      rw [Real.rpow_neg (by norm_num : 0≤(2:ℝ)),Real.rpow_natCast]
    rw [he,←Real.rpow_mul_natCast (by norm_num : 0≤(2:ℝ)) (-L) 4]
    ring_nf
  have hDy : (2:ℝ)^(-30*L)*P≤(Precision.ε₀ A K)^4 := by
    rw [←hE]
    calc
      _ ≤ (2:ℝ)^(-30*L)*(2:ℝ)^(19*L) :=
        mul_le_mul_of_nonneg_left hP (by positivity)
      _ = (2:ℝ)^(-11*L) := by rw [←Real.rpow_add (by norm_num : 0<(2:ℝ))]; ring_nf
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hkI : Integrable k μ := by
    have hprob : IsProbabilityMeasure μ := inferInstance
    exact Integrable.of_bound hk.aestronglyMeasurable (P*T₀)
      (ae_of_all _ fun z=>by rw [Real.norm_of_nonneg (h₀ z)]; exact hCap z)
  have hAvg := VisitLengthEnds.length_average_bound d step k hk hL₀ h₀ hCap
  have hSlope : 0≤∫ r in Set.Ioo 0 VisitLengthDensity.hi, VisitLengthEnds.absSlope r*k r :=
    integral_nonneg fun r=>mul_nonneg (VisitLengthEnds.absSlope_nonneg _) (h₀ _)
  have hTail : VisitLengthDensity.hi*VisitLengthEnds.tailConstant L*(P*T₀)≤
      (VisitLengthDensity.hi*5529600*Real.exp 1)*aT := by
    unfold VisitLengthEnds.tailConstant
    have hp : 0 ≤ VisitLengthDensity.hi*5529600*Real.exp 1 := by
      unfold VisitLengthDensity.hi
      positivity
    have hsl := scheduled_slack hA hCut hd hL hκ hI hB hM hGrowth
    calc
      _ = (VisitLengthDensity.hi*5529600*Real.exp 1)*(((2:ℝ)^(-30*L)*P)*T₀) := by ring
      _ ≤ (VisitLengthDensity.hi*5529600*Real.exp 1)*((Precision.ε₀ A K)^4*T₀) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDy hT) hp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsl hp
  have hCutPos : 0≤VisitLengthEnds.cutoffConstant L := by
    unfold VisitLengthEnds.cutoffConstant
    positivity
  have hO₁ := mul_le_mul_of_nonneg_left hO hCutPos
  calc
    _ ≤ ∫ r, |C r| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ r,k r/2 ∂μ := integral_mono hC.abs (hkI.div_const _) hAbs
    _ = (∫ r,k r ∂μ)/2 := integral_div _ _
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      calc
        _ ≤ VisitLengthEnds.cutoffConstant L*VisitLengthOmega.omega d step k+
            VisitLengthDensity.hi*VisitLengthEnds.tailConstant L*(P*T₀) :=
          (le_add_of_nonneg_right hSlope).trans hAvg
        _ ≤ VisitLengthEnds.cutoffConstant L*(D*aT)+
            (VisitLengthDensity.hi*5529600*Real.exp 1)*aT := add_le_add hO₁ hTail
        _ = _ := by ring


/-- The input envelope is exactly the radius-scaled actual hhat and
Delta bill, averaged under the same conditional law for the selected
length. This bridge supplies the signed integrand of length_cross. -/
theorem native_per_length {S E F : Type*} [MeasurableSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype F]
    (κ : Kernel ℝ S) (r : F→ℝ→S→ℝ)
    (h : F→ℝ→S→E→L[ℝ]ℝ) (Δ : F→ℝ→S→E)
    (hr : ∀ i t z,0<r i t z) (hr₁ : ∀ i t z,r i t z≤1) :
    let K := fun y : ℝ×S=>∑ i,(‖(r i y.1 y.2)⁻¹ • h i y.1 y.2‖^2+‖Δ i y.1 y.2‖^2)
    let C := fun y : ℝ×S=>∑ i,h i y.1 y.2 (Δ i y.1 y.2)
    (∀ t,Integrable (fun z=>K (t,z)) (κ t)) →
    (∀ t,AEStronglyMeasurable (fun z=>C (t,z)) (κ t)) →
    ∀ t, (|∫ z,C (t,z) ∂κ t|)≤(∫ z,K (t,z) ∂κ t)/2 := by
  intro K C hK hC t
  exact (joint_cross (κ t) (fun i z=>r i t z) (fun i z=>h i t z) (fun i z=>Δ i t z)
    (fun i z=>hr i t z) (fun i z=>hr₁ i t z) (hK t) (hC t)).2

end
end ColdStartV13.VisitImpulseClockLengthPrice
#print axioms ColdStartV13.VisitImpulseClockLengthPrice.length_cross
#print axioms ColdStartV13.VisitImpulseClockLengthPrice.native_per_length

