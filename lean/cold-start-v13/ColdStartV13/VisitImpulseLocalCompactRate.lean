import ColdStartV13.VisitImpulseLocalCompactTrajectory

namespace ColdStartV13.VisitImpulseLocalCompactRate
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.ComparisonTableTree ColdStartV13.LocalZeroGainBlock
open ColdStartV13.VisitImpulsePhysicalFibreDefect ColdStartV13.VisitImpulseNativeClockEnvelope
open ColdStartV13.VisitImpulseLocalCompactDerivative
open scoped NNReal
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {p : ℕ} {q L r : ℝ}
local notation "B" => X×X

/-- Uniform on the actual compact clock interval, the signed physical
log derivative has a quadratic envelope in its own original inputs. -/
theorem actual (F : Frame p q L X) (hr : 0<r) (hr₁ : r≤1) {k : ℝ≥0} (hk : k<1)
    (hLip : ∀ t∈Icc (0:ℝ) 1,LipschitzWith k (correction F hr hr₁ t))
    (hF : ∀ t : ℝ,0<t→t≤1→ContDiff ℝ 2 (F.force t)) :
    ∃ C≥(0:ℝ),∀ t∈Icc (0:ℝ) 1,∀ z : X×B,
      ‖deriv (fun u=>defect F hr hr₁ u z) t‖≤C*(1+‖z‖)^2 := by
  have hF₁ (t : ℝ) (ht : 0<t) (ht₁ : t≤1) : ContDiff ℝ 1 (F.force t) :=
    (hF t ht ht₁).of_le (by norm_num)
  obtain ⟨M,hM,hT⟩ := VisitImpulseLocalCompactTrajectory.actual F hr hr₁ hF₁
  let N := M+(1-(k:ℝ))⁻¹
  have hik : (k:ℝ)<1 := by exact_mod_cast hk
  have hi : 0≤(1-(k:ℝ))⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hik.le)
  have hMN : M≤N := le_add_of_nonneg_right hi
  have hIN : (1-(k:ℝ))⁻¹≤N := le_add_of_nonneg_left hM
  have hN : 0≤N := hM.trans hMN
  refine ⟨(2+‖traceCLM (E:=B)‖)*N^2,by positivity,?_⟩
  intro t ht z
  obtain ⟨A,hA,hR⟩ := rate F hr hr₁ hk t (hLip t ht) hF z
  obtain ⟨hP,hV,hJ⟩ := hT t ht z
  have hS : 1≤1+‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
  have hMS : M*(1+‖z‖)≤N*(1+‖z‖) := mul_le_mul_of_nonneg_right hMN (zero_le_one.trans hS)
  rw [hR.deriv,Real.norm_eq_abs]
  exact local_envelope (phi0 F hr hr₁ t z) (velocity F hr hr₁ t z) A (jacRate F hr hr₁ t z)
    hN hS (hP.trans hMS) (hV.trans hMS) (hA.trans hIN) (hJ.trans hMN)

end
end ColdStartV13.VisitImpulseLocalCompactRate
#print axioms ColdStartV13.VisitImpulseLocalCompactRate.actual
