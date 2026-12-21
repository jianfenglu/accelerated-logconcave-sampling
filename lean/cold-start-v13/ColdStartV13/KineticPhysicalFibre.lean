import ColdStartV13.KineticRefreshCurrent
import ColdStartV13.KineticPointwiseRandom

/-! The physical pointwise kinetic estimate on the two endpoint lifts. -/
namespace ColdStartV13.KineticPhysicalFibre
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.KineticRefreshCurrent ColdStartV13.KineticPointwiseRandom
open ColdStartV13.KineticVariance
open scoped ENNReal ProbabilityTheory MeasureTheory RealInnerProductSpace
noncomputable section
variable {Ωz Ωb E : Type*} [MeasurableSpace Ωz] [MeasurableSpace Ωb]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem innerIntegrable {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {a b : A→E} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    Integrable (fun x => inner ℝ (a x) (b x)) μ :=
  (L2.integrable_inner (𝕜:=ℝ) (ha.toLp a) (hb.toLp b)).congr
    ((ha.coeFn_toLp.and hb.coeFn_toLp).mono fun x ⟨hx,hy⟩ => by
      change inner ℝ (ha.toLp a x) (hb.toLp b x) = _
      rw [hx,hy])

/-- Incoming and outgoing moved endpoint lifts are separate measures.
The exact refresh identity still holds for their two genuine currents;
a simultaneous coupling of the independently selected plans is not
needed. The crossed plane quantity is split using true L² integrals. -/
theorem physical_pointwise_current
    (μz : Measure Ωz) (μb : Measure Ωb) [IsProbabilityMeasure μz] [IsProbabilityMeasure μb]
    {dz Wz : Ωz→E} {db Wb Pb : Ωb→E}
    (hdz : MemLp dz 2 μz) (hWz : MemLp Wz 2 μz)
    (hdb : MemLp db 2 μb) (hWb : MemLp Wb 2 μb) (hPb : MemLp Pb 2 μb)
    {ξ ell b A h hx L gap vI η : ℝ}
    (hell : 0 < ell) (hξ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) (hb : ell/2 ≤ b ∧ b ≤ ell)
    (hhx : 0 ≤ hx) (hA₁ : hx ≤ A) (hA₂ : h ≤ A) (hgap : 0 ≤ gap) (hI : 0 ≤ vI)
    (hη : 0 ≤ η) :
    let zW := (∫ z, inner ℝ (dz z) (Wz z) ∂μz)/b
    let bW := (∫ z, inner ℝ (db z) (Wb z) ∂μb)/b
    let q := (∫ z, inner ℝ (db z) (Pb z) ∂μb)/ell
    let qout := (∫ z : Ωz×E, inner ℝ (dz z.1)
      (refresh ξ • (Wz z.1+Real.sqrt ξ • z.2)) ∂(μz.prod (stdGaussian E)))/ell
    zW-bW ≤ 2*A-3*h/2-L+2*η/b^2 →
    hx-gap-vI ≤ L+(∫ z, inner ℝ (db z) (Pb z-Wb z) ∂μb)/b →
      qout-refresh ξ*q ≤ -hx/8+(A-hx)/2+3*(A-h)/2+gap+vI+8*η/ell^2 := by
  dsimp only
  let zW := (∫ z, inner ℝ (dz z) (Wz z) ∂μz)/b
  let bW := (∫ z, inner ℝ (db z) (Wb z) ∂μb)/b
  let bP := (∫ z, inner ℝ (db z) (Pb z) ∂μb)/b
  let q := (∫ z, inner ℝ (db z) (Pb z) ∂μb)/ell
  let qout := (∫ z : Ωz×E, inner ℝ (dz z.1)
      (refresh ξ • (Wz z.1+Real.sqrt ξ • z.2)) ∂(μz.prod (stdGaussian E)))/ell
  change zW-bW ≤ 2*A-3*h/2-L+2*η/b^2 →
    hx-gap-vI ≤ L+(∫ z, inner ℝ (db z) (Pb z-Wb z) ∂μb)/b →
      qout-refresh ξ*q ≤ _
  intro hCmp hPlane'
  have hPlane : hx-gap-vI ≤ L+(bP-bW) := by
    simp_rw [inner_sub_right] at hPlane'
    rw [integral_sub (innerIntegrable hdb hPb) (innerIntegrable hdb hWb),sub_div] at hPlane'
    exact hPlane'
  have hRef : zW-bP = ell/b*((refresh ξ)⁻¹*qout-q) := by
    have hEq : qout = refresh ξ*((∫ z, inner ℝ (dz z) (Wz z) ∂μz)/ell) := by
      unfold qout refresh
      rw [current_after_refresh_eq μz hdz hWz, mul_div_assoc]
    rw [hEq]
    unfold zW bP q refresh
    have hb' := (div_pos hell (by norm_num : (0:ℝ)<2)).trans_le hb.1
    have hs : 0 < Real.sqrt (1+ξ) := by positivity
    field_simp [hb'.ne',hell.ne',hs.ne']
  exact current_pointwise_from_actual hell hξ hξ₁ hb hhx hA₁ hA₂ hgap hI hη hCmp hPlane hRef

end
end ColdStartV13.KineticPhysicalFibre

#print axioms ColdStartV13.KineticPhysicalFibre.physical_pointwise_current

#assert_standard_axioms ColdStartV13.KineticPhysicalFibre.physical_pointwise_current
