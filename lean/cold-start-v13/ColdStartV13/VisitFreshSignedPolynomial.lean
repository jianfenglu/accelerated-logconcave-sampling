import ColdStartV13.VisitFreshSkewPolynomial
import ColdStartV13.VisitFreshNativeClockCaps
namespace ColdStartV13.VisitFreshSignedPolynomial
open Set MeasureTheory Real ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitLocalAugmentedReadoutJets ColdStartV13.VisitFreshPhysicalSkewCaps
open ColdStartV13.VisitFreshMomentPrices
noncomputable section
def poly (d p : ℕ) (q L : ℝ) : ℝ :=
  let A := 6+3*price d 1
  let B := 6+207360*(d:ℝ)^3/q^2
  let w := rowBound p q
  48*velocityScale p q L*w*A+(1+48*w)*B*A+(9216*w/q^2)*A^2

/-- Explicit price is independent of the entering radius and grows
polynomially in the number of rows, dimension, L and q⁻¹. -/
theorem full {a r s q c L : ℝ} (ha : 0≤a) (ha1 : a≤1) (hr : 0<r) (hr1 : r≤1)
    (hs : 0≤s) (hs1 : s≤1) (hq : 0<q) (hR : sqrt (1-s^2)=q^2)
    (hc : 0≤c) (hc1 : c≤1) (hL : 0≤L) (d p : ℕ) :
    let σ := r*(q^2/2)
    let w := rowBound p q
    let C := fun n : ℕ=>a*w*(16*r)^n*σ/σ^n
    let A := fieldPrice d a r s c
    let B := derivPrice d a r s c
    let K₁ := 1+3*C 1
    let K₂ := 18*C 2
    let Kt := 3*velocityScale p q L*C 1
    let J := Kt*A+K₁*B*A+K₂*A^2
    0≤J ∧ J≤poly d p q L := by
  intro σ w C A B K₁ K₂ Kt J
  have hw : 0≤w := by dsimp [w,rowBound];positivity
  have hv : 0≤velocityScale p q L := by dsimp [velocityScale];positivity
  have hσ : 0<σ := by dsimp [σ];positivity
  have h1 : C 1=16*(a*r)*w := by dsimp [C];field_simp [hσ.ne']
  have h2 : C 2=512*(a*r)*w/q^2 := by dsimp [C,σ];field_simp [hr.ne',hq.ne'];ring
  have ar := (mul_le_of_le_one_right ha hr1).trans ha1
  have c1 : C 1≤16*w := by rw [h1];gcongr;linarith
  have c2 : C 2≤512*w/q^2 := by rw [h2];gcongr;linarith
  have hC : ∀ n,0≤C n := by intro n;dsimp [C];positivity
  have K1 : K₁≤1+48*w := by dsimp [K₁];linarith [c1]
  have K2 : K₂≤9216*w/q^2 := by
    change 18*C 2≤_
    exact (mul_le_mul_of_nonneg_left c2 (by norm_num : (0:ℝ)≤18)).trans_eq (by ring)
  have Kt' : Kt≤48*velocityScale p q L*w := by
    change 3*velocityScale p q L*C 1≤_
    nlinarith only [mul_le_mul_of_nonneg_left c1 (mul_nonneg (by norm_num : (0:ℝ)≤3) hv)]
  have hAB := VisitFreshSkewPolynomial.caps ha ha1 hr hr1 hs hs1 (sq_pos_of_pos hq) hR hc hc1 d
  have hfin : Module.finrank ℝ (V (Fin d))=d := finrank_euclideanSpace_fin
  rw [hfin] at hAB
  have A₀ : 0≤A := by
    have h : 0≤∫ z : V (Fin d),‖z‖ ∂stdGaussian (V (Fin d)) := integral_nonneg (fun _=>norm_nonneg _)
    dsimp [A,fieldPrice];positivity
  have B₀ : 0≤B := by
    dsimp [B,derivPrice,dmCap,ClockFittedAllSlots.sv1,ClockFittedAllSlots.js,ClockFittedAllSlots.jr,
      ClockFittedAllSlots.jl,ClockFittedAllSlots.pa,ClockFittedAllSlots.pc,ClockActualIdealJointBanks.axisPrice,
      ClockActualAxisWeightedEndpoints.units]
    norm_num
    positivity
  have hA := hAB.1
  have hB := hAB.2
  have HA : A≤6+3*price d 1 := hA
  have HB : B≤6+207360*(d:ℝ)^3/q^2 := hB
  have K10 : 0≤K₁ := by dsimp [K₁];positivity
  have K20 : 0≤K₂ := by dsimp [K₂];positivity
  have Kt0 : 0≤Kt := by dsimp [Kt];positivity
  have hA' := A₀.trans HA
  have hB' := B₀.trans HB
  constructor
  · dsimp [J];positivity
  · dsimp only [J,poly]
    gcongr
#print axioms full
end
end ColdStartV13.VisitFreshSignedPolynomial
