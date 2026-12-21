import ColdStartV13.VisitCoefficientFullCubeFeedback
import ColdStartV13.VisitGaussianNativeCubePrice
import ColdStartV13.VisitCoefficientActualEightPortWiring

namespace ColdStartV13.VisitCoefficientFullCubeRMS
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.ComparisonTableTree (radius radius_bounds)
open ColdStartV13.VisitFreshLocalRows (Times)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base list_budget)
open ColdStartV13.VisitCoefficientActualEightPortWiring (SmoothGenuine)
open ColdStartV13.VisitGaussianInitialMismatch (rms)
open ColdStartV13.VisitCoefficientNativeValueRows (G)
open ColdStartV13.VisitCoefficientLocalCPrecision (werr)
open ColdStartV13.VisitCoefficientFullCubeFeedback (fitted ordered feedback)
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 950000

/-- All actual local readout values on the ordered two signed gain legs
are coupled on the very same Gaussian tape. The absolute threshold is
uniform in every address, center and point of the entire fitted cube. -/
theorem actual (target : ℕ) :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d), Amin≤C.A →
    ∀ (i : Root C.p) (b : Prefix C.p C.H),
      let X:=V (Fin d)
      let Z:=X×X
      let r:=radius C.q i.val (List.ofFn b.2)
      let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn b.2)
      let Γ:=(stdGaussian X).prod (stdGaussian X)
      ∃ A : ℝ→ℝ→X→X→X, ∃ φ : X→X≃X, ∃ Ψ : X→ℝ→Z→Z,
        SmoothGenuine C r A φ Ψ ∧ ∀ (x : X) (u : Times),
          (∫ z,‖ordered C r u A (Ψ x) x z-fitted C hr.1 hr.2 u x z‖^2 ∂Γ)≤(base C)⁻¹^target := by
  let B:=target+3
  refine ⟨max 8040 (2*(2*(B+8)+3)+1),?_⟩
  intro d C hA i b X Z r hr Γ
  have h8040 : 8040≤C.A := (le_max_left _ _).trans hA
  have hB : 2*(2*(B+8)+3)+1≤C.A := (le_max_right _ _).trans hA
  have hD : 2≤base C := (list_budget C i b).1
  have hd : (d:ℝ)≤(2:ℝ)^C.L := (list_budget C i b).2.1
  obtain ⟨A,φ,Ψ,HG⟩:=VisitCoefficientActualEightPortWiring.physical C hr.1 hr.2
  refine ⟨A,φ,Ψ,HG,?_⟩
  intro x u
  let D:=(base C)⁻¹
  let δ:=D^(B+8)
  let ψ:=(C.q^2)^2/(C.L:ℝ)
  let eW:=(3*r)*(C.L*δ)+((1/2:ℝ)/ψ)*(C.L*δ)
  let eG:=(1/2:ℝ)*(2*δ)+(2*r*ψ)*δ
  have hD0 : 0≤D := inv_nonneg.mpr (by linarith)
  have hD2 : D≤1/2 := by
    simpa only [D,one_div] using (inv_le_inv₀ (by linarith : 0<base C) (by norm_num : (0:ℝ)<2)).2 hD
  have hδ0 : 0≤δ := pow_nonneg hD0 _
  have hψ0 : 0≤ψ := by dsimp [ψ]; positivity
  have heW0 : 0≤eW := add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hr.1.le) (mul_nonneg (Nat.cast_nonneg _) hδ0))
    (mul_nonneg (div_nonneg (by norm_num) hψ0) (mul_nonneg (Nat.cast_nonneg _) hδ0))
  have heG0 : 0≤eG := add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hδ0))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr.1.le) hψ0) hδ0)
  have hRaw := VisitGaussianNativeCubePrice.actual C B h8040 hB hd hr.1 hr.2 A φ Ψ HG.1 HG.2.1 x
  have hval := VisitCoefficientScheduledValuePrice.price C hr.1 A φ Ψ HG.1 HG.2.1 HG.2.2.2.1
    HG.2.2.1 HG.2.2.2.2 x hδ0 hδ0 hRaw.1 hRaw.2.1
  have H := feedback C hr.1 hr.2 x A φ Ψ HG.1 heW0 heG0
    (fun v=>(hval v.1 v.1.2 v.2.1 v.2.1.2 v.2.2 v.2.2.2).1)
    (fun t c=>(hval t t.2 (0:ℝ) (by norm_num [QuadratureTensor.unit]) c c.2).2) u
  obtain ⟨hW,hG,_⟩ := VisitCoefficientAnalyticAbsorption.actual C i b B δ δ hδ0 hδ0 le_rfl le_rfl
  have hW' : eW≤D^B := by
    simpa only [eW,D,mul_assoc] using hW
  have hG' : eG≤D^B := by
    calc
      _=2*((1/2:ℝ)+r*ψ)*δ := by dsimp only [eG];ring
      _≤_ := hG
  have hf : max eW eG+(eW+eG)/3≤2*D^B := by
    linarith only [max_le hW' hG',hW',hG',pow_nonneg hD0 B]
  have hg : 0≤max eW eG+(eW+eG)/3 := by positivity
  have hp3 : 8*D^3≤1 := by
    have h:=pow_le_pow_left₀ hD0 hD2 3
    nlinarith only [h]
  refine H.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg hf 2) (by norm_num)).trans ?_)
  calc
    2*(2*D^B)^2=8*D^(B*2) := by rw [pow_mul];ring
    _=(8*D^3)*D^(2*target+3) := by
      rw [show B*2=3+(2*target+3) by dsimp [B];omega,pow_add,mul_assoc]
    _≤1*D^(2*target+3) := mul_le_mul_of_nonneg_right hp3 (pow_nonneg hD0 _)
    _≤D^target := by
      rw [one_mul]
      exact pow_le_pow_of_le_one hD0 (hD2.trans (by norm_num)) (by omega)

end
end ColdStartV13.VisitCoefficientFullCubeRMS
#print axioms ColdStartV13.VisitCoefficientFullCubeRMS.actual
