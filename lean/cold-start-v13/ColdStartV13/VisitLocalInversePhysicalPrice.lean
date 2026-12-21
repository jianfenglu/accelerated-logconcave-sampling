import ColdStartV13.VisitLocalBareMarkedJets

open private ColdStartV13.VisitLocalInverseSchedule.scheduled_tiny from ColdStartV13.VisitLocalInverseSchedule

namespace ColdStartV13.VisitLocalInversePhysicalPrice
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitLocalAugmentedClockRows ColdStartV13.VisitLocalInverseJetAssembly
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorSlots
open ColdStartV13.V13GainCSecondDifferential ColdStartV13.VisitLocalInverseChains
open ColdStartV13.VisitLocalInverseProducts ColdStartV13.VisitLocalBareMarkedJets
open scoped ContDiff NNReal

noncomputable section

def cap (a m q r : ℝ) (n : ℕ) : ℝ :=
  let s₀ := r*(q^2/2)
  ((n+1).factorial:ℝ)*(2*(a*m*(16*r)^(n+1)*s₀/s₀^(n+1)))

theorem normalized_caps {a m q r : ℝ} (ha : 0≤a) (hm : 0≤m) (hq : 0<q)
    (hr : 0<r) (hr1 : r≤1) (hsmall : a*m≤1/64) :
    let c := cap a m q r
    r⁻¹*((1+2*c 0)^2*c 1)≤8192*a*m/q^2 ∧
      r⁻¹*((1+2*c 0)^2*c 2+2*((1+2*c 0)^3*c 1*c 1))≤1835008*a*m/q^4 := by
  intro c
  let t := 32/q^2
  let c₀ := 32*r*(a*m)
  have hc₀ : 0≤c₀ := by dsimp [c₀]; positivity
  have hcHalf : c₀≤1/2 := calc
    _ ≤ 32*1*(1/64:ℝ) := by dsimp [c₀]; gcongr
    _ = _ := by norm_num
  have h0 : c 0=c₀ := by
    dsimp [c,c₀,cap]
    field_simp [hq.ne',hr.ne']
    ring
  have h1 : c 1=2*c₀*t := by
    dsimp [c,c₀,cap,t]
    field_simp [hq.ne',hr.ne']
    ring
  have h2 : c 2=6*c₀*t^2 := by
    dsimp [c,c₀,cap,t]
    norm_num
    field_simp [hq.ne',hr.ne']
    ring
  have e₁ : r⁻¹*(8*c₀*t)=8192*a*m/q^2 := by dsimp [c₀,t]; field_simp [hq.ne',hr.ne']; ring
  have e₂ : r⁻¹*(56*c₀*t^2)=1835008*a*m/q^4 := by dsimp [c₀,t]; field_simp [hq.ne',hr.ne']; ring
  rw [h0,h1,h2]
  have h := inverse_caps hc₀ hcHalf (show 0≤t by dsimp [t]; positivity)
  exact ⟨(mul_le_mul_of_nonneg_left h.1 (by positivity)).trans_eq e₁,
    (mul_le_mul_of_nonneg_left h.2 (by positivity)).trans_eq e₂⟩

private theorem good_mono {A I : Type} [Fintype A] [Fintype I] {G : (I→ℝ)→ℝ}
    {T : Tensor A I} {a b : ℝ} (hG : ∀ w,0≤G w) (h : good G T a) (hab : a≤b) :
    good G T b := by
  refine ⟨?_,?_⟩
  · intro p hp hn x y
    exact (h.1 p hp hn x y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  · intro i w
    exact (h.2 i w).trans (mul_le_mul_of_nonneg_right hab (hG w))

set_option maxHeartbeats 1800000 in
/-- Actual r⁻¹ pricing of both local marked lag inverse derivatives.
No condition-number factor arises. The caps use the source cube
Hessian in each physical block. -/
theorem scheduled_marked_sourceN_normalized {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) {r : ℝ} (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (hu : u∈Icc (0:ℝ) 1)
    (Z : Joint (Fin d)) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let Y := physicalClockRows terminal F hr hr1 x u
    let H := fun w => ∑ j : Cube p, smoothHessian μ (R (.inl j)) (Y Z (.inl j))
      (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    let G := fun w : Option Bool×Fin d→ℝ=>Real.sqrt (blockReference (fun w=>H w/a) w)
    let N := sourceN terminal F hr hr1 x u
    good G (Coeff (fun z : Fin 1→Joint (Fin d)=>r⁻¹ • d₁ N Z (z 0))) (8192*a*rowBound p q/q^2) ∧
      good G (Coeff (fun z : (Fin 1⊕Fin 1)→Joint (Fin d)=>r⁻¹ • d₂ N Z (z (.inl 0)) (z (.inr 0))))
        (1835008*a*rowBound p q/q^4) := by
  intro p a q L F μ R Y H G N
  have ha : 0<a := Precision.a_pos (by omega)
  have hM : 0≤rowBound p q := by unfold rowBound; positivity
  have h := scheduled_marked_sourceN hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode terminal x hu Z
  have hh := normalized_caps ha.le hM F.q_pos hr hr1 (ColdStartV13.VisitLocalInverseSchedule.scheduled_tiny hB hK hdy hCut)
  have hG (w : Option Bool×Fin d→ℝ) : 0≤G w := Real.sqrt_nonneg _
  simp only [coeff_smul]
  constructor
  · have h₁ := good_scale r⁻¹ h.1
    apply good_mono hG h₁
    simpa only [cap, abs_of_nonneg (inv_nonneg.mpr hr.le)] using hh.1
  · have h₁ := good_scale r⁻¹ h.2
    apply good_mono hG h₁
    simpa only [cap, abs_of_nonneg (inv_nonneg.mpr hr.le)] using hh.2

end
end ColdStartV13.VisitLocalInversePhysicalPrice

#print axioms ColdStartV13.VisitLocalInversePhysicalPrice.scheduled_marked_sourceN_normalized
