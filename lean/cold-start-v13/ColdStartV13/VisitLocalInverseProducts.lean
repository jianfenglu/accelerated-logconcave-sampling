import ColdStartV13.VisitLocalInverseChains

namespace ColdStartV13.VisitLocalInverseProducts
open ContinuousLinearMap Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.VisitLocalInverseChains

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Multiplication by J=1+L on both sides preserves the same whole
weighted test geometry. An identity factor creates no test penalty. -/
theorem good_sandwich {A : Type} [Fintype A] {G : (I→ℝ)→ℝ} {L : E I}
    {Q : (A→V I)→E I} {l c : ℝ} (hl : 0≤l) (hc : 0≤c)
    (hL : good G (M L : TwoEnded (I:=I) PEmpty.{1}) l) (hQ : good G (Coeff Q) c) :
    good G (Coeff (fun v=>(1+L)*Q v*(1+L))) ((1+l)^2*c) := by
  have hh := good_right_one_add (mul_nonneg (by positivity) hc) hl
    (good_left_one_add hl hc hL hQ) hL
  convert hh using 1
  ring

theorem good_crossed {A B : Type} [Fintype A] [Fintype B] {G : (I→ℝ)→ℝ}
    {L : E I} {Q : (A→V I)→E I} {R : (B→V I)→E I} {l q r : ℝ}
    (hl : 0≤l) (hq : 0≤q) (hr : 0≤r)
    (hL : good G (M L : TwoEnded (I:=I) PEmpty.{1}) l)
    (hQ : good G (Coeff Q) q) (hR : good G (Coeff R) r) :
    good G (Coeff (fun v : (A⊕B)→V I => (1+L)*Q (fun a=>v (.inl a))*(1+L)*R (fun b=>v (.inr b))*(1+L)))
      ((1+l)^3*q*r) := by
  let J := 1+L
  let Q' : (A→V I)→E I := fun v=>J*Q v*J
  let R' : (B→V I)→E I := fun v=>R v*J
  have hQ' : good G (Coeff Q') ((1+l)^2*q) := good_sandwich hl hq hL hQ
  have hR' : good G (Coeff R') (r*(1+l)) := good_right_one_add hr hl hR hL
  have hh := good_chain (show 0≤(1+l)^2*q by positivity)
    (show 0≤r*(1+l) by positivity) hQ' hR'
  rw [chain_Coeff] at hh
  have he : (fun v : (A⊕B)→V I=>(Q' fun a=>v (.inl a))*(R' fun b=>v (.inr b))) =
      fun v=>(1+L)*Q (fun a=>v (.inl a))*(1+L)*R (fun b=>v (.inr b))*(1+L) := by
    funext v
    simp only [Q',R',J,mul_assoc]
  rw [he] at hh
  convert hh using 1
  ring

/-- The finite two-slot test does not change under exchanging marked
derivative directions. Both the linear third-jet and the two ordered
quadratic products are retained. -/
theorem good_inverse_products {A : Type} [Fintype A] {G : (I→ℝ)→ℝ}
    {L : E I} {Q : (A→V I)→E I} {T : ((A⊕A)→V I)→E I} {l a b : ℝ}
    (hl : 0≤l) (ha : 0≤a) (hb : 0≤b)
    (hL : good G (M L : TwoEnded (I:=I) PEmpty.{1}) l)
    (hQ : good G (Coeff Q) a) (hT : good G (Coeff T) b) :
    let J := 1+L
    let Z := fun v : (A⊕A)→V I =>
      (J*T v*J +
        J*Q (fun k=>v (.inl k))*J*Q (fun k=>v (.inr k))*J +
        J*Q (fun k=>v (.inr k))*J*Q (fun k=>v (.inl k))*J).adjoint
    good G (Coeff Z) ((1+l)^2*b+2*((1+l)^3*a*a)) := by
  intro J Z
  let X := fun v : (A⊕A)→V I => J*Q (fun k=>v (.inl k))*J*Q (fun k=>v (.inr k))*J
  let Y := fun v : (A⊕A)→V I => J*Q (fun k=>v (.inr k))*J*Q (fun k=>v (.inl k))*J
  have hX : good G (Coeff X) ((1+l)^3*a*a) := good_crossed hl ha ha hL hQ hQ
  have hY : good G (Coeff Y) ((1+l)^3*a*a) := by
    have h := good_rename (Equiv.sumCongr (Equiv.refl Bool) (Equiv.sumComm A A)) hX
    exact h
  have hP : good G (Coeff (fun v=>J*T v*J)) ((1+l)^2*b) := good_sandwich hl hb hL hT
  have h := good_coeff_adjoint (good_coeff_add (good_coeff_add hP hX) hY)
  convert h using 1
  ring

/-- No additional price in condition number accrues when contracting the
two inverse jets: every extra first-jet factor is paid by c₀≤1/2. -/
theorem inverse_caps {c t : ℝ} (hc : 0≤c) (hc₁ : c≤1/2) (ht : 0≤t) :
    (1+2*c)^2*(2*c*t)≤8*c*t ∧
      (1+2*c)^2*(6*c*t^2)+2*((1+2*c)^3*(2*c*t)*(2*c*t))≤56*c*t^2 := by
  have h : (1+2*c)≤2 := by linarith
  have hp₂ := pow_le_pow_left₀ (show 0≤1+2*c by positivity) h 2
  have hp₃ := pow_le_pow_left₀ (show 0≤1+2*c by positivity) h 3
  constructor
  · calc
      _ ≤ 2^2*(2*c*t) := mul_le_mul_of_nonneg_right hp₂ (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ 2^2*(6*c*t^2)+2*(2^3*(2*c*t)*(2*c*t)) := by gcongr
      _ = 24*c*t^2 + (64*c)*(c*t^2) := by ring
      _ ≤ 24*c*t^2 + (64*(1/2))*(c*t^2) := by gcongr
      _ = _ := by ring

end
end ColdStartV13.VisitLocalInverseProducts

#print axioms ColdStartV13.VisitLocalInverseProducts.good_inverse_products

#print axioms ColdStartV13.VisitLocalInverseProducts.inverse_caps
