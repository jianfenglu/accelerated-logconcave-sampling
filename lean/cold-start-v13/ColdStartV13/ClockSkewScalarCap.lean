import ColdStartV13.ClockPhysicalFittedSkewTable

namespace ColdStartV13.ClockSkewScalarCap
open ColdStartV13.ClockFittedAllSlots

noncomputable section

def Box (p : Price) (b : ℝ) : Prop := 0≤p.1 ∧ 0≤p.2 ∧ p.1≤b ∧ p.2≤b

theorem Box.mono {p : Price} {b c : ℝ} (hp : Box p b) (h : b≤c) : Box p c :=
  ⟨hp.1,hp.2.1,hp.2.2.1.trans h,hp.2.2.2.trans h⟩

theorem Box.add {p q : Price} {b c : ℝ} (hp : Box p b) (hq : Box q c) :
    Box (pa p q) (b+c) :=
  ⟨add_nonneg hp.1 hq.1,add_nonneg hp.2.1 hq.2.1,
    add_le_add hp.2.2.1 hq.2.2.1,add_le_add hp.2.2.2 hq.2.2.2⟩

theorem Box.mul {p q : Price} {b c : ℝ} (hp : Box p b) (hq : Box q c) :
    Box (pc p q) (b*c) := by
  have hb : 0≤b := hp.1.trans hp.2.2.1
  have hc : 0≤c := hq.1.trans hq.2.2.1
  refine ⟨mul_nonneg hp.1 hq.1,(mul_nonneg hp.2.1 hq.1).trans (le_max_left _ _),
    mul_le_mul hp.2.2.1 hq.2.2.1 hq.1 hb,max_le ?_ ?_⟩
  · exact mul_le_mul hp.2.2.2 hq.2.2.1 hq.1 hb
  · exact mul_le_mul hp.2.2.1 hq.2.2.2 hq.2.1 hb

theorem Box.addSmall {p q : Price} {b c α : ℝ} (hp : Box p (b*α)) (hq : Box q (c*α)) :
    Box (pa p q) ((b+c)*α) := by rw [add_mul]; exact hp.add hq

theorem Box.mulSmall {p q : Price} {b c α : ℝ}
    (hb : 0≤b) (hc : 0≤c) (hα : 0≤α) (hα1 : α≤1)
    (hp : Box p (b*α)) (hq : Box q (c*α)) :
    Box (pc p q) ((b*c)*α) := by
  refine (hp.mul hq).mono ?_
  calc
    _ = (b*c)*(α*α) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hα hα1) (mul_nonneg hb hc)

theorem Box.leftSmall {e p : Price} {b c α : ℝ} (he : Box e b) (hp : Box p (c*α)) :
    Box (jl e p) ((c+b*c)*α) := by
  have hh := hp.add (he.mul hp)
  simpa only [jl,add_mul,mul_assoc] using hh

theorem Box.rightSmall {e p : Price} {b c α : ℝ} (he : Box e b) (hp : Box p (c*α)) :
    Box (jr e p) ((c+c*b)*α) := by
  have hh := hp.add (hp.mul he)
  exact hh.mono (le_of_eq (by ring))

/-- Uniform linear dependence on α for the twelve explicitly written
fitted/skew table caps. Taking α=a*r isolates the manuscript's clock
factor δ*r; the scalar multiplier below is a fixed polynomial. -/
theorem table_caps_linear {B α : ℝ} (hB : 0≤B) (hα : 0≤α) (hα1 : α≤1)
    (e a₁ a₂ c₀ c₁ c₂ f₀ f₁ f₂ : Price)
    (he : Box e B) (ha₁ : Box a₁ (B*α)) (ha₂ : Box a₂ (B*α))
    (hc₀ : Box c₀ (B*α)) (hc₁ : Box c₁ (B*α)) (hc₂ : Box c₂ (B*α))
    (hf₀ : Box f₀ (B*α)) (hf₁ : Box f₁ (B*α)) (hf₂ : Box f₂ (B*α)) :
    let b := B+B*B
    let u := b+b*B
    let v := (u*b+u*b)+u
    let w₀ := b
    let w₁ := b+u*B
    let w₂ := (b+u*B)+(u*B+v*B)
    let w := max w₀ (max w₁ w₂)
    let R := (w+w)+(B*(w+w)+B*(w+w)+B*(w+w)+B*(w+w))
    let j₀ := sv0 e c₀
    let j₁ := sv1 e a₁ c₀ c₁
    let j₂ := sv2 e a₁ a₂ c₀ c₁ c₂
    let d := fun P => pa P P
    let Q₀ := pa (d j₀) (pc f₀ (d j₀))
    let Q₁ := pa (d j₁) (pa (pc f₀ (d j₁)) (pc f₁ (d j₀)))
    let Q₂ := pa (d j₂) (pa (pa (pc f₀ (d j₂)) (pc f₁ (d j₁)))
      (pa (pc f₁ (d j₁)) (pc f₂ (d j₀))))
    Box Q₀ (R*α) ∧ Box Q₁ (R*α) ∧ Box Q₂ (R*α) := by
  intro b u v w₀ w₁ w₂ w R j₀ j₁ j₂ d Q₀ Q₁ Q₂
  have hb : 0≤b := by dsimp [b]; positivity
  have hu : 0≤u := by dsimp [u]; positivity
  have hv : 0≤v := by dsimp [v]; positivity
  have hw : 0≤w := hb.trans (le_max_left _ _)
  have hA₁ := Box.rightSmall he (Box.leftSmall he ha₁)
  have hA₂ := Box.rightSmall he (Box.leftSmall he ha₂)
  have hA₁' : Box (js e a₁) (u*α) := hA₁
  have hA₂' : Box (js e a₂) (u*α) := hA₂
  have hB₁ : Box (jr e a₁) (b*α) := (Box.rightSmall he ha₁)
  have hX := hA₁'.mulSmall hu hb hα hα1 hB₁
  have hV : Box (j2 e a₁ a₂) (v*α) := (hX.addSmall hX).addSmall hA₂'
  have h0 : Box j₀ (w₀*α) := Box.leftSmall he hc₀
  have h1 : Box j₁ (w₁*α) := (Box.leftSmall he hc₁).addSmall
    (hA₁'.mulSmall hu hB hα hα1 hc₀)
  have h2 : Box j₂ (w₂*α) := ((Box.leftSmall he hc₂).addSmall
    (hA₁'.mulSmall hu hB hα hα1 hc₁)).addSmall
    ((hA₁'.mulSmall hu hB hα hα1 hc₁).addSmall (hV.mulSmall hv hB hα hα1 hc₀))
  have h0' : Box j₀ (w*α) := h0.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hα)
  have h1' : Box j₁ (w*α) := h1.mono (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hα)
  have h2' : Box j₂ (w*α) := h2.mono (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hα)
  have g0 : Box (d j₀) ((w+w)*α) := h0'.addSmall h0'
  have g1 : Box (d j₁) ((w+w)*α) := h1'.addSmall h1'
  have g2 : Box (d j₂) ((w+w)*α) := h2'.addSmall h2'
  have hw2 : 0≤w+w := add_nonneg hw hw
  have m0 := hf₀.mulSmall hB hw2 hα hα1 g0
  have m1 := hf₀.mulSmall hB hw2 hα hα1 g1
  have m2 := hf₀.mulSmall hB hw2 hα hα1 g2
  have b1 := hf₁.mulSmall hB hw2 hα hα1 g0
  have b2 := hf₁.mulSmall hB hw2 hα hα1 g1
  have a2 := hf₂.mulSmall hB hw2 hα hα1 g0
  have hPM : 0≤B*(w+w) := mul_nonneg hB hw2
  refine ⟨(g0.addSmall m0).mono ?_,(g1.addSmall (m1.addSmall b1)).mono ?_,
    (g2.addSmall ((m2.addSmall b2).addSmall (b2.addSmall a2))).mono ?_⟩
  all_goals
    apply mul_le_mul_of_nonneg_right _ hα
    dsimp [R]
    linarith

section PhysicalSizes

open ColdStartV13.ClockActualAxisWeightedEndpoints (units)
open ColdStartV13.ClockActualIdealJointBanks (axisPrice)
open ColdStartV13.ClockPhysicalFittedSkewTable (fittedPrice)

private theorem invPow2_bound {x : ℝ} (hx : 0<x) (hx1 : x≤1) {n : ℕ} (hn : n≤2) :
    (x^n)⁻¹ ≤ (x^2)⁻¹ := by
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_of_le_one hx.le hx1 hn

/-- Uniform explicit normalized continuous-axis cap, after returning
from the optional ρ-scaled Gaussian coordinates. -/
theorem axisPrice_le {a r s : ℝ} (ha : 0≤a) (hr : 0<r) (hr1 : r≤1)
    (hs : 0<s) (hs1 : s<1) (q : Option Unit) {n : ℕ} (hn : n≤2) :
    Box (axisPrice a r s q n) ((6144*((Real.sqrt (1-s^2)/2)^2)⁻¹)*(a*r)) := by
  let ρ := Real.sqrt (1-s^2)/2
  have hR : 0<Real.sqrt (1-s^2) := Real.sqrt_pos.mpr (by nlinarith [mul_pos (sub_pos.mpr hs1) hs])
  have hρ : 0<ρ := div_pos hR two_pos
  have hρ1 : ρ≤1 := by
    dsimp [ρ]
    have hh := Real.sqrt_le_one.mpr (show 1-s^2≤1 by nlinarith)
    linarith
  have hF : ((n+1).factorial:ℝ)≤6 := by
    exact_mod_cast (Nat.factorial_le (show n+1≤3 by omega))
  have h8 : (8:ℝ)^n≤64 := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤8) hn
    norm_num at h
    exact h
  have hq : 0≤units q r := by cases q <;> simp [units]; positivity
  have hqr : units q r*r^2≤r := by
    cases q with
    | none =>
      simp only [units,ite_true]
      field_simp [hr.ne']; norm_num
    | some q =>
      simp only [units,Option.some_ne_none,ite_false,one_mul,pow_two]
      exact mul_le_of_le_one_right hr.le hr1
  have hProd : units q r*(16*a*r^2*s) ≤ 16*(a*r) := by
    calc
      _ = (16*a)*(units q r*r^2)*s := by ring
      _ ≤ (16*a)*r*1 := by gcongr
      _ = _ := by ring
  have hC : (ρ^n)⁻¹*(units q r*(16*a*r^2*s)*((n+1).factorial:ℝ)*8^n) ≤
      (6144*(ρ^2)⁻¹)*(a*r) := by
    calc
      _ ≤ (ρ^2)⁻¹*((16*(a*r))*6*64) := by
        refine mul_le_mul (invPow2_bound hρ hρ1 hn) ?_ (by positivity) (by positivity)
        exact mul_le_mul (mul_le_mul hProd hF (by positivity) (by positivity)) h8
          (by positivity) (by positivity)
      _ = _ := by ring
  exact ⟨by dsimp [axisPrice,ρ]; positivity,by dsimp [axisPrice,ρ]; positivity,hC,hC⟩

/-- Exact r cancellation in the two fitted charts. The fitted width
is r*q²/2, and only the final factor a*r is small. -/
theorem fittedPrice_factor (a r q m : ℝ) (hr : 0<r) (hq : 0<q) (n : ℕ) :
    fittedPrice a r (r*(q^2/2)) m n =
      (2*((n+1).factorial:ℝ)*m*(16:ℝ)^(n+1)*((q^2/2)^n)⁻¹)*(a*r) := by
  have hg : 0<q^2/2 := by positivity
  unfold fittedPrice
  have hpow : (r*(q^2/2))^(n+1)=r^n*r*(q^2/2)^n*(q^2/2) := by
    rw [mul_pow,pow_succ,pow_succ]
    ring
  rw [hpow,mul_pow,pow_succ (16:ℝ),pow_succ r]
  field_simp [hr.ne',hg.ne']
  ring

theorem fittedPrice_le {a r q m : ℝ} (ha : 0≤a) (hr : 0<r) (hq : 0<q)
    (hq1 : q^2/2≤1) (hm : 0≤m) {n : ℕ} (hn : n≤2) :
    let c := fittedPrice a r (r*(q^2/2)) m n
    Box (c,c) ((49152*m*((q^2/2)^2)⁻¹)*(a*r)) := by
  intro c
  have hq' : 0<q^2/2 := by positivity
  have hC : c = (2*((n+1).factorial:ℝ)*m*(16:ℝ)^(n+1)*((q^2/2)^n)⁻¹)*(a*r) :=
    fittedPrice_factor a r q m hr hq n
  have hF : ((n+1).factorial:ℝ)≤6 := by
    exact_mod_cast (Nat.factorial_le (show n+1≤3 by omega))
  have h16 : (16:ℝ)^(n+1)≤4096 := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤16) (show n+1≤3 by omega)
    norm_num at h
    exact h
  have hB : c≤(49152*m*((q^2/2)^2)⁻¹)*(a*r) := by
    rw [hC]
    calc
      _ ≤ (2*6*m*4096*((q^2/2)^2)⁻¹)*(a*r) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        refine mul_le_mul ?_ (invPow2_bound hq' hq1 hn) (by positivity) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF two_pos.le) hm)
          h16 (by positivity) (by positivity)
      _ = _ := by ring
  exact ⟨by rw [hC]; positivity,by rw [hC]; positivity,hB,hB⟩

end PhysicalSizes

section MarkPrice

open ColdStartV13.ClockActualIdealJointBanks (axisPrice)
open ColdStartV13.ClockPhysicalFittedSkewTable (fittedPrice)

def speedPrice (δ : ℝ) (P : Price) : Price :=
  (|δ| *P.1,|δ| *P.2)

theorem Box.speed_bound {P : Price} {R a r δ D : ℝ}
    (hR : 0≤R) (ha : 0≤a) (hδ : |δ| *r≤D) (h : Box P (R*(a*r))) :
    Box (speedPrice δ P) (R*D*a) := by
  have hm : |δ| *(R*(a*r))≤R*D*a := by
    calc
      _ = (R*a)*(|δ| *r) := by ring
      _ ≤ (R*a)*D := mul_le_mul_of_nonneg_left hδ (mul_nonneg hR ha)
      _ = _ := by ring
  exact ⟨mul_nonneg (abs_nonneg δ) h.1,mul_nonneg (abs_nonneg δ) h.2.1,
    (mul_le_mul_of_nonneg_left h.2.2.1 (abs_nonneg δ)).trans hm,
    (mul_le_mul_of_nonneg_left h.2.2.2 (abs_nonneg δ)).trans hm⟩

/-- Explicit O_q(a) normalization of the exact scheduled fitted/skew
table cap, with the actual bounded speed r|δ|. Both the split cap and
the per-slot Hessian cap have the same uniform scalar bound. -/
theorem actual_table_caps_linear {a r q m g δ D : ℝ}
    (ha : 0≤a) (ha1 : a≤1) (hr : 0<r) (hr1 : r≤1) (hq : 0<q) (hq1 : q^2/2≤1)
    (hm : 0≤m) (hg : 0<g) (hg1 : g<1) (hδ : |δ| *r≤D) :
    let _α := a*r
    let s₀ := r*(q^2/2)
    let ρ := Real.sqrt (1-g^2)/2
    let A := 6144*(ρ^2)⁻¹
    let F := 49152*m*((q^2/2)^2)⁻¹
    let E := Real.exp 1
    let B := 1+(E+1)+(1+E)*A+F
    let b := B+B*B
    let u := b+b*B
    let v := (u*b+u*b)+u
    let w₀ := b
    let w₁ := b+u*B
    let w₂ := (b+u*B)+(u*B+v*B)
    let w := max w₀ (max w₁ w₂)
    let R := (w+w)+(B*(w+w)+B*(w+w)+B*(w+w)+B*(w+w))
    let j := Real.exp (a*r^2*g)
    let aP := axisPrice a r g (some ())
    let cP := axisPrice a r g none
    let e : Price := (j+1,j*(aP 0).2)
    let P₀ := sv0 e (cP 0)
    let P₁ := sv1 e (aP 1) (cP 0) (cP 1)
    let P₂ := sv2 e (aP 1) (aP 2) (cP 0) (cP 1) (cP 2)
    let double := fun a : Price=>(a.1+a.1,a.2+a.2)
    let C := fun n : ℕ=>let b:=fittedPrice a r s₀ m n; (b,b)
    let Q₀ := pa (double P₀) (pc (C 0) (double P₀))
    let Q₁ := pa (double P₁) (pa (pc (C 0) (double P₁)) (pc (C 1) (double P₀)))
    let Q₂ := pa (double P₂) (pa (pa (pc (C 0) (double P₂)) (pc (C 1) (double P₁)))
      (pa (pc (C 1) (double P₁)) (pc (C 2) (double P₀))))
    Box (speedPrice δ Q₀) (R*D*a) ∧ Box (speedPrice δ Q₁) (R*D*a) ∧ Box (speedPrice δ Q₂) (R*D*a) := by
  intro α s₀ ρ A F E B b u v w₀ w₁ w₂ w R j aP cP e P₀ P₁ P₂ double C Q₀ Q₁ Q₂
  have hα : 0≤α := mul_nonneg ha hr.le
  have hα1 : α≤1 := (mul_le_of_le_one_right ha hr1).trans ha1
  have hA : 0≤A := by dsimp [A]; positivity
  have hF : 0≤F := by dsimp [F]; positivity
  have hE : 0≤E := (Real.exp_pos _).le
  have hB : 0≤B := by dsimp [B]; positivity
  have hAB : A≤B := by
    dsimp [B]
    rw [add_mul,one_mul]
    linarith [mul_nonneg hE hA]
  have hFB : F≤B := by dsimp [B]; linarith [mul_nonneg (by positivity : 0≤1+E) hA]
  have hj : 0≤j := (Real.exp_pos _).le
  have hjE : j≤E := by
    dsimp [j,E]
    apply Real.exp_le_exp.mpr
    have hr2 := pow_le_one₀ (n := 2) hr.le hr1
    exact ((mul_le_of_le_one_right (mul_nonneg ha (sq_nonneg _)) hg1.le).trans
      (mul_le_of_le_one_right ha hr2)).trans ha1
  have hsA (n : ℕ) (hn : n≤2) : Box (aP n) (B*α) :=
    (axisPrice_le ha hr hr1 hg hg1 (some ()) hn).mono (mul_le_mul_of_nonneg_right hAB hα)
  have hsC (n : ℕ) (hn : n≤2) : Box (cP n) (B*α) :=
    (axisPrice_le ha hr hr1 hg hg1 none hn).mono (mul_le_mul_of_nonneg_right hAB hα)
  have hsF (n : ℕ) (hn : n≤2) : Box (C n) (B*α) :=
    (fittedPrice_le ha hr hq hq1 hm hn).mono (mul_le_mul_of_nonneg_right hFB hα)
  have hP₀ := axisPrice_le ha hr hr1 hg hg1 (some ()) (n:=0) (by omega)
  have he : Box e B := by
    refine ⟨by dsimp [e]; positivity, mul_nonneg hj hP₀.2.1, ?_,?_⟩
    · change j+1≤B
      dsimp [B]
      linarith [mul_nonneg (by positivity : 0≤1+E) hA]
    · change j*(aP 0).2≤B
      calc
        _ ≤ E*(A*α) := mul_le_mul hjE hP₀.2.2.2 hP₀.2.1 hE
        _ ≤ E*A := by rw [← mul_assoc]; exact mul_le_of_le_one_right (mul_nonneg hE hA) hα1
        _ ≤ B := by dsimp [B]; rw [add_mul,one_mul]; linarith
  have hR : 0≤R := by
    dsimp only [R,b,u,v,w₀,w₁,w₂,w]
    positivity
  obtain ⟨h0,h1,h2⟩ := table_caps_linear hB hα hα1 e (aP 1) (aP 2) (cP 0) (cP 1)
    (cP 2) (C 0) (C 1) (C 2) he (hsA 1 (by omega)) (hsA 2 (by omega))
    (hsC 0 (by omega)) (hsC 1 (by omega)) (hsC 2 (by omega))
    (hsF 0 (by omega)) (hsF 1 (by omega)) (hsF 2 (by omega))
  exact ⟨h0.speed_bound hR ha hδ,h1.speed_bound hR ha hδ,h2.speed_bound hR ha hδ⟩

end MarkPrice

end
end ColdStartV13.ClockSkewScalarCap
#print axioms ColdStartV13.ClockSkewScalarCap.table_caps_linear

#print axioms ColdStartV13.ClockSkewScalarCap.axisPrice_le
#print axioms ColdStartV13.ClockSkewScalarCap.fittedPrice_le

#print axioms ColdStartV13.ClockSkewScalarCap.actual_table_caps_linear
