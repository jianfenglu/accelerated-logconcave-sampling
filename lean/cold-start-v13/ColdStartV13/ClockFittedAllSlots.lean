import ColdStartV13.ClockAllSlotMatrixProduct
import ColdStartV13.GainAxisWeightedInverse
import ColdStartV13.ImplicitRowStarCML
import ColdStartV13.ImplicitRowLinearSplit

namespace ColdStartV13.ClockFittedAllSlots

open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.GainAxisWeightedInverse (d dd dd_comp)
open ColdStartV13.ClockAllSlotMatrixProduct
open Finset

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

local notation "W" => V I
local notation "Op" => W→L[ℝ]W
local notation "D₀" => (PEmpty : Type)
local notation "D₁" => (PUnit : Type)
local notation "D₂" => (D₁ ⊕ D₁)

def entry (P : Op) (i j : I) : ℝ := P (basisDir j) i

private theorem basisDir_sum_local (v : W) : (∑ j, (v j) • basisDir j) = v := by
  apply PiLp.ext
  intro j
  change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : I => ℝ) j) (∑ i, v i • basisDir i) = v j
  rw [map_sum,sum_eq_single j]
  · simp [basisDir,EuclideanSpace.single]
  · intro i _ hi
    simp [basisDir,EuclideanSpace.single,Ne.symm hi]
  · simp

theorem entry_comp (P Q : Op) (i j : I) :
    entry (P.comp Q) i j = ∑ k,entry P i k * entry Q k j := by
  unfold entry
  change (P (Q (basisDir j))) i = _
  conv_lhs => rw [← basisDir_sum_local ((Q (basisDir j)))]
  let π : W→L[ℝ]ℝ := EuclideanSpace.proj i
  change π (P (∑ k, (Q (basisDir j)) k • basisDir k)) = _
  rw [map_sum,map_sum]
  apply sum_congr rfl
  intro k _
  rw [map_smul,map_smul,smul_eq_mul]
  exact mul_comm _ _

def b0 (F : W→Op) (x : W) : (D₀→I)→I→I→ℝ := fun _=>entry (F x)
def b1 (F : W→Op) (x : W) : (D₁→I)→I→I→ℝ := fun w=>entry (d F x (basisDir (w PUnit.unit)))
def b2 (F : W→Op) (x : W) : (D₂→I)→I→I→ℝ :=
  fun w=>entry (dd F x (basisDir (w (.inl PUnit.unit))) (basisDir (w (.inr PUnit.unit))))

def compF (L S : W→Op) : W→Op := fun y=>(L y).comp (S y)

def left {D : Type} (M : (D₀→I)→I→I→ℝ) (N : (D→I)→I→I→ℝ) :=
  reindex (Equiv.emptySum D₀ D) (product M N)

def right {D : Type} (M : (D→I)→I→I→ℝ) (N : (D₀→I)→I→I→ℝ) :=
  reindex (Equiv.sumEmpty D D₀) (product M N)

def cross (M N : (D₁→I)→I→I→ℝ) :=
  reindex (Equiv.sumComm D₁ D₁) (product M N)

def add {D : Type} (M N : (D→I)→I→I→ℝ) : (D→I)→I→I→ℝ :=
  fun w i j=>M w i j+N w i j

def scale {D : Type} (δ : ℝ) (M : (D→I)→I→I→ℝ) : (D→I)→I→I→ℝ :=
  fun w i j=>δ*M w i j

theorem b0_comp (L S : W→Op) (x : W) :
    b0 (compF L S) x = left (b0 L x) (b0 S x) := by
  funext w i j
  exact entry_comp (L x) (S x) i j

theorem b1_comp (L S : W→Op) (x : W)
    (hL : DifferentiableAt ℝ L x) (hS : DifferentiableAt ℝ S x) :
    b1 (compF L S) x = add (left (b0 L x) (b1 S x)) (right (b1 L x) (b0 S x)) := by
  funext w i j
  unfold b1 d compF
  rw [fderiv_clm_comp hL hS]
  change entry ((L x).comp (d S x (basisDir (w PUnit.unit))) +
    (d L x (basisDir (w PUnit.unit))).comp (S x)) i j = _
  rw [show ∀ P Q : Op, entry (P+Q) i j = entry P i j + entry Q i j from fun _ _=>rfl]
  rw [entry_comp,entry_comp]
  rfl

theorem b2_comp (L S : W→Op) (x : W)
    (hL : ContDiff ℝ 2 L) (hS : ContDiff ℝ 2 S) :
    b2 (compF L S) x =
      add (add (left (b0 L x) (b2 S x)) (cross (b1 L x) (b1 S x)))
        (add (product (b1 L x) (b1 S x)) (right (b2 L x) (b0 S x))) := by
  funext w i j
  unfold b2 compF
  rw [dd_comp L S x _ _ hL hS]
  simp only [show ∀ P Q : Op, entry (P+Q) i j = entry P i j + entry Q i j from fun _ _=>rfl,entry_comp]
  rfl

omit [DecidableEq I] in
private theorem d_smul (F : W→Op) (hF : ContDiff ℝ 2 F) (δ : ℝ) (x u : W) :
    d (fun y=>δ • F y) x u = δ • d F x u := by
  change fderiv ℝ (fun y=>δ • F y) x u = _
  rw [fderiv_fun_const_smul (hF.differentiable (by norm_num) x),smul_apply]
  rfl

omit [DecidableEq I] in
private theorem dd_smul (F : W→Op) (hF : ContDiff ℝ 2 F) (δ : ℝ) (x u v : W) :
    dd (fun y=>δ • F y) x u v = δ • dd F x u v := by
  have hD : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hE : DifferentiableAt ℝ (fun y=>d F y u) x :=
    (hD.clm_apply contDiff_const).differentiable one_ne_zero x
  change d (fun w=>d (fun y=>δ • F y) w u) x v = _
  rw [show (fun w=>d (fun y=>δ • F y) w u) = fun w=>δ • d F w u from funext (fun w=>d_smul F hF δ w u)]
  change fderiv ℝ (fun w=>δ • d F w u) x v = _
  rw [fderiv_fun_const_smul hE δ,smul_apply]
  rfl

theorem b0_smul (F : W→Op) (δ : ℝ) (x : W) :
    b0 (fun y=>δ • F y) x = scale δ (b0 F x) := rfl

theorem b1_smul (F : W→Op) (hF : ContDiff ℝ 2 F) (δ : ℝ) (x : W) :
    b1 (fun y=>δ • F y) x = scale δ (b1 F x) := by
  funext w i j
  unfold b1
  rw [d_smul F hF δ]
  rfl

theorem b2_smul (F : W→Op) (hF : ContDiff ℝ 2 F) (δ : ℝ) (x : W) :
    b2 (fun y=>δ • F y) x = scale δ (b2 F x) := by
  funext w i j
  unfold b2
  rw [dd_smul F hF δ]
  rfl

/-- All-slot tested and split prices for the fitted-clock product on the
literal physical jet arrays. All derivative slots stay free in the Hilbert
norm except the chosen mark. No cardinality of I enters these constants. -/
theorem fitted_clock_allSlots (L S : W→Op) (x : W) (hL : ContDiff ℝ 2 L) (hS : ContDiff ℝ 2 S)
    (H : (I→ℝ)→ℝ) (hH : ∀ w,0≤H w) (δ : ℝ)
    {p0 p1 p2 q0 q1 q2 t0 t1 t2 s0 s1 s2 : ℝ}
    (hp0 : 0≤p0) (hp1 : 0≤p1) (hp2 : 0≤p2) (hq0 : 0≤q0) (hq1 : 0≤q1) (hq2 : 0≤q2)
    (hL0 : Bound (b0 L x) H p0 t0) (hL1 : Bound (b1 L x) H p1 t1) (hL2 : Bound (b2 L x) H p2 t2)
    (hS0 : Bound (b0 S x) H q0 s0) (hS1 : Bound (b1 S x) H q1 s1) (hS2 : Bound (b2 S x) H q2 s2) :
    let F : W→Op := fun y=>δ • compF L S y
    Bound (b0 F x) H (|δ| * (p0*q0)) (|δ| * max (t0*q0) (p0*s0)) ∧
    Bound (b1 F x) H (|δ| * (p0*q1+p1*q0))
      (|δ| * (max (t0*q1) (p0*s1)+max (t1*q0) (p1*s0))) ∧
    Bound (b2 F x) H (|δ| * ((p0*q2+p1*q1)+(p1*q1+p2*q0)))
      (|δ| * ((max (t0*q2) (p0*s2)+max (t1*q1) (p1*s1))+
        (max (t1*q1) (p1*s1)+max (t2*q0) (p2*s0)))) := by
  intro F
  have hb {D E G : Type} [Fintype D] [Fintype E] [Fintype G]
      (e : D⊕E ≃ G) {M : (D→I)→I→I→ℝ} {N : (E→I)→I→I→ℝ} {p q t s : ℝ}
      (hp : 0≤p) (hq : 0≤q) (hM : Bound M H p t) (hN : Bound N H q s) :=
    Bound.contract e hH hp hq hM hN
  have hF : ContDiff ℝ 2 (compF L S) := hL.clm_comp hS
  have hLd := hL.differentiable (by norm_num) x
  have hSd := hS.differentiable (by norm_num) x
  have h₀ := hb (Equiv.emptySum D₀ D₀) hp0 hq0 hL0 hS0
  have h₁ := (hb (Equiv.emptySum D₀ D₁) hp0 hq1 hL0 hS1).add
    (hb (Equiv.sumEmpty D₁ D₀) hp1 hq0 hL1 hS0)
  have h₂ := ((hb (Equiv.emptySum D₀ D₂) hp0 hq2 hL0 hS2).add
    (hb (Equiv.sumComm D₁ D₁) hp1 hq1 hL1 hS1)).add
    ((hb (Equiv.refl D₂) hp1 hq1 hL1 hS1).add
      (hb (Equiv.sumEmpty D₂ D₀) hp2 hq0 hL2 hS0))
  dsimp only [F]
  rw [b0_smul,b1_smul _ hF,b2_smul _ hF,b0_comp,b1_comp _ _ _ hLd hSd,b2_comp _ _ _ hL hS]
  exact ⟨h₀.smul δ,h₁.smul δ,h₂.smul δ⟩

omit [DecidableEq I] in
private theorem negScale {D : Type} [Fintype D] {M : (D→I)→I→I→ℝ} {H : (I→ℝ)→ℝ}
    {p t : ℝ} (h : Bound M H p t) : Bound (scale (-1) M) H p t := by
  have hh : Bound (scale (-1) M) H (|(-1 : ℝ)| * p) (|(-1 : ℝ)| * t) := h.smul (-1)
  rw [abs_neg,abs_one,one_mul,one_mul] at hh
  exact hh

section ActualInverse

open ColdStartV13.GainAxisWeightedInverse
  (moving_inverse_derivative moving_inverse_second_derivative)

theorem b1_inverse (A J : W→Op) (x : W)
    (hA : DifferentiableAt ℝ A x) (hJ : DifferentiableAt ℝ J x)
    (hAJ : ∀ w, (A w).comp (J w)=ContinuousLinearMap.id ℝ W)
    (hJA : ∀ w, (J w).comp (A w)=ContinuousLinearMap.id ℝ W) :
    b1 J x = scale (-1) (right (left (b0 J x) (b1 A x)) (b0 J x)) := by
  funext w i j
  unfold b1
  rw [moving_inverse_derivative A J x _ hA hJ hAJ hJA]
  rw [show ∀ P : Op, entry (-P) i j=(-1)*entry P i j from fun P=>by
    change (-(P (basisDir j))) i = _
    simp only [PiLp.neg_apply,neg_mul,one_mul,entry]]
  simp only [entry_comp,left,right,scale,reindex,product,b0]
  rfl

theorem b2_inverse (A J : W→Op) (x : W)
    (hA : ContDiff ℝ 2 A) (hJ : ContDiff ℝ 2 J)
    (hAJ : ∀ w, (A w).comp (J w)=ContinuousLinearMap.id ℝ W)
    (hJA : ∀ w, (J w).comp (A w)=ContinuousLinearMap.id ℝ W) :
    let P := right (left (b0 J x) (b1 A x)) (b0 J x)
    let Q := right (b1 A x) (b0 J x)
    b2 J x = add (add (cross P Q) (product P Q))
      (scale (-1) (right (left (b0 J x) (b2 A x)) (b0 J x))) := by
  intro P Q
  funext w i j
  unfold b2
  rw [moving_inverse_second_derivative A J x _ _ hA hJ hAJ hJA]
  simp only [show ∀ P Q : Op, entry (P+Q) i j = entry P i j+entry Q i j from fun _ _=>rfl,
    show ∀ P Q : Op, entry (P-Q) i j = entry P i j-entry Q i j from fun _ _=>rfl,
    entry_comp,P,Q,add,scale,cross,left,right,reindex,product,b0,b1]
  rw [sub_eq_add_neg,neg_mul,one_mul]
  rfl

theorem b0_sub_id (J : W→Op) (x : W) :
    ∀ w i j, b0 J x w i j = identity w i j + b0 (fun y=>J y-ContinuousLinearMap.id ℝ W) x w i j := by
  intro w i j
  have hI : entry (ContinuousLinearMap.id ℝ W) i j = (if i=j then 1 else 0) := by
    unfold entry
    by_cases h : i=j
    · subst j
      simp [basisDir,EuclideanSpace.single]
    · simp [basisDir,EuclideanSpace.single,h]
  change entry (J x) i j = (if i=j then 1 else 0)+entry (J x-ContinuousLinearMap.id ℝ W) i j
  rw [← hI]
  change entry (J x) i j = entry (ContinuousLinearMap.id ℝ W) i j +
    (entry (J x) i j-entry (ContinuousLinearMap.id ℝ W) i j)
  ring

abbrev Price := ℝ×ℝ
def pc (p q : Price) : Price := (p.1*q.1, max (p.2*q.1) (p.1*q.2))
def pa (p q : Price) : Price := (p.1+q.1,p.2+q.2)
def jl (e p : Price) : Price := pa p (pc e p)
def jr (e p : Price) : Price := pa p (pc p e)
def js (e p : Price) : Price := jr e (jl e p)
def j2 (e a1 a2 : Price) : Price :=
  pa (pa (pc (js e a1) (jr e a1)) (pc (js e a1) (jr e a1))) (js e a2)

private theorem pa_pos {p q : Price} (hp : 0≤p.1) (hq : 0≤q.1) : 0≤(pa p q).1 :=
  add_nonneg hp hq

private theorem pc_pos {p q : Price} (hp : 0≤p.1) (hq : 0≤q.1) : 0≤(pc p q).1 :=
  mul_nonneg hp hq

private theorem jl_pos {e p : Price} (he : 0≤e.1) (hp : 0≤p.1) : 0≤(jl e p).1 :=
  pa_pos hp (pc_pos he hp)

private theorem jr_pos {e p : Price} (he : 0≤e.1) (hp : 0≤p.1) : 0≤(jr e p).1 :=
  pa_pos hp (pc_pos hp he)

private theorem js_pos {e p : Price} (he : 0≤e.1) (hp : 0≤p.1) : 0≤(js e p).1 :=
  jr_pos he (jl_pos he hp)

/-- Actual second inverse derivative prices in all slots. The only
zeroth inverse anisotropic input is its affine-free deviation. -/
theorem actual_inverse_allSlots (A J : W→Op) (x : W)
    (hA : ContDiff ℝ 2 A) (hJ : ContDiff ℝ 2 J)
    (hAJ : ∀ w, (A w).comp (J w)=ContinuousLinearMap.id ℝ W)
    (hJA : ∀ w, (J w).comp (A w)=ContinuousLinearMap.id ℝ W)
    (H : (I→ℝ)→ℝ) (hH : ∀ w,0≤H w)
    {e a1 a2 : Price} (he : 0≤e.1) (h1 : 0≤a1.1) (h2 : 0≤a2.1)
    (hE : Bound (b0 (fun w=>J w-ContinuousLinearMap.id ℝ W) x) H e.1 e.2)
    (hA1 : Bound (b1 A x) H a1.1 a1.2) (hA2 : Bound (b2 A x) H a2.1 a2.2) :
    Bound (b1 J x) H (js e a1).1 (js e a1).2 ∧
    Bound (b2 J x) H (j2 e a1 a2).1 (j2 e a1 a2).2 := by
  have hL {D : Type} [Fintype D] {p : Price} {M : (D→I)→I→I→ℝ}
      (hp : 0≤p.1) (hM : Bound M H p.1 p.2) :
      Bound (left (b0 J x) M) H (jl e p).1 (jl e p).2 :=
    Bound.leftInverse hH hp he (b0_sub_id J x) hE hM
  have hR {D : Type} [Fintype D] {p : Price} {M : (D→I)→I→I→ℝ}
      (hp : 0≤p.1) (hM : Bound M H p.1 p.2) :
      Bound (right M (b0 J x)) H (jr e p).1 (jr e p).2 :=
    Bound.rightInverse hH hp he (b0_sub_id J x) hE hM
  have hP := hR (jl_pos he h1) (hL h1 hA1)
  have hQ := hR h1 hA1
  have hY := hR (jl_pos he h2) (hL h2 hA2)
  have hc := Bound.contract (Equiv.sumComm D₁ D₁) hH (js_pos he h1) (jr_pos he h1) hP hQ
  have hn := Bound.contract (Equiv.refl D₂) hH (js_pos he h1) (jr_pos he h1) hP hQ
  rw [b1_inverse A J x (hA.differentiable (by norm_num) x) (hJ.differentiable (by norm_num) x) hAJ hJA,
    b2_inverse A J x hA hJ hAJ hJA]
  have hP' : Bound (scale (-1) (right (left (b0 J x) (b1 A x)) (b0 J x))) H
      (js e a1).1 (js e a1).2 := negScale hP
  have hY' : Bound (scale (-1) (right (left (b0 J x) (b2 A x)) (b0 J x))) H
      (js e a2).1 (js e a2).2 := negScale hY
  exact ⟨hP', (hc.add hn).add hY'⟩

def sv0 (e c0 : Price) := jl e c0
def sv1 (e a1 c0 c1 : Price) := pa (jl e c1) (pc (js e a1) c0)
def sv2 (e a1 a2 c0 c1 c2 : Price) := pa
  (pa (jl e c2) (pc (js e a1) c1))
  (pa (pc (js e a1) c1) (pc (j2 e a1 a2) c0))

private theorem j2_pos {e a1 a2 : Price} (he : 0≤e.1) (h1 : 0≤a1.1) (h2 : 0≤a2.1) :
    0≤(j2 e a1 a2).1 :=
  pa_pos (pa_pos (pc_pos (js_pos he h1) (jr_pos he h1))
    (pc_pos (js_pos he h1) (jr_pos he h1))) (js_pos he h2)

/-- Same H controls the exact upper-right skew coefficient and all its
slots after two derivatives. The affine part of J is removed exactly. -/
theorem actual_skew_allSlots (A J C : W→Op) (x : W)
    (hA : ContDiff ℝ 2 A) (hJ : ContDiff ℝ 2 J) (hC : ContDiff ℝ 2 C)
    (hAJ : ∀ w, (A w).comp (J w)=ContinuousLinearMap.id ℝ W)
    (hJA : ∀ w, (J w).comp (A w)=ContinuousLinearMap.id ℝ W)
    (H : (I→ℝ)→ℝ) (hH : ∀ w,0≤H w)
    {e a1 a2 c0 c1 c2 : Price} (he : 0≤e.1) (h1 : 0≤a1.1) (h2 : 0≤a2.1)
    (hc0 : 0≤c0.1) (hc1 : 0≤c1.1) (hc2 : 0≤c2.1)
    (hE : Bound (b0 (fun w=>J w-ContinuousLinearMap.id ℝ W) x) H e.1 e.2)
    (hA1 : Bound (b1 A x) H a1.1 a1.2) (hA2 : Bound (b2 A x) H a2.1 a2.2)
    (hC0 : Bound (b0 C x) H c0.1 c0.2) (hC1 : Bound (b1 C x) H c1.1 c1.2)
    (hC2 : Bound (b2 C x) H c2.1 c2.2) :
    let S : W→Op := fun y=>-((J y).comp (C y))
    Bound (b0 S x) H (sv0 e c0).1 (sv0 e c0).2 ∧
    Bound (b1 S x) H (sv1 e a1 c0 c1).1 (sv1 e a1 c0 c1).2 ∧
    Bound (b2 S x) H (sv2 e a1 a2 c0 c1 c2).1 (sv2 e a1 a2 c0 c1 c2).2 := by
  intro S
  obtain ⟨hJ1,hJ2⟩ := actual_inverse_allSlots A J x hA hJ hAJ hJA H hH he h1 h2 hE hA1 hA2
  have hL {D : Type} [Fintype D] {p : Price} {M : (D→I)→I→I→ℝ}
      (hp : 0≤p.1) (hM : Bound M H p.1 p.2) :
      Bound (left (b0 J x) M) H (jl e p).1 (jl e p).2 :=
    Bound.leftInverse hH hp he (b0_sub_id J x) hE hM
  have hb {D E G : Type} [Fintype D] [Fintype E] [Fintype G]
      (e : D⊕E ≃ G) {M : (D→I)→I→I→ℝ} {N : (E→I)→I→I→ℝ} {p q : Price}
      (hp : 0≤p.1) (hq : 0≤q.1) (hM : Bound M H p.1 p.2) (hN : Bound N H q.1 q.2) :
      Bound (reindex e (product M N)) H (pc p q).1 (pc p q).2 :=
    Bound.contract e hH hp hq hM hN
  have hP0 := hL hc0 hC0
  have hP1 := (hL hc1 hC1).add (hb (Equiv.sumEmpty D₁ D₀) (js_pos he h1) hc0 hJ1 hC0)
  have hx := hb (Equiv.sumComm D₁ D₁) (js_pos he h1) hc1 hJ1 hC1
  have hy := hb (Equiv.refl D₂) (js_pos he h1) hc1 hJ1 hC1
  have hP2 := ((hL hc2 hC2).add hx).add
    (hy.add (hb (Equiv.sumEmpty D₂ D₀) (j2_pos he h1 h2) hc0 hJ2 hC0))
  have hs : S = fun y=>(-1:ℝ) • compF J C y := by
    funext y
    exact (neg_one_smul ℝ ((J y).comp (C y))).symm
  have hJC : ContDiff ℝ 2 (compF J C) := hJ.clm_comp hC
  rw [hs,b0_smul,b1_smul _ hJC,b2_smul _ hJC,b0_comp,
    b1_comp _ _ _ (hJ.differentiable (by norm_num) x) (hC.differentiable (by norm_num) x),
    b2_comp _ _ _ hJ hC]
  refine ⟨?_,?_,?_⟩
  · exact negScale hP0
  · exact negScale hP1
  · exact negScale hP2

end ActualInverse

section ZerothBankGeometry
local instance (p : Prop) : Decidable p := Classical.propDecidable p

open ColdStartV13.ImplicitRowLinearSplit
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowStars
open ColdStartV13.CumulantMajorant
open ColdStartV13.GainAxisWeightedInverse (End inverse_sub_id_end)
open scoped InnerProduct

private abbrev T₂ := (PUnit ⊕ Fin 1)
private def out₂ : T₂ := .inl PUnit.unit
private def in₂ : T₂ := .inr 0

private def twoTensor (P : Op) : Tensor T₂ I :=
  fun z=>entry P (z out₂) (z in₂)

private theorem twoCases (s : T₂) : s=out₂ ∨ s=in₂ := by
  rcases s with (⟨⟩|n)
  · exact Or.inl rfl
  · exact Or.inr (congrArg Sum.inr (Subsingleton.elim _ _))

private def zeroRelabel : Slots D₀ ≃ T₂ :=
  (Equiv.sumCongr (Equiv.emptySum D₀ PUnit) (Equiv.refl PUnit)).trans
    (Equiv.sumCongr (Equiv.refl PUnit) (Equiv.ofUnique PUnit (Fin 1)))

private theorem twoTensor_b0 (F : W→Op) (x : W) :
    rename zeroRelabel (matrixTensor (b0 F x)) = twoTensor (F x) := by
  funext z
  rfl

private theorem entry_sum (P : Op) (w : I→ℝ) (i : I) :
    ∑ j,w j * entry P i j = (P (WithLp.toLp 2 w)) i := by
  let π := PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) i
  have h := congrArg (π.comp P) (basisDir_sum_local (WithLp.toLp 2 w))
  simpa only [π,entry,WithLp.ofLp_toLp,ContinuousLinearMap.comp_apply,map_sum,map_smul,
    PiLp.proj_apply,smul_eq_mul] using h

private theorem entry_adjoint (P : Op) (i j : I) :
    entry P.adjoint i j = entry P j i := by
  have h := ContinuousLinearMap.adjoint_inner_right P (basisDir i) (basisDir j)
  simpa [entry,basisDir,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right] using h

private def freeIn : I ≃ ({s : T₂ // s≠out₂}→I) where
  toFun i _ := i
  invFun f := f ⟨in₂,Sum.inr_ne_inl⟩
  left_inv _ := rfl
  right_inv f := by
    funext k
    rcases twoCases k.1 with h|h
    · exact False.elim (k.2 h)
    · exact congrArg f (Subtype.ext h.symm)

private def freeOut : I ≃ ({s : T₂ // s≠in₂}→I) where
  toFun i _ := i
  invFun f := f ⟨out₂,Sum.inl_ne_inr⟩
  left_inv _ := rfl
  right_inv f := by
    funext k
    rcases twoCases k.1 with h|h
    · exact congrArg f (Subtype.ext h.symm)
    · exact False.elim (k.2 h)

private theorem testOut (P : Op) (w : I→ℝ) :
    testAt (twoTensor P) out₂ w ∘ freeIn = fun i=>(P.adjoint (WithLp.toLp 2 w)) i := by
  funext i
  unfold testAt Function.comp twoTensor
  simp only [dite_eq_right (show in₂ ≠ out₂ from Sum.inr_ne_inl)]
  change (∑ k, w k * entry P k i) = _
  simp_rw [← entry_adjoint P i]
  exact entry_sum P.adjoint w i

private theorem testIn (P : Op) (w : I→ℝ) :
    testAt (twoTensor P) in₂ w ∘ freeOut = fun i=>(P (WithLp.toLp 2 w)) i := by
  funext i
  unfold testAt Function.comp twoTensor
  simp only [dite_eq_right (show out₂ ≠ in₂ from Sum.inl_ne_inr)]
  change (∑ k, w k * entry P i k) = _
  exact entry_sum P w i

private theorem sqrt_energy_relabel {S T : Type} [Fintype S] [Fintype T] (e : S≃T) (f : T→ℝ) :
    Real.sqrt (energy (f ∘ e))=Real.sqrt (energy f) := by
  congr 1
  unfold energy
  exact e.sum_comp (fun i=> (f i)^2)

open private ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm from ColdStartV13.ImplicitRowTestedSlots

theorem b0_tests_iff_end (F : W→Op) (x : W) (H : (I→ℝ)→ℝ) (t : ℝ) :
    allTests (matrixTensor (b0 F x)) (fun _ w=>H w) t ↔
      End (F x) (fun z=>H (fun j=>z j)) t := by
  have h₁ (w : I→ℝ) :
      hsNorm (testAt (twoTensor (F x)) in₂ w) = ‖F x (WithLp.toLp 2 w)‖ := by
    unfold hsNorm
    rw [ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm,← sqrt_energy_relabel freeOut,
      testIn,sqrt_energy_eq_norm]
  have h₂ (w : I→ℝ) :
      hsNorm (testAt (twoTensor (F x)) out₂ w) = ‖(F x).adjoint (WithLp.toLp 2 w)‖ := by
    unfold hsNorm
    rw [ColdStartV13.ImplicitRowTestedSlots.hsArray_eq_norm,← sqrt_energy_relabel freeIn,
      testOut,sqrt_energy_eq_norm]
  unfold hsNorm at h₁ h₂
  constructor
  · intro h
    have h' := allTests_rename zeroRelabel h
    rw [twoTensor_b0] at h'
    refine ⟨fun z=>?_,fun z=>?_⟩
    · have ht := h' in₂ (fun j=>z j)
      unfold hsNorm at ht
      rwa [h₁,WithLp.toLp_ofLp] at ht
    · have ht := h' out₂ (fun j=>z j)
      unfold hsNorm at ht
      rwa [h₂,WithLp.toLp_ofLp] at ht
  · intro h k w
    have h' : allTests (twoTensor (F x)) (fun _ w=>H w) t := by
      intro q z
      unfold hsNorm
      rcases twoCases q with rfl|rfl
      · rw [h₂]
        exact h.2 (WithLp.toLp 2 z)
      · rw [h₁]
        exact h.1 (WithLp.toLp 2 z)
    have hk := testAt_rename_hs zeroRelabel (matrixTensor (b0 F x)) k w
    rw [twoTensor_b0] at hk
    rw [← hk]
    exact h' _ _

theorem b0_allSplits_op (F : W→Op) (x : W) (p : ℝ) (hp : ‖F x‖≤p) :
    allSplits (matrixTensor (b0 F x)) p := by
  have ht : allSplits (twoTensor (F x)) p := by
    apply twoSlot_allSplits
    have h := linearMatrix_splitBound (F x)
    intro a b
    exact (h a b).trans (by gcongr)
  have he : matrixTensor (b0 F x) = rename zeroRelabel.symm (twoTensor (F x)) := by
    funext z
    rfl
  rw [he]
  exact allSplits_rename _ ht

/-- The zeroth inverse deviation bank follows from the original
terminal A-I Hessian test and the ordinary inverse operator cap.
It is not a separate anisotropic assumption for the fitted clock. -/
theorem actual_inverse_deviation_b0 (A J : W→Op) (x : W) (H : (I→ℝ)→ℝ)
    {p a j : ℝ} (hA : Bound (b0 (fun y=>A y-ContinuousLinearMap.id ℝ W) x) H p a)
    (hAJ : (A x).comp (J x)=ContinuousLinearMap.id ℝ W)
    (hJA : (J x).comp (A x)=ContinuousLinearMap.id ℝ W) (hJ : ‖J x‖≤j) :
    Bound (b0 (fun y=>J y-ContinuousLinearMap.id ℝ W) x) H (j+1) (j*a) := by
  have hE := (b0_tests_iff_end _ _ H a).mp hA.2
  refine ⟨b0_allSplits_op _ _ _ ((norm_sub_le _ _).trans
    (add_le_add hJ ContinuousLinearMap.norm_id_le)),(b0_tests_iff_end _ _ H (j*a)).mpr ?_⟩
  exact inverse_sub_id_end (A x) (J x) (fun z=>H (fun k=>z k)) hAJ hJA hE hJ

end ZerothBankGeometry

section FittedIdentity

private theorem b0_add (F G : W→Op) (x : W) :
    b0 (fun y=>F y+G y) x=add (b0 F x) (b0 G x) := rfl

omit [DecidableEq I] in
private theorem d_add (F G : W→Op) (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (x u : W) :
    d (fun y=>F y+G y) x u=d F x u+d G x u := by
  change fderiv ℝ (fun y=>F y+G y) x u=_
  rw [fderiv_fun_add (hF x) (hG x),add_apply]
  rfl

private theorem b1_add (F G : W→Op) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (x : W) :
    b1 (fun y=>F y+G y) x=add (b1 F x) (b1 G x) := by
  funext w i j
  unfold b1
  rw [d_add F G (hF.differentiable (by norm_num)) (hG.differentiable (by norm_num))]
  rfl

private theorem b2_add (F G : W→Op) (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (x : W) :
    b2 (fun y=>F y+G y) x=add (b2 F x) (b2 G x) := by
  funext w i j
  let u := basisDir (w (.inl PUnit.unit))
  let v := basisDir (w (.inr PUnit.unit))
  have hF' : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hG' : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hdF : Differentiable ℝ (fun y=>d F y u) := (hF'.clm_apply contDiff_const).differentiable one_ne_zero
  have hdG : Differentiable ℝ (fun y=>d G y u) := (hG'.clm_apply contDiff_const).differentiable one_ne_zero
  change entry (d (fun y=>d (fun z=>F z+G z) y u) x v) i j=_
  rw [funext (fun y=>d_add F G (hF.differentiable (by norm_num))
    (hG.differentiable (by norm_num)) y u)]
  rw [d_add _ _ hdF hdG]
  rfl

/-- The physical fitted Jacobian has an affine identity part. Split it off
before pricing its product with the ideal skew coefficient so the identity
never incurs a Hessian test. The genuine D_AΘ−I and skew banks suffice. -/
theorem fitted_clock_near_identity_allSlots (L S : W→Op) (x : W)
    (hL : ContDiff ℝ 2 L) (hS : ContDiff ℝ 2 S)
    (H : (I→ℝ)→ℝ) (hH : ∀ w,0≤H w) (δ : ℝ)
    {p0 p1 p2 q0 q1 q2 t0 t1 t2 s0 s1 s2 : ℝ}
    (hp0 : 0≤p0) (hp1 : 0≤p1) (hp2 : 0≤p2) (hq0 : 0≤q0) (hq1 : 0≤q1) (hq2 : 0≤q2)
    (hL0 : Bound (b0 (fun w=>L w-ContinuousLinearMap.id ℝ W) x) H p0 t0)
    (hL1 : Bound (b1 (fun w=>L w-ContinuousLinearMap.id ℝ W) x) H p1 t1)
    (hL2 : Bound (b2 (fun w=>L w-ContinuousLinearMap.id ℝ W) x) H p2 t2)
    (hS0 : Bound (b0 S x) H q0 s0) (hS1 : Bound (b1 S x) H q1 s1) (hS2 : Bound (b2 S x) H q2 s2) :
    let F : W→Op := fun y=>δ • compF L S y
    Bound (b0 F x) H (|δ| * q0 + |δ| * (p0*q0)) (|δ| * s0 + |δ| * max (t0*q0) (p0*s0)) ∧
    Bound (b1 F x) H (|δ| * q1 + |δ| * (p0*q1+p1*q0))
      (|δ| * s1 + |δ| * (max (t0*q1) (p0*s1)+max (t1*q0) (p1*s0))) ∧
    Bound (b2 F x) H (|δ| * q2 + |δ| * ((p0*q2+p1*q1)+(p1*q1+p2*q0)))
      (|δ| * s2 + |δ| * ((max (t0*q2) (p0*s2)+max (t1*q1) (p1*s1))+
        (max (t1*q1) (p1*s1)+max (t2*q0) (p2*s0)))) := by
  intro F
  let E := fun w=>L w-ContinuousLinearMap.id ℝ W
  let P : W→Op := fun y=>δ • compF E S y
  let Q : W→Op := fun y=>δ • S y
  have hE : ContDiff ℝ 2 E := hL.sub contDiff_const
  have hP : ContDiff ℝ 2 P := (hE.clm_comp hS).const_smul δ
  have hQ : ContDiff ℝ 2 Q := hS.const_smul δ
  obtain ⟨h0,h1,h2⟩ := fitted_clock_allSlots E S x hE hS H hH δ
    hp0 hp1 hp2 hq0 hq1 hq2 hL0 hL1 hL2 hS0 hS1 hS2
  have h0Q : Bound (b0 Q x) H (|δ| * q0) (|δ| * s0) := by
    change Bound (b0 (fun y=>δ • S y) x) H _ _
    rw [b0_smul]
    exact hS0.smul δ
  have h1Q : Bound (b1 Q x) H (|δ| * q1) (|δ| * s1) := by
    change Bound (b1 (fun y=>δ • S y) x) H _ _
    rw [b1_smul S hS]
    exact hS1.smul δ
  have h2Q : Bound (b2 Q x) H (|δ| * q2) (|δ| * s2) := by
    change Bound (b2 (fun y=>δ • S y) x) H _ _
    rw [b2_smul S hS]
    exact hS2.smul δ
  have hF : F=fun y=>Q y+P y := by
    funext y
    apply ContinuousLinearMap.ext
    intro z
    change (δ • ((L y).comp (S y))) z =
        (δ • S y + δ • ((L y-ContinuousLinearMap.id ℝ W).comp (S y))) z
    simp only [smul_apply,ContinuousLinearMap.comp_apply,
      sub_apply,ContinuousLinearMap.id_apply,add_apply]
    rw [← smul_add,add_comm,sub_add_cancel]
  rw [hF,b0_add,b1_add _ _ hQ hP,b2_add _ _ hQ hP]
  exact ⟨h0Q.add h0,h1Q.add h1,h2Q.add h2⟩

end FittedIdentity

section SourceMap

def centerJac (G : W×W→W) (x w : W) : Op :=
  fderiv ℝ (fun b=>G (b,w)) x

omit [DecidableEq I] in
private theorem centerJac_eq (G : W×W→W) (hG : ContDiff ℝ 3 G) (x w : W) :
    centerJac G x w =
      (fderiv ℝ G (x,w)).comp (ContinuousLinearMap.inl ℝ W W) := by
  let I := ContinuousLinearMap.inl ℝ W W
  have hI : HasFDerivAt (fun b : W=> (b,w)) I x := by
    have h := (I.hasFDerivAt (x:=x)).add_const (0,w)
    simpa [I,ContinuousLinearMap.inl_apply] using h
  have hh := (hG.differentiable (by norm_num) (x,w)).hasFDerivAt.comp x hI
  exact hh.fderiv

omit [DecidableEq I] in
theorem centerJac_smooth (G : W×W→W) (hG : ContDiff ℝ 3 G) (x : W) :
    ContDiff ℝ 2 (centerJac G x) := by
  have hD : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  rw [funext (centerJac_eq G hG x)]
  exact (hD.comp (contDiff_const.prodMk contDiff_id)).clm_comp contDiff_const

omit [DecidableEq I] in
private theorem flow_inverse_witness (φ : W≃W)
    (hφ : ContDiff ℝ 3 φ) (hψ : ContDiff ℝ 3 φ.symm) :
    let A : W→Op := fderiv ℝ φ
    let J : W→Op := fun w=>fderiv ℝ φ.symm (φ w)
    ContDiff ℝ 2 A ∧ ContDiff ℝ 2 J ∧
      (∀ w, (A w).comp (J w)=ContinuousLinearMap.id ℝ W) ∧
      (∀ w, (J w).comp (A w)=ContinuousLinearMap.id ℝ W) := by
  intro A J
  have hA : ContDiff ℝ 2 A := hφ.fderiv_right (by norm_num)
  have hJ : ContDiff ℝ 2 J := (hψ.fderiv_right (m:=2) (by norm_num)).comp (hφ.of_le (by norm_num))
  refine ⟨hA,hJ,fun w=>?_,fun w=>?_⟩
  · have h := ((hφ.differentiable (by norm_num) w).hasFDerivAt)
    have hd := (hψ.differentiable (by norm_num) (φ w)).hasFDerivAt
    have h' := hd
    have hAt : HasFDerivAt (⇑φ) (A w) (φ.symm (φ w)) := by simpa only [Equiv.symm_apply_apply] using h
    have hId := (hAt.comp (φ w) h').fderiv
    rw [show (⇑φ ∘ ⇑φ.symm : W→W)=id from funext φ.apply_symm_apply,fderiv_id] at hId
    exact hId.symm
  · have h := (hψ.differentiable (by norm_num) (φ w)).hasFDerivAt.comp w
      (hφ.differentiable (by norm_num) w).hasFDerivAt
    have hId := h.fderiv
    rw [show (⇑φ.symm ∘ ⇑φ : W→W)=id from funext φ.symm_apply_apply,fderiv_id] at hId
    exact hId.symm

/-- Read the exact inverse, centre derivative and fitted observation Jacobian
from their actual flow and fit maps; they are not abstract replacement fields. -/
theorem actual_fitted_flow_block_allSlots (φ : W≃W) (G : W×W→W) (Θ : W→W) (x w : W)
    (hφ : ContDiff ℝ 3 φ) (hψ : ContDiff ℝ 3 φ.symm)
    (hG : ContDiff ℝ 3 G) (hΘ : ContDiff ℝ 3 Θ) (hPath : ∀ y,φ y=G (x,y))
    (H : (I→ℝ)→ℝ) (hH : ∀ t,0≤H t) (δ : ℝ) {j : ℝ}
    (hJop : ‖fderiv ℝ φ.symm (φ w)‖≤j)
    {a0 a1 a2 c0 c1 c2 l0 l1 l2 : Price}
    (hpA1 : 0≤a1.1) (hpA2 : 0≤a2.1)
    (hpC0 : 0≤c0.1) (hpC1 : 0≤c1.1) (hpC2 : 0≤c2.1)
    (hpL0 : 0≤l0.1) (hpL1 : 0≤l1.1) (hpL2 : 0≤l2.1)
    (hA0 : Bound (b0 (fun y=>fderiv ℝ (fun z=>G (x,z)) y-ContinuousLinearMap.id ℝ W) w) H a0.1 a0.2)
    (hA1 : Bound (b1 (fderiv ℝ (fun z=>G (x,z))) w) H a1.1 a1.2)
    (hA2 : Bound (b2 (fderiv ℝ (fun z=>G (x,z))) w) H a2.1 a2.2)
    (hC0 : Bound (b0 (centerJac G x) w) H c0.1 c0.2)
    (hC1 : Bound (b1 (centerJac G x) w) H c1.1 c1.2)
    (hC2 : Bound (b2 (centerJac G x) w) H c2.1 c2.2)
    (hL0 : Bound (b0 (fun y=>fderiv ℝ Θ y-ContinuousLinearMap.id ℝ W) w) H l0.1 l0.2)
    (hL1 : Bound (b1 (fun y=>fderiv ℝ Θ y-ContinuousLinearMap.id ℝ W) w) H l1.1 l1.2)
    (hL2 : Bound (b2 (fun y=>fderiv ℝ Θ y-ContinuousLinearMap.id ℝ W) w) H l2.1 l2.2) :
    let F : W→Op := fun y=>δ • ((fderiv ℝ Θ y).comp
      (-((fderiv ℝ φ.symm (φ y)).comp (centerJac G x y))))
    let e : Price := (j+1,j*a0.2)
    let s0 := sv0 e c0
    let s1 := sv1 e a1 c0 c1
    let s2 := sv2 e a1 a2 c0 c1 c2
    let p0 := pa s0 (pc l0 s0)
    let p1 := pa s1 (pa (pc l0 s1) (pc l1 s0))
    let p2 := pa s2 (pa (pa (pc l0 s2) (pc l1 s1)) (pa (pc l1 s1) (pc l2 s0)))
    Bound (b0 F w) H (|δ| * p0.1) (|δ| * p0.2) ∧
    Bound (b1 F w) H (|δ| * p1.1) (|δ| * p1.2) ∧
    Bound (b2 F w) H (|δ| * p2.1) (|δ| * p2.2) := by
  intro F e s0 s1 s2 p0 p1 p2
  let A : W→Op := fderiv ℝ φ
  let J : W→Op := fun y=>fderiv ℝ φ.symm (φ y)
  let C := centerJac G x
  let L : W→Op := fderiv ℝ Θ
  let S : W→Op := fun y=>-((J y).comp (C y))
  obtain ⟨hAc,hJc,hAJ,hJA⟩ := flow_inverse_witness φ hφ hψ
  have hCc := centerJac_smooth G hG x
  have hLc : ContDiff ℝ 2 L := hΘ.fderiv_right (by norm_num)
  have hSc : ContDiff ℝ 2 S := (hJc.clm_comp hCc).neg
  have hφG : (⇑φ : W→W)=fun z=>G (x,z) := funext hPath
  have hA0' : Bound (b0 (fun y=>A y-ContinuousLinearMap.id ℝ W) w) H a0.1 a0.2 := by
    simpa only [A,hφG] using hA0
  have hA1' : Bound (b1 A w) H a1.1 a1.2 := by simpa only [A,hφG] using hA1
  have hA2' : Bound (b2 A w) H a2.1 a2.2 := by simpa only [A,hφG] using hA2
  have hE : Bound (b0 (fun y=>J y-ContinuousLinearMap.id ℝ W) w) H e.1 e.2 :=
    actual_inverse_deviation_b0 A J w H hA0' (hAJ w) (hJA w) hJop
  have hj : 0≤j := (norm_nonneg _).trans hJop
  have he : 0≤e.1 := by dsimp [e]; positivity
  obtain ⟨hs0,hs1,hs2⟩ := actual_skew_allSlots A J C w hAc hJc hCc hAJ hJA H hH he
    hpA1 hpA2 hpC0 hpC1 hpC2 hE hA1' hA2' hC0 hC1 hC2
  have ps0 : 0≤s0.1 := jl_pos he hpC0
  have ps1 : 0≤s1.1 := pa_pos (jl_pos he hpC1) (pc_pos (js_pos he hpA1) hpC0)
  have ps2 : 0≤s2.1 := pa_pos (pa_pos (jl_pos he hpC2) (pc_pos (js_pos he hpA1) hpC1))
    (pa_pos (pc_pos (js_pos he hpA1) hpC1) (pc_pos (j2_pos he hpA1 hpA2) hpC0))
  have h := fitted_clock_near_identity_allSlots L S w hLc hSc H hH δ
    hpL0 hpL1 hpL2 ps0 ps1 ps2 hL0 hL1 hL2 hs0 hs1 hs2
  simpa only [F,L,S,J,C,compF,p0,p1,p2,pa,pc, mul_add] using h

end SourceMap

section RawRead

/-- Bank of the literal coordinate entries of the actual iterated
Fréchet derivative, before inserting signed or clock-scaled factors. -/
def rawBank (F : W→Op) (x : W) (n : ℕ) : (Fin n→I)→I→I→ℝ :=
  fun z i j=>entry (iteratedFDeriv ℝ n F x (fun k=>basisDir (z k))) i j

/-- Differentiating the scalar matrix entry commutes exactly with
coordinate readout from the actual operator-valued derivative. -/
theorem rawBank_eq_entry_derivative (F : W→Op) (x : W) (n : ℕ)
    (hF : ContDiff ℝ n F) (z : Fin n→I) (i j : I) :
    rawBank F x n z i j =
      iteratedFDeriv ℝ n (fun y=>entry (F y) i j) x (fun k=>basisDir (z k)) := by
  let read : Op→L[ℝ]ℝ := (EuclideanSpace.proj i).comp
    (ContinuousLinearMap.apply ℝ W (basisDir j))
  have h := read.iteratedFDeriv_comp_left (hF.contDiffAt (x:=x)) le_rfl
  exact congrArg (fun f=>f (fun k=>basisDir (z k))) h.symm

private def raw0Equiv : Fin 0 ≃ D₀ := Equiv.equivOfIsEmpty _ _
private def raw1Equiv : Fin 1 ≃ D₁ := Equiv.ofUnique _ _
private def raw2Equiv : Fin 2 ≃ D₂ :=
  finSumFinEquiv.symm.trans
    (Equiv.sumCongr (Equiv.ofUnique (Fin 1) D₁) (Equiv.ofUnique (Fin 1) D₁))
    |>.trans (Equiv.sumComm D₁ D₁)

theorem b0_raw (F : W→Op) (x : W) : b0 F x = reindex raw0Equiv (rawBank F x 0) := by
  funext z i j
  simp only [b0, rawBank, reindex, iteratedFDeriv_zero_apply]

theorem b1_raw (F : W→Op) (x : W) : b1 F x = reindex raw1Equiv (rawBank F x 1) := by
  funext z i j
  simp only [b1, rawBank, reindex, iteratedFDeriv_one_apply]
  rfl

/-- At order two the coordinate labels swap because the last raw
Fréchet letter is the input for fderiv F, not the outer differentiation. -/
theorem b2_raw (F : W→Op) (x : W) (hF : ContDiff ℝ 2 F) :
    b2 F x = reindex raw2Equiv (rawBank F x 2) := by
  funext z i j
  have he0 : raw2Equiv 0 = Sum.inr PUnit.unit := by decide
  have he1 : raw2Equiv 1 = Sum.inl PUnit.unit := by decide
  let u := basisDir (z (Sum.inl PUnit.unit))
  let v := basisDir (z (Sum.inr PUnit.unit))
  have hD : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have h := ((ContinuousLinearMap.apply ℝ Op u).hasFDerivAt.comp x
    ((hD.differentiable one_ne_zero x).hasFDerivAt)).fderiv
  simp only [b2,rawBank,reindex,iteratedFDeriv_two_apply,Function.comp_apply,he0,he1]
  change entry ((fderiv ℝ (fun y=>fderiv ℝ F y u) x) v) i j = _
  rw [show (fun y=>(fderiv ℝ F y) u) = ((ContinuousLinearMap.apply ℝ Op u) ∘ fderiv ℝ F) from rfl,h]
  rfl

/-- Native tests on actual raw jets become the exact clock banks,
including the D² direction order. No symmetry or cardinality loss. -/
theorem native_raw_to_banks (F : W→Op) (x : W) (hF : ContDiff ℝ 2 F) (H : (I→ℝ)→ℝ)
    {p0 p1 p2 t0 t1 t2 : ℝ}
    (h0 : Bound (rawBank F x 0) H p0 t0)
    (h1 : Bound (rawBank F x 1) H p1 t1)
    (h2 : Bound (rawBank F x 2) H p2 t2) :
    Bound (b0 F x) H p0 t0 ∧ Bound (b1 F x) H p1 t1 ∧ Bound (b2 F x) H p2 t2 := by
  rw [b0_raw,b1_raw,b2_raw _ _ hF]
  exact ⟨h0.relabel _,h1.relabel _,h2.relabel _⟩

end RawRead

end
end ColdStartV13.ClockFittedAllSlots
#print axioms ColdStartV13.ClockFittedAllSlots.fitted_clock_allSlots

#print axioms ColdStartV13.ClockFittedAllSlots.actual_inverse_allSlots

#print axioms ColdStartV13.ClockFittedAllSlots.actual_skew_allSlots

#print axioms ColdStartV13.ClockFittedAllSlots.b0_tests_iff_end
#print axioms ColdStartV13.ClockFittedAllSlots.actual_inverse_deviation_b0

#print axioms ColdStartV13.ClockFittedAllSlots.fitted_clock_near_identity_allSlots

#print axioms ColdStartV13.ClockFittedAllSlots.centerJac_smooth
#print axioms ColdStartV13.ClockFittedAllSlots.actual_fitted_flow_block_allSlots

#print axioms ColdStartV13.ClockFittedAllSlots.rawBank_eq_entry_derivative
#print axioms ColdStartV13.ClockFittedAllSlots.native_raw_to_banks
