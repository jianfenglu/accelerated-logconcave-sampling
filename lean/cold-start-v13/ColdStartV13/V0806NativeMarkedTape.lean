import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitStackBookLagAssembly

namespace ColdStartV13.V0806NativeMarkedTape
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackScaledPath (Program center chart)
open ColdStartV13.VisitStackScaledReadRows (ReadIdx)
open ColdStartV13.VisitStackBookLagAssembly (Marked)
open ColdStartV13.VisitStackBookLagStep (rawPrefix rawTail)
open ColdStartV13.VisitStackBookSourceSmooth (rootLog)
open ColdStartV13.VisitStackLocalLagLift (mark)
open ColdStartV13.VisitStackPaidLagPacking (appendMarks)
open ColdStartV13.VisitStackPaidRiesz (rootPaid pairPaid)
open ColdStartV13.VisitStackActualGainLag (pairMark)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "B" => X×X

/-- A row is evaluated on the genuine raw prefix, at the original
program's forward fibre, tested by the restriction of the *same*
incoming covector. No observed inverse or formal choice of local
book remains in this description. -/
inductive Direct (μ : Measure X) : {n : ℕ}→Radii n→Program X n→
    Tape X n→(Tape X n→L[ℝ]ℝ)→(ReadIdx n→X)→Prop
  | root (t : ℝ) (f : X×X→X) (θ : X→X≃ᵐX) (_ : ∀x z,θ x z=f (x,z))
      (v : X×X) (p : (X×X)→L[ℝ]ℝ) :
      Direct μ .root (.root t f) v p
        (rootPaid (mark (fun x=>(θ x).toEquiv) (rootLog μ t θ) v
          (p.comp (ContinuousLinearMap.inr ℝ X X))))
  | append {n : ℕ} {R : Radii n} {P : Program X n} {r : ℝ} (hr : 0<r)
      (a b : ℝ) (f : X×B→B) (θ : X→B≃ᵐB) (_ : ∀x z,θ x z=f (x,z))
      (v : Tape X (n+1)) (p : Tape X (n+1)→L[ℝ]ℝ)
      (m : ReadIdx n→X) (hm : Direct μ R P v.1 (rawPrefix p) m) :
      Direct μ (R.append r hr) (.block P a b f) v p
        (appendMarks m (pairPaid r (pairMark μ r (a/r) (b/r) θ (center P (chart P v.1),v.2) (rawTail p))))

theorem center_surjective (P : Program X n) : Function.Surjective (center P) := by
  induction P with
  | root t f =>
    intro x
    refine ⟨(x,0),?_⟩
    change x+t • (0:X)=x
    rw [smul_zero,add_zero]
  | block P a b f ih =>
    intro x
    obtain ⟨z,hz⟩ := ih x
    refine ⟨(z,0,0),?_⟩
    change VisitStackScaledPath.center P z+a • (0:X)+b • (0:X)=x
    rw [smul_zero,smul_zero,add_zero,add_zero,hz]

/-- The finite-dimensional triangular factorization determines not
only the full chart but the entire native marked covector bank. In
particular the rank-two fibre of a chosen book cannot silently
differ at centers outside a parametrized path. -/
theorem direct {μ : Measure X} {R : Radii n} {P : Program X n}
    {e : Tape X n≃Tape X n} {j : Fin (n+1)→Tape X n→ℝ}
    {y : Tape X n} {p : Tape X n→L[ℝ]ℝ} {m : ReadIdx n→X}
    (hm : Marked μ R P e j y p m) (he : ∀v,e v=chart P v) :
    Direct μ R P (e.symm y) p m := by
  induction hm with
  | root t f θ y p =>
    have hθ (x z : X) : θ x z=f (x,z) := congrArg Prod.snd (he (x,z))
    exact Direct.root t f θ hθ _ p
  | @append n R P c j r hr g₁ g₂ f θ y p m hm ih =>
    let e : Tape X (n+1)≃Tape X (n+1) := extend c (center P) (fun x=>(θ x).toEquiv)
    have hC (z : Tape X n) : c z=chart P z := congrArg Prod.fst (he (z,(0:B)))
    have hθ (x : X) (z : B) : θ x z=f (x,z) := by
      obtain ⟨v,hv⟩ := center_surjective P x
      have h := congrArg Prod.snd (he (c.symm v,z))
      change θ (center P (c (c.symm v))) z=f (center P (chart P (c.symm v)),z) at h
      rwa [←hC,c.apply_symm_apply,hv] at h
    have hmark : Direct μ R P ((e.symm y).1) (rawPrefix p) m := ih hC
    have hc₀ : center P (chart P ((e.symm y).1))=center P y.1 := by
      change center P (chart P (c.symm y.1))=_
      rw [←hC,c.apply_symm_apply]
    have ha (g : ℝ) : r*g/r=g := by rw [mul_comm r,mul_div_cancel_right₀ _ hr.ne']
    have hA := Direct.append hr (r*g₁) (r*g₂) f θ hθ (e.symm y) p m hmark
    simp only [ha,hc₀] at hA
    change Direct μ (R.append r hr) (.block P (r*g₁) (r*g₂) f) (e.symm y) p
      (appendMarks m (pairPaid r (pairMark μ r g₁ g₂ θ (center P y.1,(e.symm y).2) (rawTail p))))
    exact hA

private theorem same_fibre {Y : Type*} [MeasurableSpace Y] {f : X×Y→Y} {a b : X→Y≃ᵐY}
    (ha : ∀x z,a x z=f (x,z)) (hb : ∀x z,b x z=f (x,z)) : a=b := by
  funext x
  apply MeasurableEquiv.ext
  funext z
  exact (ha x z).trans (hb x z).symm

theorem unique {μ : Measure X} {R : Radii n} {P : Program X n} {v : Tape X n}
    {p : Tape X n→L[ℝ]ℝ} {m m' : ReadIdx n→X}
    (h : Direct μ R P v p m) (h' : Direct μ R P v p m') : m=m' := by
  induction h with
  | root t f θ hθ v p =>
    cases h' with
    | root _ _ τ hτ _ _ =>
      obtain rfl := same_fibre hθ hτ
      rfl
  | append hr a b f θ hθ v p m hm ih =>
    cases h' with
    | append _ _ _ _ τ hτ _ _ m' hm' =>
      obtain rfl := same_fibre hθ hτ
      rw [ih hm']

#print axioms center_surjective
#print axioms direct
#print axioms unique
end
end ColdStartV13.V0806NativeMarkedTape

#assert_standard_axioms ColdStartV13.V0806NativeMarkedTape.direct
#assert_standard_axioms ColdStartV13.V0806NativeMarkedTape.unique
