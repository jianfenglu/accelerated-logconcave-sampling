import ColdStartV13.VisitStackBookLagAssembly

/-! Invert the unchanged original Marked constructor on its free
indices. No wide sampling chart, extra measure, or auxiliary quantity. -/
namespace ColdStartV13.V0808GainGridBookMarkedProjection
open MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitTriangularTrace (Tape extend nextCenter)
open ColdStartV13.VisitStackScaledPath (Program center)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackScaledReadRows (ReadIdx)
open ColdStartV13.VisitStackBookLagAssembly (Marked)
open ColdStartV13.VisitStackBookLagStep (rawTail rawPrefix)
open ColdStartV13.VisitStackLocalLagLift (mark)
open ColdStartV13.VisitStackBookSourceSmooth (rootLog)
open ColdStartV13.VisitStackPaidRiesz (pairPaid rootPaid)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "Y" => X×B

private theorem center_surjective {n : ℕ} (P : Program X n) : Function.Surjective (center P) := by
  induction P with
  | root a f =>
    intro x
    exact ⟨(x,0),by simp [center]⟩
  | block P a b f ih =>
    intro x
    obtain ⟨y,hy⟩ := ih x
    exact ⟨(y,0,0),by simpa only [center,nextCenter,smul_zero,add_zero] using hy⟩

/-- Extract the true fibre from a single equality of extended charts.
The prefix equality follows from the first component; surjectivity of
its ordinary affine center then identifies every fixed-center block. -/
private theorem extend_fibre {n : ℕ} (c c' : (Tape X n)≃(Tape X n)) (P : Program X n)
    (θ θ' : X→B≃ᵐB)
    (he : extend c (center P) (fun x=>(θ x).toEquiv)=
      extend c' (center P) (fun x=>(θ' x).toEquiv)) : c=c' ∧ θ=θ' := by
  have hc : c=c' := by
    apply Equiv.ext
    intro a
    exact congrArg (fun s : (Tape X (n+1))≃(Tape X (n+1))=>(s (a,0)).1) he
  refine ⟨hc,?_⟩
  subst c'
  funext x
  apply MeasurableEquiv.ext
  funext b
  obtain ⟨a,ha⟩ := center_surjective P x
  have hh := congrArg (fun s : (Tape X (n+1))≃(Tape X (n+1))=>(s (c.symm a,b)).2) he
  change θ (center P (c (c.symm a))) b=θ' (center P (c (c.symm a))) b at hh
  simpa only [c.apply_symm_apply,ha] using hh


private def lastRadius : Radii (n+1)→ℝ
  | .append _ r _ => r

private def parentProgram : Program X (n+1)→Program X n
  | .block P _ _ _ => P

private def firstWeight : Program X (n+1)→ℝ
  | .block _ a _ _ => a

private def secondWeight : Program X (n+1)→ℝ
  | .block _ _ b _ => b

/-- Last paid rows of *any* original Marked certificate. Match on
free indices before carrying out the three exact constructor
identifications. No uniqueness of an arbitrary observable family is
assumed. The measured fibre is equal everywhere, not just almost surely. -/
theorem marked_right (μ : Measure X) {R' : Radii (n+1)} {P' : Program X (n+1)}
    {e' : Tape X (n+1)≃Tape X (n+1)} {j' : Fin ((n+1)+1)→Tape X (n+1)→ℝ}
    {y : Tape X (n+1)} {q : Tape X (n+1)→L[ℝ]ℝ} {M' : ReadIdx (n+1)→X}
    (hM : Marked μ R' P' e' j' y q M')
    (R : Radii n) (P : Program X n) (r : ℝ) (hr : 0<r) (g₁ g₂ : ℝ)
    (c : Tape X n≃Tape X n) (θ : X→B≃ᵐB) (f : Y→B)
    (hR : R'=R.append r hr) (hP : P'=Program.block P (r*g₁) (r*g₂) f)
    (hE : e'=extend c (center P) (fun x=>(θ x).toEquiv))
    (b : Option Bool) :
    M' (Sum.inr b)=pairPaid r (VisitStackActualGainLag.pairMark μ r g₁ g₂ θ
      (center P y.1,(e'.symm y).2) (rawTail q)) b := by
  cases hM with
  | @append n₀ R₀ P₀ c₀ j₀ r₀ hr₀ g₀₁ g₀₂ f₀ θ₀ y₀ q₀ m₀ hm₀ =>
    have hρ : r₀=r := congrArg (lastRadius (n:=n)) hR
    subst r₀
    have hParent : P₀=P := congrArg (parentProgram (d:=d) (n:=n)) hP
    have h₁ : r*g₀₁=r*g₁ := congrArg (firstWeight (d:=d) (n:=n)) hP
    have h₂ : r*g₀₂=r*g₂ := congrArg (secondWeight (d:=d) (n:=n)) hP
    have hg₁ : g₀₁=g₁ := mul_left_cancel₀ hr.ne' h₁
    have hg₂ : g₀₂=g₂ := mul_left_cancel₀ hr.ne' h₂
    subst P₀
    subst g₀₁
    subst g₀₂
    obtain ⟨hc,hθ⟩ := extend_fibre c₀ c P θ₀ θ hE
    subst θ₀
    rfl

private def parentRadius : Radii (n+1)→Radii n
  | .append R _ _ => R

/-- Restriction to every earlier native tag yields its original Marked
certificate with the literal raw covector prefix and observed tape. -/
theorem marked_left (μ : Measure X) {R' : Radii (n+1)} {P' : Program X (n+1)}
    {e' : Tape X (n+1)≃Tape X (n+1)} {j' : Fin ((n+1)+1)→Tape X (n+1)→ℝ}
    {y : Tape X (n+1)} {q : Tape X (n+1)→L[ℝ]ℝ} {M' : ReadIdx (n+1)→X}
    (hM : Marked μ R' P' e' j' y q M')
    (R : Radii n) (P : Program X n) (r : ℝ) (hr : 0<r) (a b : ℝ)
    (c : Tape X n≃Tape X n) (θ : X→B≃ᵐB) (f : Y→B)
    (j : Fin (n+1)→Tape X n→ℝ) (last : Tape X (n+1)→ℝ)
    (hR : R'=R.append r hr) (hP : P'=Program.block P a b f)
    (hE : e'=extend c (center P) (fun x=>(θ x).toEquiv))
    (hJ : j'=Fin.snoc (fun i w=>j i w.1) last) :
    Marked μ R P c j y.1 (rawPrefix q) (fun k=>M' (Sum.inl k)) := by
  cases hM with
  | @append n₀ R₀ P₀ c₀ j₀ r₀ hr₀ g₀₁ g₀₂ f₀ θ₀ y₀ q₀ m₀ hm₀ =>
    have hParentR : R₀=R := congrArg (parentRadius (n:=n)) hR
    have hParentP : P₀=P := congrArg parentProgram hP
    have hc : c₀=c := by
      apply Equiv.ext
      intro u
      exact congrArg (fun a : Tape X (n+1)≃Tape X (n+1)=>(a (u,(0:B))).1) hE
    have hPrefixJ : j₀=j := by
      funext i u
      have h := congrArg (fun k : Fin ((n+1)+1)→Tape X (n+1)→ℝ=>
        k i.castSucc (u,(0:B))) hJ
      simpa only [Fin.snoc_castSucc] using h
    subst R₀
    subst P₀
    subst c₀
    subst j₀
    exact hm₀

private def rootWeight : Program X 0→ℝ
  | .root t _ => t

/-- The two root tags of the same universal Book family. The literal
root chart and time are read back from the exact indexed witnesses.
This is pointwise mark identity, not a claimed root moment estimate. -/
theorem marked_root (μ : Measure X) {R : Radii 0} {P : Program X 0}
    {e : Tape X 0≃Tape X 0} {j : Fin (0+1)→Tape X 0→ℝ}
    {y : Tape X 0} {q : Tape X 0→L[ℝ]ℝ} {M : ReadIdx 0→X}
    (hM : Marked μ R P e j y q M) (t : ℝ) (f : X×X→X) (θ : X→X≃ᵐX)
    (hP : P=Program.root t f)
    (hE : e=extend (Equiv.refl X) id (fun x=>(θ x).toEquiv)) (b : Bool) :
    M b=rootPaid (mark (fun x=>(θ x).toEquiv) (rootLog μ t θ)
      ((VisitStackLocalLagLift.chart (fun x=>(θ x).toEquiv)).symm y)
      (q.comp (ContinuousLinearMap.inr ℝ X X))) b := by
  cases hM with
  | root t₀ f₀ θ₀ y₀ q₀ =>
    have ht : t₀=t := congrArg (rootWeight (d:=d)) hP
    have hθ : θ₀=θ := by
      funext x
      apply MeasurableEquiv.ext
      funext w
      exact congrArg (fun c : (Tape X 0)≃(Tape X 0)=>(c (x,w)).2) hE
    subst t₀
    subst θ₀
    rfl

end
end ColdStartV13.V0808GainGridBookMarkedProjection

#print axioms ColdStartV13.V0808GainGridBookMarkedProjection.marked_right
#print axioms ColdStartV13.V0808GainGridBookMarkedProjection.marked_left
#print axioms ColdStartV13.V0808GainGridBookMarkedProjection.marked_root
