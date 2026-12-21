import ColdStartV13.VisitFreshLocalTaylor
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
namespace ColdStartV13.VisitFreshPiola
open Set MeasureTheory
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
local notation "P" => (X×E)
local notation "Op" => (E→L[ℝ]E)

def jac (ψ : P→E) (z : P) : Op := (fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ X E)
def lift (ψ : P→E) (z v : P) : P := (v.1, Ring.inverse (jac ψ z) (v.2-fderiv ℝ ψ z (v.1,0)))
omit [FiniteDimensional ℝ E] in
theorem jac_eq_fibre (ψ : P→E) (hψ : Differentiable ℝ ψ) (p : P) :
    jac ψ p=fderiv ℝ (fun a=>ψ (p.1,a)) p.2 := by
  have hi : HasFDerivAt (fun a : E=>(p.1,a)) (ContinuousLinearMap.inr ℝ X E) p.2 :=
    (hasFDerivAt_const (x:=p.2) p.1).prodMk (hasFDerivAt_id _)
  exact ((hψ p).hasFDerivAt.comp p.2 hi).fderiv.symm

private theorem inv_data (A : Op) (h : A.det≠0) :
    IsUnit A ∧ (∀ z,Ring.inverse A (A z)=z) ∧ ∀ z,A (Ring.inverse A z)=z := by
  let B := (A.toLinearMap.equivOfDetNeZero h).toContinuousLinearEquiv
  let e : Opˣ := ⟨B,B.symm,by apply ContinuousLinearMap.ext;intro x; exact B.apply_symm_apply x,
    by apply ContinuousLinearMap.ext;intro x; exact B.symm_apply_apply x⟩
  have he : (↑e : Op)=A := rfl
  have hi : Ring.inverse A=(B.symm : Op) := by rw [←he,Ring.inverse_unit];rfl
  exact ⟨⟨e,he⟩,fun z=>by rw [hi];exact B.symm_apply_apply z,fun z=>by rw [hi];exact B.apply_symm_apply z⟩

theorem lift_right (ψ : P→E) (z v : P) (hD : (jac ψ z).det≠0) :
    fderiv ℝ ψ z (lift ψ z v) = v.2 := by
  let k := (lift ψ z v).2
  have hsplit : lift ψ z v=(v.1,0)+(0,k) := by ext <;> simp [lift,k]
  rw [hsplit,map_add]
  change _ + jac ψ z k = _
  dsimp only [k,lift]
  rw [(inv_data (jac ψ z) hD).2.2 (v.2-fderiv ℝ ψ z (v.1,0))]
  abel

/-- Inverse-Jacobian Piola identity on the actual affine product chart.
The trace term in dj equals minus the tape divergence of the inverse
lift of a constant output direction, even for mixed center directions. -/
theorem divergence_lift (ψ : P→E) (hψ : ContDiff ℝ 2 ψ)
    (hpos : ∀ p, (jac ψ p).det≠0) (z v : P) :
    let w := lift ψ z v
    fderiv ℝ (fun a=> (lift ψ (z.1,a) v).2) z.2 =
      -(Ring.inverse (jac ψ z)).comp (fderiv ℝ (jac ψ) z w) := by
  intro w
  let I := ContinuousLinearMap.inr ℝ X E
  let T := fun p : P=>fderiv ℝ ψ p
  let η := fun p : P=>(lift ψ p v).2
  let U := fun p : P=>lift ψ p v
  have hT : Differentiable ℝ T := (hψ.fderiv_right (m:=1) (by norm_num)).differentiable_one
  let B := jac ψ
  let J := fun p=>Ring.inverse (B p)
  have hB : Differentiable ℝ B := hT.clm_comp (differentiable_const (c:=I))
  have hJ : Differentiable ℝ J := by
    intro p
    obtain ⟨e,he⟩ := (inv_data (B p) (hpos p)).1
    have h := hasFDerivAt_ringInverse (𝕜:=ℝ) e
    rw [he] at h
    exact (h.comp p (hB p).hasFDerivAt).differentiableAt
  have hη : Differentiable ℝ η := hJ.clm_apply
    ((differentiable_const (c:=v.2)).sub (hT.clm_apply (differentiable_const (c:=(v.1,(0:E))))))
  have hU : HasFDerivAt U ((0 : P→L[ℝ]X).prod (fderiv ℝ η z)) z :=
    (hasFDerivAt_const (x:=z) v.1).prodMk (hη z).hasFDerivAt
  have he : (fun p=>T p (U p))=(fun _ : P=>v.2) := funext (fun p=>lift_right ψ p v (hpos p))
  have h0 := ((hT z).hasFDerivAt.clm_apply hU).fderiv
  rw [he,(hasFDerivAt_const (x:=z) v.2).fderiv] at h0
  let K := (ContinuousLinearMap.compL ℝ E P E).flip I
  have hd : HasFDerivAt B (K.comp (fderiv ℝ T z)) z := K.hasFDerivAt.comp z (hT z).hasFDerivAt
  have hI : HasFDerivAt (fun a : E=>(z.1,a)) I z.2 := (hasFDerivAt_const (x:=z.2) z.1).prodMk (hasFDerivAt_id _)
  change fderiv ℝ (η ∘ fun a=>(z.1,a)) z.2 = _
  rw [((hη z).hasFDerivAt.comp z.2 hI).fderiv,hd.fderiv]
  apply ContinuousLinearMap.ext
  intro k
  have h := congrArg (fun C : P→L[ℝ]E => C (I k)) h0
  change (0:E) = T z (0, fderiv ℝ η z (I k)) + fderiv ℝ T z (I k) w at h
  have hsym : fderiv ℝ T z (I k) w=fderiv ℝ T z w (I k) :=
    (hψ.contDiffAt.isSymmSndFDerivAt (by simp)) _ _
  rw [hsym] at h
  have heq : B z (fderiv ℝ η z (I k)) = -(fderiv ℝ T z w (I k)) := by
    change T z (0,_) = _
    rw [←add_eq_zero_iff_eq_neg]
    exact h.symm
  change fderiv ℝ η z (I k) = -(Ring.inverse (B z) (fderiv ℝ T z w (I k)))
  rw [←(inv_data (B z) (hpos z)).2.1 (fderiv ℝ η z (I k)),heq,map_neg]
#print axioms divergence_lift
#print axioms lift_right
end
end ColdStartV13.VisitFreshPiola

