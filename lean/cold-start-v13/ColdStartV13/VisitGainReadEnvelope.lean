import ColdStartV13.VisitFamilyPoly
namespace ColdStartV13.VisitGainReadEnvelope
open ColdStartV13.VisitFamilyPoly ColdStartV13.VisitJetPolyPrice
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
set_option maxHeartbeats 650000
def read (A : E→E→L[ℝ]ℝ) (P : E→E→L[ℝ]E) (S : F→F→L[ℝ]ℝ)
    (Q : E→L[ℝ]F) (v x : E) : ℝ := A x v + S (Q x) (Q (P x v))
def readDot (A : E→E→L[ℝ]ℝ) (P : E→E→L[ℝ]E) (S : F→F→L[ℝ]ℝ)
    (Q dQ : E→L[ℝ]F) (v dv x : E) : ℝ :=
    A x dv + (fderiv ℝ S (Q x) (dQ x)) (Q (P x v)) + S (Q x) (dQ (P x v) + Q (P x dv))
/-- Differentiates the original gain-dependent retained score at a *fixed raw*
coordinate; the observed direction is permitted to move. No C³ likelihood. -/
theorem hasDeriv (A : E→E→L[ℝ]ℝ) (P : E→E→L[ℝ]E) (S : F→F→L[ℝ]ℝ)
    (Q : ℝ→E→L[ℝ]F) (dQ : E→L[ℝ]F) (v : ℝ→E) (dv : E) (s : ℝ) (x : E)
    (hS : DifferentiableAt ℝ S (Q s x)) (hQ : HasDerivAt Q dQ s) (hv : HasDerivAt v dv s) :
    HasDerivAt (fun t=>read A P S (Q t) (v t) x) (readDot A P S (Q s) dQ (v s) dv x) s := by
  have hs := hS.hasFDerivAt.comp_hasDerivAt s (hQ.clm_apply (hasDerivAt_const s x))
  have hy := (P x).hasFDerivAt.comp_hasDerivAt s hv
  have hz := (A x).hasFDerivAt.comp_hasDerivAt s hv
  have h := hz.add (hs.clm_apply (hQ.clm_apply hy))
  apply h.congr_deriv
  dsimp only [Function.comp_apply,readDot]
  simp only [map_zero,add_zero]
  ring
variable {I : Type*}
/-- A single polynomial bounds every score, every derivative, and every
log-density time read on a family of uniformly bounded gain/column jets. -/
theorem uniform (A : E→E→L[ℝ]ℝ) (P : E→E→L[ℝ]E) (S : F→F→L[ℝ]ℝ)
    (Q dQ : I→E→L[ℝ]F) (v dv : I→E) (hA : Grows A) (hP : Grows P) (hS : Jet S)
    {K : ℝ} (hK : 0≤K) (hQ : ∀ i,‖Q i‖≤K) (hdQ : ∀ i,‖dQ i‖≤K)
    (hv : ∀ i,‖v i‖≤K) (hdv : ∀ i,‖dv i‖≤K) :
    Family (fun i x=>read A P S (Q i) (v i) x) ∧
    Family (fun i x=>readDot A P S (Q i) (dQ i) (v i) (dv i) x) ∧
    Family (fun i x=>S (Q i x) (dQ i x)) := by
  let hf := Family.param (E:=E) hK hQ
  let hd := Family.param (E:=E) hK hdQ
  let hw := Family.param (E:=E) hK hv
  let hdw := Family.param (E:=E) hK hdv
  let hs := (hf.apply Family.id).comp hS.val
  let hds := (hf.apply Family.id).comp hS.grad
  let hx := (Family.fixed hP).apply hw
  let hy := (Family.fixed hP).apply hdw
  exact ⟨((Family.fixed hA).apply hw).add (hs.apply (hf.apply hx)),
    (((Family.fixed hA).apply hdw).add ((hds.apply (hd.apply Family.id)).apply (hf.apply hx))).add
      (hs.apply ((hd.apply hx).add (hf.apply hy))), hs.apply (hd.apply Family.id)⟩
end
end ColdStartV13.VisitGainReadEnvelope
#print axioms ColdStartV13.VisitGainReadEnvelope.hasDeriv
#print axioms ColdStartV13.VisitGainReadEnvelope.uniform
