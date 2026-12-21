import ColdStartV13.VisitClockCancellation
import ColdStartV13.ImplicitRowMap

/-! Exact fitted local observations on the signed implicit cube,
with arbitrary source radius ratio and speed. -/
namespace ColdStartV13.VisitFittedLocal
open Finset
open ColdStartV13.VisitCoefficients ColdStartV13.VisitGrid ColdStartV13.VisitClockCancellation
open ColdStartV13.VisitController ColdStartV13.Quadrature ColdStartV13.ImplicitRowMap
open scoped BigOperators NNReal
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def rowEval {p : ℕ} (c : Cube p→ℝ) (Q : Cube p→V) : V := ∑ j, c j • Q j

private theorem rowEval_add {p : ℕ} (c d : Cube p→ℝ) (Q : Cube p→V) :
    rowEval (c+d) Q = rowEval c Q+rowEval d Q := by
  simp only [rowEval,Pi.add_apply,add_smul,Finset.sum_add_distrib]

private theorem rowEval_sub {p : ℕ} (c d : Cube p→ℝ) (Q : Cube p→V) :
    rowEval (c-d) Q = rowEval c Q-rowEval d Q := by
  simp only [rowEval,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]

private theorem rowEval_smul {p : ℕ} (x : ℝ) (c : Cube p→ℝ) (Q : Cube p→V) :
    rowEval (x • c) Q = x • rowEval c Q := by
  simp only [rowEval,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

/-- The tensor polynomial reconstructed from the actual force table. -/
def fittedValue (p : ℕ) (Q : Cube p→V) (u v z : ℝ) : V :=
  rowEval (tensor p (value ((2^p)^2) u) (value (2^p) v) (value (2^p) z)) Q

/-- Tensor interpolation reproduces the given table at every source
node, including both endpoints and the central angle. -/
theorem fittedValue_at_node (p : ℕ) (Q : Cube p→V) (i : Cube p) :
    fittedValue p Q (node ((2^p)^2) i.1) (node (2^p) i.2.1) (node (2^p) i.2.2) = Q i := by
  classical
  have h₀ : 0<(2^p:ℕ) := by positivity
  have h₁ : 0<((2^p)^2:ℕ) := by positivity
  unfold fittedValue rowEval tensor
  simp only [value_at_node h₀,value_at_node h₁]
  rw [show (fun j : Cube p =>
      ((if j.1=i.1 then (1:ℝ) else 0)*(if j.2.1=i.2.1 then 1 else 0)*
        (if j.2.2=i.2.2 then 1 else 0)) • Q j) =
      (fun j => if j=i then Q i else 0) from funext (fun j => by
    by_cases h : j=i
    · subst j; simp
    · by_cases h₀' : j.1=i.1 <;> by_cases h₁' : j.2.1=i.2.1 <;>
        by_cases h₂' : j.2.2=i.2.2 <;> simp [h,h₀',h₁',h₂']
      exact False.elim (h (Prod.ext h₀' (Prod.ext h₁' h₂'))))]
  simp

/-- First fitted clock component before adding back the exact
zero-gain impulse; Eq. (cube) with the tensor row readout. -/
def fittedC (p : ℕ) (r δ R L : ℝ) (W : V) (Q : Cube p→V) (u : ℝ) : V :=
  W-r • rowEval (dRow p R 0 1 (1/2)) Q-(δ/(R^2/L)) • rowEval (zdRow p R u) Q

def fittedG (p : ℕ) (δ : ℝ) (G : V) (Q : Cube p→V) (u : ℝ) : V :=
  G+δ • rowEval (gRow p u) Q

def fittedHoriz (p : ℕ) (r δ R L : ℝ) (W : V) (Q : Cube p→V) (u v z : ℝ) : V :=
  fittedC p r δ R L W Q u +
    r • rowEval (dRow p R u 1 (1/2)) Q-r • rowEval (dRow p R u v z) Q

def fittedVert (p : ℕ) (r δ R L : ℝ) (G : V) (Q : Cube p→V) (u z : ℝ) : V :=
  fittedG p δ G Q u + (r*(R^2/L)) • rowEval (zRow p u z) Q

/-- The exact full fitted read in the paper and the signed
coefficient row used by the source are identical. -/
theorem fitted_signed_eq (p : ℕ) (r δ R L : ℝ) (x W G : V) (Q : Cube p→V) (i : Cube p) :
    let u := node ((2^p)^2) i.1
    let v := node (2^p) i.2.1
    let z := node (2^p) i.2.2
    x+(r*tAt p R i) • W+(r*θAt p R L i) • G+
      rowEval (coefficient p r δ R L i) Q =
    x+(r*tAt p R i) • fittedHoriz p r δ R L W Q u v z+
      (r*θAt p R L i) • fittedVert p r δ R L G Q u z := by
  intro u v z
  change _+rowEval ((r*tAt p R i) • thetaW p r δ R L u v z+
    (r*θAt p R L i) • thetaG p r δ R L u z) Q=_
  simp only [thetaW,thetaG,rowEval_add,rowEval_sub,rowEval_smul,
    fittedHoriz,fittedVert,fittedC,fittedG,smul_add,smul_sub]
  abel

variable [CompleteSpace V]

/-- Zero gain, pure output geometry and Eq. (impl-G) on the actual
finite implicit table. No approximation bound is used. -/
theorem actual_fitted_cube_interface {p : ℕ} (hp : 1≤p) (r δ R L : ℝ)
    (hR : 0<R) (hR1 : R≤1/2) (x W G : V) (f : ℝ→V→V) {a m : NNReal}
    (hF : ∀ j : Cube p, LipschitzWith a (f (r*scale p R L j)))
    (hrow : ∀ i : Cube p, (∑ j, |coefficient p r δ R L i j|)≤(m:ℝ))
    (hsmall : a*m<1) :
    let T := coefficient p r δ R L
    let force := fun j => f (r*scale p R L j)
    let rhs := fun i : Cube p => x+(r*tAt p R i) • W+(r*θAt p R L i) • G
    let Y := solve T force hF hrow hsmall rhs
    let Q := fun j => force j (Y j)
    (∀ i : Cube p, let u := node ((2^p)^2) i.1
      let v := node (2^p) i.2.1
      let z := node (2^p) i.2.2
      Y i=x+(r*tAt p R i) • fittedHoriz p r δ R L W Q u v z+
        (r*θAt p R L i) • fittedVert p r δ R L G Q u z) ∧
    (∀ i : Clock p, Y (startIndex i)=x ∧ Q (startIndex i)=f r x) ∧
    (∀ i : Clock p, let C := fittedC p r δ R L W Q (node ((2^p)^2) i)
      Y (outIndex i)=x+(r*ColdStartV13.VisitShift.endpoint R) • C ∧
      Q (outIndex i)=f (r*R) (x+(r*ColdStartV13.VisitShift.endpoint R) • C)) ∧
    fittedG p δ G Q 1=G+δ • (f r x-ForceTree.mean (outputWeight p) (fun i => Q (outIndex i))) := by
  intro T force rhs Y Q
  have hRow (i : Cube p) : Y i=rhs i+rowEval (T i) Q :=
    congrFun (solve_eq T force hF hrow hsmall rhs) i
  have hRead (i : Cube p) :
      let u := node ((2^p)^2) i.1
      let v := node (2^p) i.2.1
      let z := node (2^p) i.2.2
      Y i=x+(r*tAt p R i) • fittedHoriz p r δ R L W Q u v z+
        (r*θAt p R L i) • fittedVert p r δ R L G Q u z := by
    exact (hRow i).trans (fitted_signed_eq p r δ R L x W G Q i)
  have hStart (i : Clock p) : Y (startIndex i)=x ∧ Q (startIndex i)=f r x := by
    obtain ⟨ht,hθ,hs⟩ := start_geometry hp R L i
    have hh := hRead (startIndex i)
    dsimp only at hh
    rw [ht,hθ] at hh
    simp only [mul_zero,zero_smul,add_zero] at hh
    refine ⟨hh,?_⟩
    change f (r*scale p R L (startIndex i)) (Y (startIndex i))=_
    rw [hs,mul_one,hh]
  have hOut (i : Clock p) :
      let C := fittedC p r δ R L W Q (node ((2^p)^2) i)
      Y (outIndex i)=x+(r*ColdStartV13.VisitShift.endpoint R) • C ∧
      Q (outIndex i)=f (r*R) (x+(r*ColdStartV13.VisitShift.endpoint R) • C) := by
    intro C
    obtain ⟨ht,hθ⟩ := out_coords hp i R L
    have hs := (out_copy hp i hR hR1 L).1
    have hV : node (2^p) (outIndex i).2.1=1 := last_node p
    have hZ : node (2^p) (outIndex i).2.2=1/2 := mid_node hp
    have hh := hRead (outIndex i)
    dsimp only at hh
    rw [ht,hθ,hV,hZ] at hh
    simp only [mul_zero,zero_smul,add_zero,fittedHoriz,add_sub_cancel_right] at hh
    have hh' : Y (outIndex i)=x+(r*ColdStartV13.VisitShift.endpoint R) • C := hh
    refine ⟨hh',?_⟩
    change f (r*scale p R L (outIndex i)) (Y (outIndex i))=_
    rw [hs,hh']
  exact ⟨hRead,hStart,hOut,fitted_clock_endpoint hp δ G (f r x) Q (fun i => (hStart i).2)⟩

end
end ColdStartV13.VisitFittedLocal

#print axioms ColdStartV13.VisitFittedLocal.fittedValue_at_node
#print axioms ColdStartV13.VisitFittedLocal.actual_fitted_cube_interface
