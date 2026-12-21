import ColdStartV13.PrefixCoordinates
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Coordinate triangle bookkeeping for the Fin recursion -/
namespace ColdStartV13.TriangularCoordinates

open MeasureTheory Function Set
open ColdStartV13.PrefixCoordinates

noncomputable section

def axis {n : ℕ} (j : Fin n) : Vec n := Pi.single j (1:ℝ)

def line {n : ℕ} (x : Vec n) (j : Fin n) (t : ℝ) : Vec n := x+t • axis j

def coefficient {n : ℕ} (T : Vec n → Vec n) (x : Vec n) (i j : Fin n) : ℝ :=
  deriv (fun t => T (line x j t) i) 0

def PositiveTriangle {n : ℕ} (T : Vec n → Vec n) : Prop :=
  (∀ x i j, i < j → coefficient T x i j = 0) ∧
    (∀ x i, 0 < coefficient T x i i)

theorem init_line_cast {n : ℕ} (x : Vec (n+1)) (j : Fin n) (t : ℝ) :
    Fin.init (line x j.castSucc t) = line (Fin.init x) j t := by
  funext i
  simp [Fin.init,line,axis,Pi.single_apply,Fin.castSucc_inj]

theorem init_line_last {n : ℕ} (x : Vec (n+1)) (t : ℝ) :
    Fin.init (line x (Fin.last n) t) = Fin.init x := by
  funext i
  simp [Fin.init,line,axis,Fin.castSucc_ne_last]

theorem line_last_last {n : ℕ} (x : Vec (n+1)) (t : ℝ) :
    line x (Fin.last n) t (Fin.last n) = x (Fin.last n)+t := by
  simp [line,axis]

theorem coefficient_prefix {n : ℕ} {P : Vec n → Vec n} {T : Vec (n+1) → Vec (n+1)}
    (hP : ∀ x, Fin.init (T x) = P (Fin.init x))
    (x : Vec (n+1)) (i j : Fin n) :
    coefficient T x i.castSucc j.castSucc = coefficient P (Fin.init x) i j := by
  unfold coefficient
  congr 1
  funext t
  change Fin.init (T (line x j.castSucc t)) i = _
  rw [hP,init_line_cast]

theorem coefficient_prefix_last {n : ℕ} {P : Vec n → Vec n} {T : Vec (n+1) → Vec (n+1)}
    (hP : ∀ x, Fin.init (T x) = P (Fin.init x)) (x : Vec (n+1)) (i : Fin n) :
    coefficient T x i.castSucc (Fin.last n) = 0 := by
  unfold coefficient
  have h : (fun t => T (line x (Fin.last n) t) i.castSucc) =
      fun _ : ℝ => P (Fin.init x) i := by
    funext t
    change Fin.init (T (line x (Fin.last n) t)) i = _
    rw [hP,init_line_last]
  rw [h,deriv_const]

theorem coefficient_last_last {n : ℕ} {F : Vec n × ℝ → Vec n × ℝ}
    {T : Vec (n+1) → Vec (n+1)}
    (hF : ContDiff ℝ 1 F)
    (hT : ∀ x, T x (Fin.last n) = (F (Fin.init x,x (Fin.last n))).2) (x : Vec (n+1)) :
    coefficient T x (Fin.last n) (Fin.last n) =
      deriv (fun t => (F (Fin.init x,t)).2) (x (Fin.last n)) := by
  let φ := fun t : ℝ => (F (Fin.init x,t)).2
  have hc : ContDiff ℝ 1 φ := hF.snd.comp (contDiff_const.prodMk contDiff_id)
  have hD := (hc.differentiable_one (x (Fin.last n))).hasDerivAt.comp_of_eq (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).const_add (x (Fin.last n))) (by simp)
  have hE : (fun t => T (line x (Fin.last n) t) (Fin.last n)) =
      φ ∘ (fun t => x (Fin.last n)+t) := by
    funext t
    rw [hT,init_line_last,line_last_last]
    rfl
  unfold coefficient
  rw [hE]
  simpa only [mul_one] using hD.deriv

theorem positive_triangle_lift {n : ℕ} {P : Vec n → Vec n} {F : Vec n × ℝ → Vec n × ℝ}
    {T : Vec (n+1) → Vec (n+1)} (hP : PositiveTriangle P)
    (hF : ContDiff ℝ 1 F)
    (hPos : ∀ p : Vec n × ℝ, 0 < deriv (fun t => (F (p.1,t)).2) p.2)
    (hPrefix : ∀ x, Fin.init (T x) = P (Fin.init x))
    (hLast : ∀ x, T x (Fin.last n) = (F (Fin.init x,x (Fin.last n))).2) :
    PositiveTriangle T := by
  constructor
  · intro x i j hij
    induction i using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last j) hij).elim
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact coefficient_prefix_last hPrefix x i
      | cast j =>
        rw [coefficient_prefix hPrefix x i j]
        exact hP.1 _ _ _ (Fin.castSucc_lt_castSucc_iff.mp hij)
  · intro x i
    induction i using Fin.lastCases with
    | last =>
      rw [coefficient_last_last hF hLast]
      exact hPos (Fin.init x,x (Fin.last n))
    | cast i =>
      rw [coefficient_prefix hPrefix x i i]
      exact hP.2 _ _

theorem coefficient_eq_fderiv {n : ℕ} {T : Vec n → Vec n}
    (hT : Differentiable ℝ T) (x : Vec n) (i j : Fin n) :
    coefficient T x i j = fderiv ℝ T x (axis j) i := by
  have hLine : HasDerivAt (line x j) (axis j) 0 := by
    have hh : HasDerivAt (fun r : ℝ => r • axis j) (axis j) 0 := by
      simpa only [one_smul,id_eq] using (hasDerivAt_id (0:ℝ)).smul_const (axis j)
    change HasDerivAt (fun r : ℝ => x+r • axis j) (axis j) 0
    exact hh.const_add x
  have hD := (hT x).hasFDerivAt
  have hA := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) i).hasFDerivAt.comp x hD
  have h := hA.comp_hasDerivAt_of_eq (0:ℝ) hLine (by simp [line])
  unfold coefficient
  exact h.deriv

end
end ColdStartV13.TriangularCoordinates
