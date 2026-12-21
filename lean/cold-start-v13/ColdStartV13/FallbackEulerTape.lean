import ColdStartV13.FallbackChargedSearch
import ColdStartV13.FallbackQueryAccounting

/-!
# Coordinate realization of the actual approximate Moreau LMC trace

One residual and shallow-start controller has already been charged. This file
charges the proximal search parameters, vector subtraction and Euler updates
under a fixed tape of standard scalar Gaussian draws.
-/

namespace ColdStartV13.FallbackEulerTape

open Matrix InnerProductSpace
open ColdStartV13.VisitArithmetic ColdStartV13.VisitController ColdStartV13.VisitVectorArithmetic
open ColdStartV13.FallbackDenseUpdate ColdStartV13.FallbackDenseSearch ColdStartV13.ProxEllipsoid
open ColdStartV13.FallbackChargedSearch ColdStartV13.ApproxLMCTransfer
open ColdStartV13.FallbackQueryAccounting
open scoped RealInnerProductSpace

noncomputable section

def diagonalRun (d : ℕ) (r : ℝ) : Exec (State d) :=
  ⟨(0,r • (1 : Matrix (Fin d) (Fin d) ℝ)),List.replicate (d+d^2) .copy⟩

theorem diagonalRun_cost (d : ℕ) (r : ℝ) :
    (diagonalRun d r).tape.length = d+d^2 := by simp [diagonalRun]

def differenceRun {d : ℕ} (x y : Vec d) : Exec (Vec d) :=
  vectorize d (fun i => opSub (x i) (y i))

theorem differenceRun_value {d : ℕ} (x y : Vec d) : (differenceRun x y).value = x-y := by
  rw [differenceRun,vectorize_exact]
  rfl

theorem differenceRun_cost {d : ℕ} (x y : Vec d) : (differenceRun x y).tape.length ≤ d := by
  simpa only [differenceRun,mul_one] using vectorize_cost_le d (fun i => opSub (x i) (y i)) 1 (fun _ => le_rfl)

def proxRun {d : ℕ} (oracle : Vec d → Vec d) (T : Matrix (Fin d) (Fin d) ℝ) (σ ell : ℝ) (fuel : ℕ)
    (x : Vec d) : Exec (ℕ × Vec d) :=
  (dotRun x x).thenDo fun x2 =>
    (opSqrt x2).thenDo fun n =>
      (opAdd 1 n).thenDo fun r =>
        (opMul 2 r).thenDo fun R =>
          (diagonalRun d R).thenDo fun S =>
            (opMul ell r).thenDo fun η =>
              (centralCharged (roundedOracleRun oracle T σ x) η fuel S).thenDo fun p =>
                (differenceRun x (p.2.getD x)).thenDo fun v => Exec.pure (p.1,v)

theorem proxRun_cost {d : ℕ} (oracle : Vec d → Vec d) (T : Matrix (Fin d) (Fin d) ℝ) (σ ell : ℝ)
    (fuel : ℕ) (x : Vec d) :
    (proxRun oracle T σ ell fuel x).tape.length ≤ d^2+4*d+4+(fuel+1)*(12*d^2+11*d+13) := by
  let q := (dotRun x x).value
  let R := 2*(1+Real.sqrt q)
  let S := (diagonalRun d R).value
  let η := ell*(1+Real.sqrt q)
  let p := (centralCharged (roundedOracleRun oracle T σ x) η fuel S).value
  have h := centralCharged_cost (roundedOracleRun oracle T σ x) η fuel S
    (fun y => roundedOracleRun_cost oracle T σ x y)
  have hc : 8*d^2+7*d+13+(4*d^2+4*d)=12*d^2+11*d+13 := by ring
  rw [hc] at h
  have hd := differenceRun_cost x (p.2.getD x)
  simp only [proxRun,Exec.thenDo,opSqrt,opAdd,opMul,Exec.pure,List.append_nil,List.length_append,
    List.length_cons,List.length_nil,dotRun_cost,diagonalRun_cost]
  change 2*d + (1+(1+(1+(d+d^2+(1+
      ((centralCharged (roundedOracleRun oracle T σ x) η fuel S).tape.length+
        (differenceRun x (p.2.getD x)).tape.length)))))) ≤ _
  omega

def stepRun {d : ℕ} (h τ : ℝ) (x b z : Vec d) : Exec (Vec d) :=
  vectorize d (fun i => (opMul h (b i)).thenDo fun p =>
    (opSub (x i) p).thenDo fun q =>
      (opMul τ (z i)).thenDo fun w => opAdd q w)

theorem stepRun_value {d : ℕ} (h τ : ℝ) (x b z : Vec d) :
    (stepRun h τ x b z).value = x-h • b+τ • z := by
  simp only [stepRun,vectorize_exact,Exec.thenDo,opMul,opSub,opAdd]
  rfl

theorem stepRun_cost {d : ℕ} (h τ : ℝ) (x b z : Vec d) : (stepRun h τ x b z).tape.length ≤ 4*d := by
  unfold stepRun
  exact (vectorize_cost_le d _ 4 (fun i => by norm_num [Exec.thenDo,opMul,opSub,opAdd])).trans_eq (by ring)

def drawTape {d : ℕ} (z : Vec d) : Exec (Vec d) :=
  ⟨z,List.replicate d .gaussian⟩

theorem drawTape_cost {d : ℕ} (z : Vec d) : (drawTape z).tape.length = d := by simp [drawTape]

def pathRun {d : ℕ} (oracle : Vec d → Vec d) (T : Matrix (Fin d) (Fin d) ℝ)
    (σ ell h τ : ℝ) (fuel : ℕ) : Vec d → List (Vec d) → Exec (ℕ × Vec d)
  | x,[] => Exec.pure (0,x)
  | x,z::zs => (proxRun oracle T σ ell fuel x).thenDo fun p =>
    (drawTape z).thenDo fun w =>
      (stepRun h τ x p.2 w).thenDo fun next =>
        (pathRun oracle T σ ell h τ fuel next zs).thenDo fun r => Exec.pure (p.1+r.1,r.2)

theorem pathRun_cost {d : ℕ} (oracle : Vec d → Vec d) (T : Matrix (Fin d) (Fin d) ℝ)
    (σ ell h τ : ℝ) (fuel : ℕ) (x : Vec d) (l : List (Vec d)) :
    (pathRun oracle T σ ell h τ fuel x l).tape.length ≤ l.length*
       (d^2+9*d+4+(fuel+1)*(12*d^2+11*d+13)) := by
  induction l generalizing x with
  | nil => simp [pathRun,Exec.pure]
  | cons z zs ih =>
    simp only [pathRun,Exec.thenDo,Exec.pure,List.append_nil,List.length_append,drawTape_cost,List.length_cons]
    rw [Nat.add_mul,one_mul]
    have hp := proxRun_cost oracle T σ ell fuel x
    have hs := stepRun_cost h τ x (proxRun oracle T σ ell fuel x).value.2 (drawTape z).value
    have hr := ih (stepRun h τ x (proxRun oracle T σ ell fuel x).value.2 (drawTape z).value).value
    omega

section Actual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

local notation "Dim" => Module.finrank ℝ E
local notation "B" => stdOrthonormalBasis ℝ E

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem diagonalRun_realized (r : ℝ) :
    (diagonalRun Dim r).value = encode (Ellipsoid.start (E:=E) r) := by
  simp only [diagonalRun,encode,Ellipsoid.start,coords_zero,matrix,ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.coe_id,map_smul,LinearMap.toMatrix_id]

omit [MeasurableSpace E] [BorelSpace E] in
theorem proxRun_realized {U : E → ℝ} (hU : Differentiable ℝ U) (T : E →L[ℝ] E)
    (σ ell : ℝ) (j : ℕ) (x : E) :
    let V := fun v => U (T v)+σ*‖v‖^2/2
    (proxRun (coordinateOracle (gradient U)) (matrix T) σ ell (proximalSearchFuel E j) (coords x)).value =
      ((countedProx V ell j x).1,coords (countedProx V ell j x).2) := by
  intro V
  have hg :
      (fun y => (roundedOracleRun (coordinateOracle (gradient U)) (matrix T) σ (coords x) y).value) =
        coordinateOracle (fun v => gradient V v+(v-x)) :=
    funext (roundedOracleRun_gradient hU T σ x)
  simp only [proxRun,Exec.thenDo,Exec.pure,dotRun_exact,opSqrt,sqrt_dot_coords,opAdd,opMul,
    diagonalRun_realized,centralCharged_value,hg,centralSearchRun_realized,differenceRun_value,countedProx,coords_sub]
  congr 1
  cases (Ellipsoid.search (fun v => gradient V v+(v-x)) (ell*(1+‖x‖))
    (proximalSearchFuel E j) (Ellipsoid.start (2*(1+‖x‖)))).2 <;> rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem pathRun_realized {U : E → ℝ} (hU : Differentiable ℝ U) (T : E →L[ℝ] E)
    (σ ell h : ℝ) (j : ℕ) (x : E) (l : List E) :
    let V := fun v => U (T v)+σ*‖v‖^2/2
    (pathRun (coordinateOracle (gradient U)) (matrix T) σ ell h (Real.sqrt (2*h))
      (proximalSearchFuel E j) (coords x) (l.map coords)).value =
      ((countedLMCPath V ell h j x l).1,coords (countedLMCPath V ell h j x l).2) := by
  intro V
  induction l generalizing x with
  | nil => rfl
  | cons z zs ih =>
    simp only [pathRun,List.map_cons,Exec.thenDo,Exec.pure,proxRun_realized hU,stepRun_value,
      drawTape,← coords_smul,← coords_sub,← coords_add,countedLMCPath,V]
    rw [ih]

end Actual
end
end ColdStartV13.FallbackEulerTape
