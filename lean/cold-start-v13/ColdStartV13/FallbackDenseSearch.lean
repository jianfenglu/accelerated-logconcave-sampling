import ColdStartV13.FallbackDenseUpdate
import ColdStartV13.RoundingController

/-!
# Scalar traces of the two finite ellipsoid controllers

The abstract gradient oracle is called only on reconstructed coordinate values;
the state and dense cut update are already represented as raw coordinates.
-/

namespace ColdStartV13.FallbackDenseSearch

open Matrix InnerProductSpace
open ColdStartV13.VisitArithmetic ColdStartV13.VisitController ColdStartV13.VisitVectorArithmetic
open ColdStartV13.FallbackDenseUpdate ColdStartV13.ProxEllipsoid
open scoped RealInnerProductSpace

noncomputable section

abbrev State (d : ℕ) := Vec d × Matrix (Fin d) (Fin d) ℝ

def cutRun {d : ℕ} (coef : Exec (ℝ × ℝ × ℝ)) (s : State d) (g : Vec d) : Exec (State d) :=
  coef.thenDo fun c =>
    (pullDirectionRun s.2 g).thenDo fun u =>
      rankOneRun s.1 s.2 u c.1 c.2.1 c.2.2

def centeredCut {d : ℕ} (s : State d) (g : Vec d) : Exec (State d) :=
  cutRun (centralCoeffRun d) s g

def shallowCut {d : ℕ} (s : State d) (g : Vec d) : Exec (State d) :=
  cutRun (shallowCoeffRun d) s g

theorem cutRun_cost {d b : ℕ} (coef : Exec (ℝ × ℝ × ℝ)) (s : State d) (g : Vec d)
    (hc : coef.tape.length ≤ b) : (cutRun coef s g).tape.length ≤ 8*d^2+5*d+3+b := by
  simp only [cutRun,Exec.thenDo,List.length_append]
  have h := pullDirectionRun_cost s.2 g
  have h' := rankOneRun_cost s.1 s.2 (pullDirectionRun s.2 g).value
    coef.value.1 coef.value.2.1 coef.value.2.2
  omega

theorem centeredCut_cost {d : ℕ} (s : State d) (g : Vec d) :
    (centeredCut s g).tape.length ≤ 8*d^2+5*d+11 := by
  exact cutRun_cost (centralCoeffRun d) s g (centralCoeff_cost d)

theorem shallowCut_cost {d : ℕ} (s : State d) (g : Vec d) :
    (shallowCut s g).tape.length ≤ 8*d^2+5*d+16 := by
  exact cutRun_cost (shallowCoeffRun d) s g (shallowCoeff_cost d)

def residualRun {d : ℕ} (η : ℝ) (g : Vec d) : Exec Bool :=
  (dotRun g g).thenDo fun s =>
    (opSqrt s).thenDo fun t => ⟨decide (t ≤ η),[.compare]⟩

theorem residualRun_cost {d : ℕ} (η : ℝ) (g : Vec d) :
    (residualRun η g).tape.length = 2*d+2 := by
  simp [residualRun,Exec.thenDo,opSqrt,dotRun_cost]

abbrev SearchResult (d : ℕ) := ℕ × Option (Vec d)

def centralSearchRun {d : ℕ} (oracle : Vec d → Vec d) (η : ℝ) :
    ℕ → State d → Exec (SearchResult d)
  | 0,s =>
    let g := oracle s.1
    (residualRun η g).thenDo fun done => Exec.pure (1,if done then some s.1 else none)
  | n+1,s =>
    let g := oracle s.1
    (residualRun η g).thenDo fun done =>
      if done then Exec.pure (1,some s.1)
      else (centeredCut s g).thenDo fun next =>
        (centralSearchRun oracle η n next).thenDo fun t =>
          Exec.pure (t.1+1,t.2)

theorem centralSearchRun_cost {d : ℕ} (oracle : Vec d → Vec d) (η : ℝ) (n : ℕ) (s : State d) :
    (centralSearchRun oracle η n s).tape.length ≤ (n+1)*(8*d^2+7*d+13) := by
  induction n generalizing s with
  | zero =>
    simp only [centralSearchRun,Exec.thenDo,Exec.pure,List.append_nil,residualRun_cost,zero_add,one_mul]
    omega
  | succ n ih =>
    simp only [centralSearchRun,Exec.thenDo,List.length_append,residualRun_cost]
    cases h : (residualRun η (oracle s.1)).value
    · simp only [Bool.false_eq_true,ite_false,Exec.pure,List.append_nil,List.length_append]
      have hc := centeredCut_cost s (oracle s.1)
      have hn := ih (centeredCut s (oracle s.1)).value
      rw [show n+1+1 = (n+1)+1 from rfl,Nat.add_mul,one_mul]
      omega
    · simp only [ite_true,Exec.pure,List.length_nil,add_zero]
      calc
        2*d+2 ≤ 8*d^2+7*d+13 := by omega
        _ ≤ (n+1+1)*(8*d^2+7*d+13) := by
          exact Nat.le_mul_of_pos_left _ (by omega)

section Actual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

local notation "Dim" => Module.finrank ℝ E
local notation "B" => stdOrthonormalBasis ℝ E

def fromCoords (x : Vec Dim) : E := (B).repr.symm (WithLp.toLp 2 x)

omit [CompleteSpace E] in
theorem fromCoords_coords (x : E) : fromCoords (coords x) = x := by
  unfold fromCoords coords
  rw [WithLp.toLp_ofLp,(B).repr.symm_apply_apply]

def coordinateOracle (g : E → E) (c : Vec Dim) : Vec Dim := coords (g (fromCoords c))

omit [CompleteSpace E] in
theorem coordinateOracle_realized (g : E → E) (x : E) :
    coordinateOracle g (coords x) = coords (g x) := by
  simp only [coordinateOracle,fromCoords_coords]

omit [CompleteSpace E] in
theorem residualRun_realized (η : ℝ) (g : E) :
    (residualRun η (coords g)).value = decide (‖g‖ ≤ η) := by
  simp only [residualRun,Exec.thenDo,dotRun_exact,opSqrt,sqrt_dot_coords]

theorem centeredCut_realized (S : Ellipsoid E) (g : E) :
    (centeredCut (encode S) (coords g)).value = encode (S.step g) :=
  centralRun_value S g

theorem shallowCut_realized (S : Ellipsoid E) (g : E) :
    (shallowCut (encode S) (coords g)).value = encode (RoundingShallowCut.shallowStep S g) :=
  shallowRun_value S g

theorem centralSearchRun_realized (g : E → E) (η : ℝ) (n : ℕ) (S : Ellipsoid E) :
    (centralSearchRun (coordinateOracle g) η n (encode S)).value =
      ((S.search g η n).1,(S.search g η n).2.map coords) := by
  induction n generalizing S with
  | zero =>
    by_cases hg : ‖g S.center‖ ≤ η
    · simp [centralSearchRun,Ellipsoid.search,Exec.thenDo,Exec.pure,encode,
        coordinateOracle_realized,residualRun_realized,hg]
    · simp [centralSearchRun,Ellipsoid.search,Exec.thenDo,Exec.pure,encode,
        coordinateOracle_realized,residualRun_realized,hg]
  | succ n ih =>
    by_cases hg : ‖g S.center‖ ≤ η
    · simp [centralSearchRun,Ellipsoid.search,Exec.thenDo,Exec.pure,encode,
        coordinateOracle_realized,residualRun_realized,hg]
    · have he : (coordinateOracle g) (encode S).1 = coords (g S.center) :=
        coordinateOracle_realized g S.center
      simp only [centralSearchRun,he,residualRun_realized,decide_eq_false hg,Bool.false_eq_true,
        ite_false,Exec.thenDo,Exec.pure,centeredCut_realized,Ellipsoid.search,ite_eq_right hg]
      rw [ih]

end Actual

section Shallow

open ColdStartV13.RoundingMidpoints ColdStartV13.RoundingController

/-- The midpoint uses one column, not a dense matrix-vector product. -/
def midpointRun {d : ℕ} (s : State d) (i : Fin d) (sign : Bool) : Exec (Vec d) :=
  (opMul 8 d).thenDo fun a =>
    (opDiv (if sign then 1 else -1) a).thenDo fun b =>
      vectorize d (fun j => (opMul b (s.2 j i)).thenDo fun v =>
        (opAdd (s.1 j) v).thenDo fun w => opMul (1/2) w)

theorem midpointRun_cost {d : ℕ} (s : State d) (i : Fin d) (sign : Bool) :
    (midpointRun s i sign).tape.length ≤ 3*d+2 := by
  have hh := vectorize_cost_le d
    (fun j => (opMul ((if sign then 1 else (-1:ℝ))/(8*d)) (s.2 j i)).thenDo fun v =>
      (opAdd (s.1 j) v).thenDo fun w => opMul (1/2) w) 3
    (fun j => by norm_num [opMul,opAdd,Exec.thenDo])
  simp only [midpointRun,Exec.thenDo,opMul,opDiv,List.length_append,List.length_cons,List.length_nil]
  change 1+(1+(vectorize d
    (fun j => (opMul ((if sign then 1 else (-1:ℝ))/(8*d)) (s.2 j i)).thenDo fun v =>
      (opAdd (s.1 j) v).thenDo fun w => opMul (1/2) w)).tape.length) ≤ _
  omega

def midpointTestRun {d : ℕ} (oracle : Vec d → Vec d) (s : State d) (addr : Fin d × Bool) :
    Exec (Vec d × Bool) :=
  (midpointRun s addr.1 addr.2).thenDo fun c =>
    let g := oracle c
    (dotRun g c).thenDo fun q => ⟨(g,decide (4 < q)),[.compare]⟩

theorem midpointTestRun_cost {d : ℕ} (oracle : Vec d → Vec d) (s : State d) (addr : Fin d × Bool) :
    (midpointTestRun oracle s addr).tape.length ≤ 5*d+3 := by
  have h := midpointRun_cost s addr.1 addr.2
  simp only [midpointTestRun,Exec.thenDo,List.length_append,dotRun_cost,List.length_cons,List.length_nil]
  omega

def batchRun {d : ℕ} (oracle : Vec d → Vec d) (s : State d) :
    List (Fin d × Bool) → Exec (Option (Vec d))
  | [] => Exec.pure none
  | a::as => (midpointTestRun oracle s a).thenDo fun t =>
      (batchRun oracle s as).thenDo fun r =>
        Exec.pure (if t.2 then some t.1 else r)

theorem batchRun_cost {d : ℕ} (oracle : Vec d → Vec d) (s : State d) (a : List (Fin d × Bool)) :
    (batchRun oracle s a).tape.length ≤ a.length*(5*d+3) := by
  induction a with
  | nil => simp [batchRun,Exec.pure]
  | cons a as ih =>
    simp only [batchRun,Exec.thenDo,Exec.pure,List.append_nil,List.length_append,List.length_cons,Nat.add_mul,one_mul]
    have h := midpointTestRun_cost oracle s a
    omega

def shallowSearchRun {d : ℕ} (oracle : Vec d → Vec d) :
    ℕ → State d → Exec (ℕ × Option (State d))
  | 0,_ => Exec.pure (0,none)
  | n+1,s => (batchRun oracle s (requestOrder d)).thenDo fun high =>
    match high with
    | none => Exec.pure (2*d,some s)
    | some g => (shallowCut s g).thenDo fun next =>
      (shallowSearchRun oracle n next).thenDo fun r => Exec.pure (2*d+r.1,r.2)

theorem shallowSearchRun_cost {d : ℕ} (oracle : Vec d → Vec d) (n : ℕ) (s : State d) :
    (shallowSearchRun oracle n s).tape.length ≤ n*(18*d^2+11*d+16) := by
  induction n generalizing s with
  | zero => simp [shallowSearchRun,Exec.pure]
  | succ n ih =>
    have hb := batchRun_cost oracle s (requestOrder d)
    rw [requestOrder_length] at hb
    have hp : 2*d*(5*d+3)=10*d^2+6*d := by ring
    rw [hp] at hb
    cases h : (batchRun oracle s (requestOrder d)).value with
    | none =>
      simp only [shallowSearchRun,Exec.thenDo,h,Exec.pure,List.append_nil,Nat.add_mul,one_mul]
      omega
    | some g =>
      simp only [shallowSearchRun,Exec.thenDo,h,Exec.pure,List.append_nil,List.length_append,Nat.add_mul,one_mul]
      have hc := shallowCut_cost s g
      have hr := ih (shallowCut s g).value
      omega

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

local notation "Dim" => Module.finrank ℝ E
local notation "B" => stdOrthonormalBasis ℝ E

omit [CompleteSpace E] in
theorem matrix_column_basis (Q : E →L[ℝ] E) (i j : Fin Dim) :
    matrix Q j i = coords (Q ((B) i)) j := by
  simp only [matrix,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,ContinuousLinearMap.coe_coe,coords_toBasis]

omit [CompleteSpace E] in
theorem midpointRun_realized (S : Ellipsoid E) (i : Fin Dim) (sign : Bool) :
    (midpointRun (encode S) i sign).value = coords (midpoint S i sign) := by
  funext j
  simp only [midpointRun,Exec.thenDo,opMul,opDiv,vectorize_exact,opAdd,encode,matrix_column_basis]
  cases sign <;>
    simp [RoundingMidpoints.midpoint,basisVector,vertexScale,coords,map_add,map_smul,map_neg] <;> ring

omit [CompleteSpace E] in
theorem dotRun_coords (x y : E) : (dotRun (coords x) (coords y)).value = inner ℝ x y := by
  rw [dotRun_exact,← (B).repr.inner_map_map x y]
  simp only [coords,dotProduct,PiLp.inner_apply,RCLike.inner_apply',RCLike.conj_to_real]

omit [CompleteSpace E] in
theorem midpointTest_realized (g : E → E) (S : Ellipsoid E) (a : Fin Dim × Bool) :
    (midpointTestRun (coordinateOracle g) (encode S) a).value =
      (coords (g (midpoint S a.1 a.2)),decide (4 < inner ℝ (g (midpoint S a.1 a.2)) (midpoint S a.1 a.2))) := by
  simp only [midpointTestRun,Exec.thenDo,midpointRun_realized,coordinateOracle_realized,dotRun_coords]

omit [CompleteSpace E] in
theorem batchRun_realized (g : E → E) (S : Ellipsoid E) (a : List (Fin Dim × Bool)) :
    (batchRun (coordinateOracle g) (encode S) a).value =
      (firstHigh S (a.map (fun i => (i,g (midpoint S i.1 i.2))))).map (fun r => coords r.2) := by
  induction a with
  | nil => rfl
  | cons a as ih =>
    by_cases h : (4:ℝ) < inner ℝ (g (midpoint S a.1 a.2)) (midpoint S a.1 a.2)
    · simp [batchRun,Exec.thenDo,Exec.pure,midpointTest_realized,firstHigh,h]
    · simp [batchRun,Exec.thenDo,Exec.pure,midpointTest_realized,firstHigh,h,ih]

theorem shallowSearchRun_realized (g : E → E) (n : ℕ) (S : Ellipsoid E) :
    (shallowSearchRun (coordinateOracle g) n (encode S)).value =
      ((search g n S).1,(search g n S).2.map encode) := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    have hb : (batchRun (coordinateOracle g) (encode S) (requestOrder Dim)).value =
        (firstHigh S (queryBatch g S)).map (fun r => coords r.2) := batchRun_realized _ _ _
    cases h : firstHigh S (queryBatch g S) with
    | none =>
      simp only [shallowSearchRun,Exec.thenDo,Exec.pure,hb,h,Option.map_none,search]
      simp only [queryBatch,List.length_map,requestOrder_length,Option.map_some]
    | some r =>
      simp only [shallowSearchRun,Exec.thenDo,hb,h,Option.map_some,shallowCut_realized,ih,Exec.pure,search]
      simp only [queryBatch,List.length_map,requestOrder_length]

end Shallow

end
end ColdStartV13.FallbackDenseSearch
