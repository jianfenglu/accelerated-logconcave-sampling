import ColdStartV13.VisitVectorArithmetic
import ColdStartV13.RoundingShallowCut

/-!
# One charged rank-one ellipsoid update in matrix coordinates

The dense update shares the two matrix-vector products and the norm.
It is compatible with both the central and shallow scale choices.
-/

namespace ColdStartV13.FallbackDenseUpdate

open Set InnerProductSpace Metric Matrix Finset
open ColdStartV13.VisitController ColdStartV13.VisitArithmetic ColdStartV13.VisitVectorArithmetic
open ColdStartV13.VisitDenseArithmetic ColdStartV13.ProxEllipsoid
open scoped RealInnerProductSpace BigOperators

noncomputable section

def dotPairsRun : List (ℝ×ℝ) → Exec ℝ
  | [] => Exec.pure 0
  | x::xs => (opMul x.1 x.2).thenDo fun a =>
    (dotPairsRun xs).thenDo fun b => opAdd a b

theorem dotPairs_exact (xs : List (ℝ×ℝ)) :
    (dotPairsRun xs).value = (xs.map (fun p => p.1*p.2)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [dotPairsRun,Exec.thenDo,opMul,opAdd,ih]

theorem dotPairs_cost (xs : List (ℝ×ℝ)) : (dotPairsRun xs).tape.length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [dotPairsRun,Exec.thenDo,opMul,opAdd,List.length_append,List.length_cons,List.length_nil,ih]
    omega

def dotRun {d : ℕ} (x y : Vec d) : Exec ℝ :=
  dotPairsRun (List.ofFn (fun i => (x i,y i)))

theorem dotRun_exact {d : ℕ} (x y : Vec d) : (dotRun x y).value = x ⬝ᵥ y := by
  rw [dotRun,dotPairs_exact,List.map_ofFn,List.sum_ofFn]
  rfl

theorem dotRun_cost {d : ℕ} (x y : Vec d) : (dotRun x y).tape.length = 2*d := by
  rw [dotRun,dotPairs_cost,List.length_ofFn]

def matVecRun {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (v : Vec d) : Exec (Vec d) :=
  vectorize d (fun i => dotRun (Q i) v)

theorem matVecRun_exact {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (v : Vec d) :
    (matVecRun Q v).value = Q *ᵥ v := by
  rw [matVecRun,vectorize_exact]
  funext i
  exact dotRun_exact (Q i) v

theorem matVecRun_cost {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (v : Vec d) :
    (matVecRun Q v).tape.length ≤ 2*d^2 := by
  unfold matVecRun
  exact (vectorize_cost_le d _ (2*d) (fun i => (dotRun_cost (Q i) v).le)).trans_eq (by ring)

def matrixize (d : ℕ) (cell : Fin d → Fin d → Exec ℝ) : Exec (Matrix (Fin d) (Fin d) ℝ) :=
  (tabulate (fun i => if h : i < d then vectorize d (cell ⟨i,h⟩) else Exec.pure 0) d).thenDo fun arr =>
    Exec.pure (fun i j => (arr[(i : ℕ)]?.getD 0) j)

theorem matrixize_exact (d : ℕ) (cell : Fin d → Fin d → Exec ℝ) :
    (matrixize d cell).value = fun i j => (cell i j).value := by
  funext i j
  simp only [matrixize,Exec.thenDo,Exec.pure]
  rw [tabulate_get? _ (i : ℕ),ite_eq_left i.isLt,Option.getD_some,dite_eq_left i.isLt,vectorize_exact]

theorem matrixize_cost_le (d : ℕ) (cell : Fin d → Fin d → Exec ℝ) (b : ℕ)
    (h : ∀ i j, (cell i j).tape.length ≤ b) : (matrixize d cell).tape.length ≤ d*(d*b) := by
  simp only [matrixize,Exec.thenDo,Exec.pure,List.append_nil]
  apply tabulate_cost_le
  intro i hi
  rw [dite_eq_left hi]
  exact vectorize_cost_le d _ b (h ⟨i,hi⟩)

def pullDirectionRun {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (g : Vec d) : Exec (Vec d) :=
  (matVecRun Qᵀ g).thenDo fun p =>
    (dotRun p p).thenDo fun p2 =>
      (opSqrt p2).thenDo fun q =>
        (opDiv 1 q).thenDo fun inv =>
          vectorize d (fun i => opMul inv (p i))

theorem pullDirectionRun_exact {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (g : Vec d) :
    let p := Qᵀ *ᵥ g
    (pullDirectionRun Q g).value = (Real.sqrt (p ⬝ᵥ p))⁻¹ • p := by
  intro p
  simp only [pullDirectionRun,Exec.thenDo,matVecRun_exact,dotRun_exact,opSqrt,opDiv,vectorize_exact,opMul,
    one_div,p]
  rfl

theorem pullDirectionRun_cost {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (g : Vec d) :
    (pullDirectionRun Q g).tape.length ≤ 2*d^2+3*d+2 := by
  have h := matVecRun_cost Qᵀ g
  have h' := vectorize_cost_le d (fun i => opMul
    (1/Real.sqrt ((dotRun (matVecRun Qᵀ g).value (matVecRun Qᵀ g).value).value))
    ((matVecRun Qᵀ g).value i)) 1
    (fun i => by norm_num [opMul])
  simp only [pullDirectionRun,Exec.thenDo,opSqrt,opDiv,List.length_append,List.length_cons,List.length_nil,dotRun_cost]
  omega

def rankOneRun {d : ℕ} (c : Vec d) (Q : Matrix (Fin d) (Fin d) ℝ) (u : Vec d)
    (β a b : ℝ) : Exec (Vec d × Matrix (Fin d) (Fin d) ℝ) :=
  (matVecRun Q u).thenDo fun v =>
    (vectorize d (fun i => (opMul β (v i)).thenDo fun w => opSub (c i) w)).thenDo fun center =>
      (opSub b a).thenDo fun h =>
        (matrixize d (fun i j =>
          (opMul a (Q i j)).thenDo fun q =>
            (opMul (v i) (u j)).thenDo fun p =>
              (opMul h p).thenDo fun hp => opAdd q hp)).thenDo fun shape =>
                Exec.pure ⟨center,shape⟩

theorem rankOneRun_exact {d : ℕ} (c : Vec d) (Q : Matrix (Fin d) (Fin d) ℝ) (u : Vec d)
    (β a b : ℝ) :
    let v := Q *ᵥ u
    (rankOneRun c Q u β a b).value = (c-β • v,a • Q+(b-a) • Matrix.vecMulVec v u) := by
  intro v
  simp only [rankOneRun,Exec.thenDo,Exec.pure,matVecRun_exact,vectorize_exact,matrixize_exact,opMul,opSub,opAdd,v]
  rfl

theorem rankOneRun_cost {d : ℕ} (c : Vec d) (Q : Matrix (Fin d) (Fin d) ℝ) (u : Vec d)
    (β a b : ℝ) :
    (rankOneRun c Q u β a b).tape.length ≤ 6*d^2+2*d+1 := by
  let v := (matVecRun Q u).value
  have hQ := matVecRun_cost Q u
  have hc := vectorize_cost_le d (fun i => (opMul β (v i)).thenDo fun w => opSub (c i) w)
    2 (fun i => by norm_num [opMul,opSub,Exec.thenDo])
  have hM := matrixize_cost_le d (fun i j =>
    (opMul a (Q i j)).thenDo fun q =>
      (opMul (v i) (u j)).thenDo fun p =>
        (opMul (b-a) p).thenDo fun hp => opAdd q hp) 4
    (fun i j => by norm_num [opMul,opAdd,Exec.thenDo])
  have hm : d*(d*4) = 4*d^2 := by ring
  rw [hm] at hM
  simp only [rankOneRun,Exec.thenDo,Exec.pure,opSub,List.length_append,List.length_cons,List.length_nil]
  change (matVecRun Q u).tape.length +
    ((vectorize d (fun i => (opMul β (v i)).thenDo fun w => opSub (c i) w)).tape.length+
      (1+((matrixize d (fun i j =>
      (opMul a (Q i j)).thenDo fun q =>
        (opMul (v i) (u j)).thenDo fun p =>
          (opMul (b-a) p).thenDo fun hp => opAdd q hp)).tape.length+0))) ≤ _
  omega


section Actual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

local notation "Dim" => Module.finrank ℝ E
local notation "B" => stdOrthonormalBasis ℝ E

def coords (x : E) : Vec Dim := ((B).repr x).ofLp

def matrix (A : E →L[ℝ] E) : Matrix (Fin Dim) (Fin Dim) ℝ :=
  LinearMap.toMatrix (B).toBasis (B).toBasis (A : E →ₗ[ℝ] E)

def encode (S : Ellipsoid E) : Vec Dim × Matrix (Fin Dim) (Fin Dim) ℝ :=
  ⟨coords S.center,matrix S.factor⟩

omit [CompleteSpace E] in
theorem coords_toBasis (x : E) : ⇑((B).toBasis.repr x) = coords x :=
  funext ((B).coe_toBasis_repr_apply x)

omit [CompleteSpace E] in
theorem mulVec_coords (A : E →L[ℝ] E) (x : E) :
    matrix A *ᵥ coords x = coords (A x) := by
  rw [← coords_toBasis x, ← coords_toBasis (A x)]
  exact LinearMap.toMatrix_mulVec_repr (B).toBasis (B).toBasis (A : E →ₗ[ℝ] E) x

theorem matrix_adjoint (A : E →L[ℝ] E) : matrix A.adjoint = (matrix A)ᵀ := by
  rw [matrix,← ContinuousLinearMap.adjoint_toLinearMap,LinearMap.toMatrix_adjoint B B]
  rfl

omit [CompleteSpace E] in
theorem sqrt_dot_coords (x : E) : Real.sqrt (coords x ⬝ᵥ coords x) = ‖x‖ := by
  have h := EuclideanSpace.real_norm_sq_eq ((B).repr x)
  rw [(B).repr.norm_map] at h
  have h' : ‖x‖^2 = coords x ⬝ᵥ coords x := by
    simpa only [coords,dotProduct,pow_two] using h
  rw [← h',Real.sqrt_sq (norm_nonneg x)]

theorem direction_value (S : Ellipsoid E) (g : E) :
    (pullDirectionRun (matrix S.factor) (coords g)).value = coords (S.direction g) := by
  rw [pullDirectionRun_exact, ← matrix_adjoint, mulVec_coords, sqrt_dot_coords]
  unfold Ellipsoid.direction coords
  rw [map_smul]
  rfl

omit [CompleteSpace E] in
theorem matrix_comp_axial (A : E →L[ℝ] E) (u : E) (a b : ℝ) :
    matrix (A.comp (axialMap u a b)) =
      a • matrix A+(b-a) • vecMulVec (matrix A *ᵥ coords u) (coords u) := by
  have hm : matrix (axialMap u a b) = a • (1 : Matrix (Fin Dim) (Fin Dim) ℝ) +
      (b-a) • vecMulVec (coords u) (coords u) := by
    simp only [matrix,axialMap,ContinuousLinearMap.toLinearMap_add,ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.coe_id,map_add,map_smul,LinearMap.toMatrix_id,
      InnerProductSpace.toMatrix_rankOne,star_trivial,coords_toBasis]
    rfl
  change LinearMap.toMatrix (B).toBasis (B).toBasis
    ((A : E →ₗ[ℝ] E).comp (axialMap u a b : E →ₗ[ℝ] E)) = _
  rw [LinearMap.toMatrix_comp (B).toBasis (B).toBasis (B).toBasis]
  change matrix A * matrix (axialMap u a b) = _
  rw [hm,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_one,Matrix.mul_vecMulVec]

/-- All dimension-independent coefficients are provided once; the vector and matrix
arithmetic agrees with the same continuous linear ellipsoid update in the manuscript. -/
def updateRun (S : Ellipsoid E) (g : E) (β a b : ℝ) :
    Exec (Vec Dim × Matrix (Fin Dim) (Fin Dim) ℝ) :=
  (pullDirectionRun (matrix S.factor) (coords g)).thenDo fun u =>
    rankOneRun (coords S.center) (matrix S.factor) u β a b

theorem updateRun_value (S : Ellipsoid E) (g : E) (β a b : ℝ) :
    (updateRun S g β a b).value = encode
      ⟨S.center-β • S.factor (S.direction g),S.factor.comp (axialMap (S.direction g) a b)⟩ := by
  simp only [updateRun,Exec.thenDo,direction_value,rankOneRun_exact,encode,matrix_comp_axial]
  rw [mulVec_coords]
  congr 1
  unfold coords
  rw [map_sub,map_smul]
  rfl

omit [CompleteSpace E] in
theorem updateRun_cost (S : Ellipsoid E) (g : E) (β a b : ℝ) :
    (updateRun S g β a b).tape.length ≤ 8*Dim^2+5*Dim+3 := by
  simp only [updateRun,Exec.thenDo,List.length_append]
  have h := pullDirectionRun_cost (matrix S.factor) (coords g)
  have h' := rankOneRun_cost (coords S.center) (matrix S.factor)
    (pullDirectionRun (matrix S.factor) (coords g)).value β a b
  omega

theorem updateRun_central (S : Ellipsoid E) (g : E) :
    (updateRun S g (centralShift Dim) (cutAlpha Dim) (centralBeta Dim)).value =
      encode (S.step g) := updateRun_value _ _ _ _ _

theorem updateRun_shallow (S : Ellipsoid E) (g : E) :
    (updateRun S g (RoundingShallowCut.centerShift Dim) (RoundingShallowCut.lateralScale Dim)
      (RoundingShallowCut.axialScale Dim)).value =
      encode (RoundingShallowCut.shallowStep S g) := updateRun_value _ _ _ _ _


/-- Share the dimension-only denominator and charge the comparison for d=1. -/
def centralCoeffRun (d : ℝ) : Exec (ℝ × ℝ × ℝ) :=
  (opAdd d 1).thenDo fun p =>
    (opDiv 1 p).thenDo fun β =>
      (opDiv d p).thenDo fun b =>
        (⟨decide (d=1),[.compare]⟩ : Exec Bool).thenDo fun one =>
          (if one then Exec.pure 1 else
            (opMul d d).thenDo fun q =>
              (opSub q 1).thenDo fun k =>
                (opSqrt k).thenDo fun v => opDiv d v).thenDo fun a =>
                  Exec.pure (β,a,b)

theorem centralCoeff_value (d : ℝ) :
    (centralCoeffRun d).value = (centralShift d,cutAlpha d,centralBeta d) := by
  by_cases h : d=1 <;> simp [centralCoeffRun,centralShift,cutAlpha,centralBeta,centralAlpha,
    Exec.thenDo,Exec.pure,opAdd,opDiv,opSqrt,opMul,opSub,h,one_div,pow_two]

theorem centralCoeff_cost (d : ℝ) : (centralCoeffRun d).tape.length ≤ 8 := by
  by_cases h : d=1 <;> simp [centralCoeffRun,Exec.thenDo,Exec.pure,opAdd,opDiv,opSqrt,opMul,opSub,h]

/-- Evaluate the fixed shallow coefficients with one shared denominator. -/
def shallowCoeffRun (d : ℝ) : Exec (ℝ × ℝ × ℝ) :=
  (opAdd d 1).thenDo fun p =>
    (opMul 4 p).thenDo fun p4 =>
      (opDiv 3 p4).thenDo fun β =>
        (opMul 4 d).thenDo fun d4 =>
          (opAdd d4 1).thenDo fun d4p =>
            (opDiv d4p p4).thenDo fun b =>
              (⟨decide (d=1),[.compare]⟩ : Exec Bool).thenDo fun one =>
                (if one then Exec.pure 1 else
                  (opMul d d).thenDo fun q =>
                    (opSub q 1).thenDo fun k =>
                      (opMul 16 k).thenDo fun kp =>
                        (opDiv 15 kp).thenDo fun j =>
                          (opAdd 1 j).thenDo opSqrt).thenDo fun a => Exec.pure (β,a,b)

theorem shallowCoeff_value (d : ℝ) :
    (shallowCoeffRun d).value = (RoundingShallowCut.centerShift d,
      RoundingShallowCut.lateralScale d,RoundingShallowCut.axialScale d) := by
  by_cases h : d=1 <;> simp [shallowCoeffRun,RoundingShallowCut.centerShift,
    RoundingShallowCut.lateralScale,RoundingShallowCut.axialScale,
    Exec.thenDo,Exec.pure,opAdd,opDiv,opSqrt,opMul,opSub,h,pow_two]

theorem shallowCoeff_cost (d : ℝ) : (shallowCoeffRun d).tape.length ≤ 13 := by
  by_cases h : d=1 <;> simp [shallowCoeffRun,Exec.thenDo,Exec.pure,opAdd,opDiv,opSqrt,opMul,opSub,h]

def centralRun (S : Ellipsoid E) (g : E) : Exec (Vec Dim × Matrix (Fin Dim) (Fin Dim) ℝ) :=
  (centralCoeffRun Dim).thenDo (fun c => updateRun S g c.1 c.2.1 c.2.2)

def shallowRun (S : Ellipsoid E) (g : E) : Exec (Vec Dim × Matrix (Fin Dim) (Fin Dim) ℝ) :=
  (shallowCoeffRun Dim).thenDo (fun c => updateRun S g c.1 c.2.1 c.2.2)

theorem centralRun_value (S : Ellipsoid E) (g : E) :
    (centralRun S g).value = encode (S.step g) := by
  simp only [centralRun,Exec.thenDo,centralCoeff_value,updateRun_central]

theorem shallowRun_value (S : Ellipsoid E) (g : E) :
    (shallowRun S g).value = encode (RoundingShallowCut.shallowStep S g) := by
  simp only [shallowRun,Exec.thenDo,shallowCoeff_value,updateRun_shallow]

omit [CompleteSpace E] in
theorem centralRun_cost (S : Ellipsoid E) (g : E) :
    (centralRun S g).tape.length ≤ 8*Dim^2+5*Dim+11 := by
  simp only [centralRun,Exec.thenDo,List.length_append]
  have h := centralCoeff_cost (Dim : ℝ)
  have h' := updateRun_cost S g (centralCoeffRun Dim).value.1
    (centralCoeffRun Dim).value.2.1 (centralCoeffRun Dim).value.2.2
  omega

omit [CompleteSpace E] in
theorem shallowRun_cost (S : Ellipsoid E) (g : E) :
    (shallowRun S g).tape.length ≤ 8*Dim^2+5*Dim+16 := by
  simp only [shallowRun,Exec.thenDo,List.length_append]
  have h := shallowCoeff_cost (Dim : ℝ)
  have h' := updateRun_cost S g (shallowCoeffRun Dim).value.1
    (shallowCoeffRun Dim).value.2.1 (shallowCoeffRun Dim).value.2.2
  omega


end Actual

end
end ColdStartV13.FallbackDenseUpdate
