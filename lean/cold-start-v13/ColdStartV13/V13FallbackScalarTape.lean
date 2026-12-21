import ColdStartV13.FallbackEulerTape
import ColdStartV13.V13LargeConditionFallback

/-!
# Entire scalar tape of the checked large-condition fallback

Every operation after receiving a raw gradient is in a scalar tape. The same
input Gaussian coordinate tape gives the original (E)-valued program and
query count; no logarithm or abstract real ceiling is executed.
-/

namespace ColdStartV13.V13FallbackScalarTape

open Matrix InnerProductSpace
open ColdStartV13.VisitArithmetic ColdStartV13.VisitController ColdStartV13.VisitVectorArithmetic
open ColdStartV13.FallbackDenseUpdate ColdStartV13.FallbackDenseSearch ColdStartV13.ProxEllipsoid
open ColdStartV13.FallbackChargedSearch ColdStartV13.ApproxLMCTransfer
open ColdStartV13.FallbackEulerTape ColdStartV13.FallbackQueryAccounting
open ColdStartV13.RoundingController ColdStartV13.RoundingCapExecution ColdStartV13.RoundingMidpoints
open ColdStartV13.FallbackScheduleExecution ColdStartV13.V13RoundingCertificates
open ColdStartV13.V13LargeConditionFallback
open scoped RealInnerProductSpace

noncomputable section

def maxRun (x y : ℝ) : Exec ℝ := ⟨max x y,[.compare]⟩

def fuelRun (d j : ℕ) : Exec ℕ := ⟨2*(d+1)*d*(j+1),[.add,.mul,.mul,.add,.mul]⟩

def shapeRun {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    Exec (Matrix (Fin d) (Fin d) ℝ) :=
  matrixize d (fun i j => opMul c (Q i j))

theorem shapeRun_value {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    (shapeRun Q c).value = c • Q := by
  rw [shapeRun,matrixize_exact]
  rfl

theorem shapeRun_cost {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    (shapeRun Q c).tape.length ≤ d^2 := by
  unfold shapeRun
  exact (matrixize_cost_le d _ 1 (fun _ _ => le_rfl)).trans_eq (by ring)

structure Scalars where
  δ : ℝ
  s : ℝ
  σ : ℝ
  τ : ℝ
  p : Params
  cap : ℕ
  fuel : ℕ

def scalarsRun (d : ℕ) (κ ε : ℝ) : Exec Scalars :=
  (opDiv ε 32).thenDo fun δ =>
    (opDiv 1 ε).thenDo fun e =>
      (maxRun d e).thenDo fun a =>
        (maxRun a 16).thenDo fun u =>
          (paramsRun d κ δ u).thenDo fun p =>
            (roundLimitRun d κ).thenDo fun n =>
              (opMul d κ).thenDo fun q =>
                (opSqrt q).thenDo fun s =>
                  (radiusRun d δ).thenDo fun R =>
                    (opMul R R).thenDo fun R2 =>
                      (opDiv δ R2).thenDo fun σ =>
                        (opMul 2 p.h).thenDo fun h2 =>
                          (opSqrt h2).thenDo fun τ =>
                            (fuelRun d p.cuts).thenDo fun f =>
                              Exec.pure ⟨δ,s,σ,τ,p,n,f⟩

/-- Retain the definitions used by the exact same already-checked fallback law. -/
theorem scalarsRun_value (d : ℕ) (κ ε : ℝ) :
    let δ := ε/32
    let p := (paramsRun d κ δ (fallbackPrecision d ε)).value
    (scalarsRun d κ ε).value =
      ⟨δ,Real.sqrt (d*κ),δ/(fallbackR d δ)^2,Real.sqrt (2*p.h),p,
        (roundLimitRun d κ).value,2*(d+1)*d*(p.cuts+1)⟩ := by
  simp only [scalarsRun,Exec.thenDo,Exec.pure,opMul,opDiv,opSqrt,maxRun,fuelRun,
    fallbackPrecision,one_div,radiusRun_exact,pow_two]

def roundingRun {d : ℕ} (g : Vec d → Vec d) (s : ℝ) (n : ℕ) :
    Exec (ℕ × Option (State d)) :=
  (opDiv s d).thenDo fun b =>
    (diagonalRun d 2).thenDo fun S =>
      shallowCharged (normalizedRun g s b) n S

theorem roundingRun_cost {d : ℕ} (g : Vec d → Vec d) (s : ℝ) (n : ℕ) :
    (roundingRun g s n).tape.length ≤ d+d^2+1+n*(22*d^2+11*d+16) := by
  have h := shallowCharged_cost (normalizedRun g s (s/d)) n (diagonalRun d 2).value
    (fun y => normalizedRun_cost g s (s/d) y)
  have hp : 18*d^2+11*d+16+2*d*(2*d)=22*d^2+11*d+16 := by ring
  rw [hp] at h
  simp only [roundingRun,Exec.thenDo,opDiv,List.length_append,List.length_cons,List.length_nil,diagonalRun_cost]
  omega

def roundedShapeRun {d : ℕ} (S : State d) (δ s : ℝ) : Exec (Matrix (Fin d) (Fin d) ℝ) :=
  (opDiv d δ).thenDo fun r =>
    (opDiv s r).thenDo fun c =>
      (opMul 8 d).thenDo fun s8 =>
        (opDiv 1 s8).thenDo fun v =>
          (opSqrt d).thenDo fun t =>
            (opMul 10 t).thenDo fun w =>
              (opDiv v w).thenDo fun z =>
                (opMul c z).thenDo fun b => shapeRun S.2 b

theorem roundedShapeRun_cost {d : ℕ} (S : State d) (δ s : ℝ) :
    (roundedShapeRun S δ s).tape.length ≤ d^2+8 := by
  simp only [roundedShapeRun,Exec.thenDo,opDiv,opMul,opSqrt,List.length_append,List.length_cons,List.length_nil]
  have h := shapeRun_cost S.2 ((s/(d/δ))*((1/(8*d))/(10*Real.sqrt d)))
  omega

def fallbackRun {d : ℕ} (g : Vec d → Vec d) (κ ε : ℝ) (x : Vec d) (l : List (Vec d)) : Exec (ℕ × Vec d) :=
  (scalarsRun d κ ε).thenDo fun c =>
    (roundingRun g c.s c.cap).thenDo fun round =>
      match round.2 with
      | none => Exec.pure (round.1,x)
      | some S => (roundedShapeRun S c.δ c.s).thenDo fun T =>
          (pathRun g T c.σ c.p.ell c.p.h c.τ c.fuel x l).thenDo fun path =>
            (matVecRun T path.2).thenDo fun endpoint =>
              Exec.pure (round.1+path.1,endpoint)

theorem scalarsRun_cost (d : ℕ) (κ ε : ℝ) :
    let c := (scalarsRun d κ ε).value
    (scalarsRun d κ ε).tape.length = 2*c.p.steps+3*c.p.cuts+(roundLimitRun d κ).tape.length+181 := by
  intro c
  simp only [scalarsRun,Exec.thenDo,Exec.pure,maxRun,fuelRun,radiusRun,opDiv,opMul,opSqrt,
    List.length_append,List.length_cons,List.length_nil,paramsRun_tape]
  change _ = 2*(paramsRun d κ (ε/32) (max (max d (1/ε)) 16)).value.steps +
      3*(paramsRun d κ (ε/32) (max (max d (1/ε)) 16)).value.cuts+(roundLimitRun d κ).tape.length+181
  omega

theorem fallbackRun_cost {d : ℕ} (g : Vec d → Vec d) (κ ε : ℝ) (x : Vec d) (l : List (Vec d)) :
    let c := (scalarsRun d κ ε).value
    (fallbackRun g κ ε x l).tape.length ≤
      2*c.p.steps+3*c.p.cuts+(roundLimitRun d κ).tape.length+190 + d+4*d^2+c.cap*(22*d^2+11*d+16) +
      l.length*(d^2+9*d+4+(c.fuel+1)*(12*d^2+11*d+13)) := by
  intro c
  have h₁ := scalarsRun_cost d κ ε
  have h₂ := roundingRun_cost g c.s c.cap
  change (scalarsRun d κ ε).tape.length = 2*c.p.steps+3*c.p.cuts+(roundLimitRun d κ).tape.length+181 at h₁
  change ((scalarsRun d κ ε).thenDo (fun p => (roundingRun g p.s p.cap).thenDo fun round =>
      match round.2 with
      | none => Exec.pure (round.1,x)
      | some S => (roundedShapeRun S p.δ p.s).thenDo fun T =>
          (pathRun g T p.σ p.p.ell p.p.h p.τ p.fuel x l).thenDo fun path =>
            (matVecRun T path.2).thenDo fun endpoint =>
              Exec.pure (round.1+path.1,endpoint))).tape.length ≤ _
  simp only [Exec.thenDo,List.length_append]
  cases (roundingRun g c.s c.cap).value.2 with
  | none =>
    simp only [show (scalarsRun d κ ε).value = c from rfl,Exec.pure,List.length_nil,add_zero]
    omega
  | some S =>
    simp only [show (scalarsRun d κ ε).value = c from rfl,Exec.pure,List.append_nil,List.length_append]
    let T := (roundedShapeRun S c.δ c.s).value
    let path := (pathRun g T c.σ c.p.ell c.p.h c.τ c.fuel x l).value
    have h₃ := roundedShapeRun_cost S c.δ c.s
    have h₄ := pathRun_cost g T c.σ c.p.ell c.p.h c.τ c.fuel x l
    have h₅ := matVecRun_cost T path.2
    change (scalarsRun d κ ε).tape.length + ((roundingRun g c.s c.cap).tape.length +
      ((roundedShapeRun S c.δ c.s).tape.length+((pathRun g T c.σ c.p.ell c.p.h c.τ c.fuel x l).tape.length+
        (matVecRun T path.2).tape.length))) ≤ _
    omega

section Actual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

local notation "Dim" => Module.finrank ℝ E

omit [MeasurableSpace E] [BorelSpace E] in
theorem roundingRun_realized (g : E → E) (κ : ℝ) (n : ℕ) :
    let round := search (normalizedOracle (Dim : ℝ) κ g) n (Ellipsoid.start (E:=E) 2)
    (roundingRun (coordinateOracle g) (Real.sqrt (Dim*κ)) n).value =
      (round.1,round.2.map encode) := by
  intro round
  simp only [roundingRun,Exec.thenDo,opDiv,diagonalRun_realized,shallowCharged_value,
    normalizedRun_realized,shallowSearchRun_realized,round]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem roundedShapeRun_realized (S : Ellipsoid E) (δ κ : ℝ) :
    (roundedShapeRun (encode S) δ (Real.sqrt (Dim*κ))).value =
      matrix (roundedMap S (Dim/δ) Dim κ) := by
  simp only [roundedShapeRun,Exec.thenDo,opDiv,opMul,opSqrt,shapeRun_value,
    encode,roundedMap,innerFactor,vertexScale,matrix,ContinuousLinearMap.toLinearMap_smul,map_smul,smul_smul]

omit [MeasurableSpace E] [BorelSpace E] in
theorem fallbackRun_realized {U : E → ℝ} (hU : Differentiable ℝ U) (κ ε : ℝ) (x : E) (l : List E) :
    (fallbackRun (coordinateOracle (gradient U)) κ ε (coords x) (l.map coords)).value =
      ((fallbackDrawPath U κ ε x l).1,coords (fallbackDrawPath U κ ε x l).2) := by
  let round := search (normalizedOracle (Dim : ℝ) κ (gradient U))
    (roundLimitRun Dim κ).value (Ellipsoid.start (E:=E) 2)
  let p := (paramsRun Dim κ (ε/32) (fallbackPrecision Dim ε)).value
  have h : (fallbackSetup U κ ε) = (round,p) := rfl
  rw [fallbackRun]
  simp only [Exec.thenDo,scalarsRun_value,roundingRun_realized,Exec.pure,fallbackDrawPath,h]
  have hr : search (normalizedOracle (Dim : ℝ) κ (gradient U))
      (roundLimitRun Dim κ).value (Ellipsoid.start (E:=E) 2) = round := rfl
  have hp : (paramsRun Dim κ (ε/32) (fallbackPrecision Dim ε)).value = p := rfl
  simp only [hr,hp]
  cases he : round.2 with
  | none => rfl
  | some S =>
    have hf : 2*(Dim+1)*Dim*(p.cuts+1) = proximalSearchFuel E p.cuts := rfl
    simp only [Option.map_some,roundedShapeRun_realized,hf,pathRun_realized hU,
      matVecRun_exact,mulVec_coords]

end Actual
end
end ColdStartV13.V13FallbackScalarTape
