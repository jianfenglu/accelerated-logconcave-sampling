import ColdStartV13.VisitChargedTraversal

/-!
# Exact-arithmetic outer primitives of §1

This is pointwise in the supplied realizations of standard Gaussian draws.
It accounts for projecting and shifting a finite physical array, sampling
the length, the momentum/position update, and the decoder rescaling.
The physical projection weight list is an input; its tree construction
and cache-to-controller routing are separate.
-/

namespace ColdStartV13.VisitOuterArithmetic

open Real VisitArithmetic VisitTableArithmetic VisitVectorArithmetic VisitRoutingArithmetic
open VisitController

noncomputable section

def normalRun (g : ℝ) : Exec ℝ := ⟨g,[.gaussian]⟩

def sampleLength (S g₁ g₂ : ℝ) : ℝ :=
  let E := (g₁^2+g₂^2)/2
  (S/2)*(1+√(E/(1+E)))

def lengthRun (S g₁ g₂ : ℝ) : Exec ℝ :=
  (normalRun g₁).thenDo fun g =>
    (normalRun g₂).thenDo fun h =>
      (opMul g g).thenDo fun g2 =>
        (opMul h h).thenDo fun h2 =>
          (opAdd g2 h2).thenDo fun s =>
            (opDiv s 2).thenDo fun E =>
              (opAdd 1 E).thenDo fun E1 =>
                (opDiv E E1).thenDo fun r =>
                  (opSqrt r).thenDo fun z =>
                    (opAdd 1 z).thenDo fun t =>
                      (opDiv S 2).thenDo fun c => opMul c t

theorem lengthRun_exact (S g₁ g₂ : ℝ) : (lengthRun S g₁ g₂).value = sampleLength S g₁ g₂ := by
  simp only [lengthRun, sampleLength, Exec.thenDo, normalRun, opAdd, opMul, opDiv, opSqrt, pow_two]

theorem lengthRun_count (S g₁ g₂ : ℝ) : (lengthRun S g₁ g₂).tape.length = 12 := rfl

-- Use a spine recursion to avoid an uncharged numeric list lookup.
def normSpineRun : List ℝ → Exec ℝ
  | [] => Exec.pure 0
  | x::xs => (normSpineRun xs).thenDo fun rest =>
    (opMul x x).thenDo (opAdd rest)

theorem normSpineRun_exact (ws : List ℝ) : (normSpineRun ws).value = (ws.map fun w => w^2).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [normSpineRun, Exec.thenDo, opMul, opAdd, ih, pow_two, add_comm]

theorem normSpineRun_count (ws : List ℝ) : (normSpineRun ws).tape.length = 2*ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [normSpineRun, Exec.thenDo, opMul, opAdd, ih, Nat.mul_succ]

def projectionDirection (s : ℝ) (ws : List ℝ) : List ℝ :=
  s :: (ws.map fun w => s*w) ++ [√(1-s^2*(1+(ws.map fun w => w^2).sum))]

def directionRun (s : ℝ) (ws : List ℝ) : Exec (List ℝ) :=
  (normSpineRun ws).thenDo fun A =>
    (opAdd 1 A).thenDo fun B =>
      (opMul s s).thenDo fun s2 =>
        (opMul s2 B).thenDo fun r =>
          (opSub 1 r).thenDo fun x =>
            (opSqrt x).thenDo fun ρ =>
              (mapRun (opMul s) ws).thenDo fun es => Exec.pure (s::es++[ρ])

theorem directionRun_exact (s : ℝ) (ws : List ℝ) :
    (directionRun s ws).value = projectionDirection s ws := by
  simp only [directionRun, Exec.thenDo, Exec.pure, normSpineRun_exact, opAdd, opMul, opSub,
    opSqrt, mapRun_exact, projectionDirection, pow_two]

theorem directionRun_count (s : ℝ) (ws : List ℝ) :
    (directionRun s ws).tape.length ≤ 3*ws.length+5 := by
  have h := mapRun_cost_le (opMul s) ws 1 (fun w _ => by simp [opMul])
  simp only [directionRun, Exec.thenDo, Exec.pure, List.append_nil, List.length_append,
    normSpineRun_count, opAdd, opSub, opMul, opSqrt, List.length_cons, List.length_nil]
  omega

def weightedVectors {d : ℕ} (es : List ℝ) (zs : List (Vec d)) : List (ℝ × Result d) :=
  (es.zip zs).map (fun (w,z) => (w,⟨z,none,.stop⟩))

def conditionalArray {d : ℕ} (P : Vec d) (es : List ℝ) (zs : List (Vec d)) : List (Vec d) :=
  let v := P - accumulate (weightedVectors es zs)
  (es.zip zs).map fun (w,z) => z+w • v

def conditionalRun {d : ℕ} (P : Vec d) (es : List ℝ) (zs : List (Vec d)) : Exec (List (Vec d)) :=
  (mapRun (loadVector .gaussian) zs).thenDo fun base =>
    (accumulateRun (weightedVectors es base)).thenDo fun baseProjection =>
      (vectorize d (fun i => opSub (P i) (baseProjection i))).thenDo fun correction =>
        mapRun (fun (w,z) => addNoiseRun z correction w) (es.zip base)

theorem conditionalRun_exact {d : ℕ} (P : Vec d) (es : List ℝ) (zs : List (Vec d)) :
    (conditionalRun P es zs).value = conditionalArray P es zs := by
  simp only [conditionalRun, Exec.thenDo, mapRun_exact, loadVector_exact, List.map_id',
    accumulateRun_exact, vectorize_exact, opSub, addNoiseRun_exact, conditionalArray]
  rfl

theorem conditionalRun_count {d : ℕ} (P : Vec d) (es : List ℝ) (zs : List (Vec d)) :
    (conditionalRun P es zs).tape.length ≤ d*(5*zs.length+1) := by
  have hbase := mapRun_cost_le (loadVector .gaussian) zs d (fun g _ => loadVector_count _ g)
  have hbaseEq : (mapRun (loadVector .gaussian) zs).value = zs := by
    simp [mapRun_exact, loadVector_exact]
  let B := (accumulateRun (weightedVectors es zs)).value
  let r := vectorize d (fun i => opSub (P i) (B i))
  have hproj := accumulateRun_cost_le (weightedVectors es zs)
  have hproj' : (accumulateRun (weightedVectors es zs)).tape.length ≤ 2*d*zs.length :=
    hproj.trans (Nat.mul_le_mul_left _ (by simp [weightedVectors]))
  have hr : r.tape.length ≤ d :=
    (vectorize_cost_le _ _ 1 (fun _ => by rfl)).trans_eq (mul_one _)
  have hend : (mapRun (fun x : ℝ × Vec d => addNoiseRun x.2 r.value x.1) (es.zip zs)).tape.length ≤
      (es.zip zs).length*(2*d) := by
    apply mapRun_cost_le
    intro a _
    exact addNoiseRun_cost_le _ _ _
  have hend' := hend.trans (Nat.mul_le_mul_right _ (show (es.zip zs).length ≤ zs.length by simp))
  simp only [conditionalRun, Exec.thenDo, List.length_append, hbaseEq]
  change (mapRun (loadVector .gaussian) zs).tape.length+
     ((accumulateRun (weightedVectors es zs)).tape.length+
       (r.tape.length+(mapRun (fun x : ℝ × Vec d => addNoiseRun x.2 r.value x.1) (es.zip zs)).tape.length)) ≤ _
  exact (Nat.add_le_add hbase (Nat.add_le_add hproj' (Nat.add_le_add hr hend'))).trans_eq (by ring)

def projectRun {d : ℕ} (P : Vec d) (s : ℝ) (ws : List ℝ)
    (base : List (Vec d)) : Exec (List (Vec d)) :=
  (directionRun s ws).thenDo fun e => conditionalRun P e base

theorem projectRun_exact {d : ℕ} (P : Vec d) (s : ℝ) (ws : List ℝ) (base : List (Vec d)) :
    (projectRun P s ws base).value = conditionalArray P (projectionDirection s ws) base := by
  simp only [projectRun, Exec.thenDo, directionRun_exact, conditionalRun_exact]

theorem projectRun_count {d : ℕ} (P : Vec d) (s : ℝ) (ws : List ℝ) (base : List (Vec d)) :
    (projectRun P s ws base).tape.length ≤ 3*ws.length+5+d*(5*base.length+1) := by
  simp only [projectRun, Exec.thenDo, List.length_append]
  exact Nat.add_le_add (directionRun_count s ws) (conditionalRun_count P _ base)


def outerStep {d : ℕ} (X P F G₀ Gref : Vec d) (b ξ : ℝ) : Vec d × Vec d :=
  let W := P-b • F
  (X+b • W+b • G₀, (√(1+ξ))⁻¹ • (W+√ξ • Gref))

def outerStepRun {d : ℕ} (X P F G₀ Gref : Vec d) (b ξ : ℝ) : Exec (Vec d × Vec d) :=
  (loadVector .gaussian G₀).thenDo fun g =>
    (loadVector .gaussian Gref).thenDo fun h =>
      (vectorize d (fun i => (opMul b (F i)).thenDo fun t => opSub (P i) t)).thenDo fun W =>
        (addNoiseRun X W b).thenDo fun Y =>
          (addNoiseRun Y g b).thenDo fun X' =>
            (opSqrt ξ).thenDo fun ρ =>
              (opAdd 1 ξ).thenDo fun v =>
                (opSqrt v).thenDo fun σ =>
                  (addNoiseRun W h ρ).thenDo fun V =>
                    (vectorize d fun i => opDiv (V i) σ).thenDo fun P' =>
                      Exec.pure (X',P')

theorem outerStepRun_exact {d : ℕ} (X P F G₀ Gref : Vec d) (b ξ : ℝ) :
    (outerStepRun X P F G₀ Gref b ξ).value = outerStep X P F G₀ Gref b ξ := by
  simp only [outerStepRun, Exec.thenDo, Exec.pure, loadVector_exact, vectorize_exact, opMul, opSub,
    opSqrt, opAdd, opDiv, addNoiseRun_exact, outerStep]
  congr 1
  -- first coordinate is definitionally equal
  funext i
  simp [div_eq_inv_mul]

theorem outerStepRun_count {d : ℕ} (X P F G₀ Gref : Vec d) (b ξ : ℝ) :
    (outerStepRun X P F G₀ Gref b ξ).tape.length ≤ 11*d+3 := by
  let w := vectorize d (fun i => (opMul b (F i)).thenDo fun t => opSub (P i) t)
  let y := addNoiseRun X w.value b
  let v := addNoiseRun w.value Gref (√ξ)
  let p := vectorize d (fun i => opDiv (v.value i) (√(1+ξ)))
  have h₀ := loadVector_count .gaussian G₀
  have h₁ := loadVector_count .gaussian Gref
  have hw : w.tape.length ≤ d*2 := vectorize_cost_le _ _ _ (fun _ => by rfl)
  have hy : y.tape.length ≤ 2*d := addNoiseRun_cost_le _ _ _
  have hx : (addNoiseRun y.value G₀ b).tape.length ≤ 2*d := addNoiseRun_cost_le _ _ _
  have hv : v.tape.length ≤ 2*d := addNoiseRun_cost_le _ _ _
  have hp : p.tape.length ≤ d :=
    (vectorize_cost_le _ _ 1 (fun _ => by rfl)).trans_eq (mul_one _)
  simp only [outerStepRun, Exec.thenDo, Exec.pure, List.append_nil, List.length_append,
    loadVector_exact, opSqrt, opAdd, List.length_cons, List.length_nil]
  change (loadVector .gaussian G₀).tape.length+((loadVector .gaussian Gref).tape.length+
    (w.tape.length+(y.tape.length+((addNoiseRun y.value G₀ b).tape.length+
      (1+(1+(1+(v.tape.length+p.tape.length)))))))) ≤ _
  omega

def decodeScaleRun {d : ℕ} (xstar Y Gend : Vec d) (a LU ε₀ : ℝ) : Exec (Vec d) :=
  (loadVector .gaussian Gend).thenDo fun g =>
    (addNoiseRun Y g ε₀).thenDo fun y =>
      (opDiv a LU).thenDo fun r =>
        (opSqrt r).thenDo fun ρ => addNoiseRun xstar y ρ

theorem decodeScaleRun_exact {d : ℕ} (xstar Y Gend : Vec d) (a LU ε₀ : ℝ) :
    (decodeScaleRun xstar Y Gend a LU ε₀).value = xstar+√(a/LU) • (Y+ε₀ • Gend) := by
  simp only [decodeScaleRun, Exec.thenDo, loadVector_exact, opDiv, opSqrt, addNoiseRun_exact]

theorem decodeScaleRun_count {d : ℕ} (xstar Y Gend : Vec d) (a LU ε₀ : ℝ) :
    (decodeScaleRun xstar Y Gend a LU ε₀).tape.length ≤ 5*d+2 := by
  have hg := loadVector_count .gaussian Gend
  have hy := addNoiseRun_cost_le Y Gend ε₀
  have hs := addNoiseRun_cost_le xstar (addNoiseRun Y Gend ε₀).value (√(a/LU))
  simp only [decodeScaleRun, Exec.thenDo, loadVector_exact, opDiv, opSqrt, List.length_append,
    List.length_cons, List.length_nil]
  omega

end
end ColdStartV13.VisitOuterArithmetic
