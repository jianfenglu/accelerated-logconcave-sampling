import ColdStartV13.VisitVectorArithmetic

/-!
# Charged preparatory kernel of an internal point-query visit

Once the reference children return, this kernel takes G, the shift noise,
and the already-tabulated comparison variance. It computes the actual
shift and gives every stored row of the output cube. The remaining
operations of the full sampler (recursion and Gaussian acquisition,
initial and outer arrays, projection, and return routing) are separate.
-/

namespace ColdStartV13.VisitLocalKernel

open Finset Real
open VisitController VisitGrid VisitShift VisitScales VisitArithmetic VisitVectorArithmetic
open VisitDenseArithmetic VisitRuleArithmetic VisitTableArithmetic

noncomputable section

def compareLE (x y : ℝ) : Exec Bool := ⟨decide (x≤y), [.compare]⟩

def ratioRun (q τ : ℝ) : Exec ℝ :=
  (opMul q q).thenDo fun q2 =>
    (opSqrt τ).thenDo fun z =>
      (opSqrt z).thenDo fun z' =>
        (opSqrt z').thenDo fun e =>
          (compareLE e 1).thenDo fun small =>
            opMul q2 (if small then 1 else e)

theorem ratioRun_exact (q τ : ℝ) : (ratioRun q τ).value = R q τ := by
  simp only [ratioRun, Exec.thenDo, opMul, opSqrt, compareLE, R, eighth, pow_two]
  by_cases h : √(√(√τ)) ≤ 1
  · simp [h]
  · simp [h, max_eq_right (le_of_not_ge h)]

theorem ratioRun_cost (q τ : ℝ) : (ratioRun q τ).tape.length = 6 := rfl

def endpointRun (R : ℝ) : Exec ℝ :=
  (opMul R R).thenDo fun r2 =>
    (opSub 1 r2).thenDo opSqrt

theorem endpointRun_exact (R : ℝ) : (endpointRun R).value = endpoint R := by
  simp only [endpointRun, Exec.thenDo, opMul, opSub, opSqrt, endpoint, pow_two]

theorem endpointRun_cost (R : ℝ) : (endpointRun R).tape.length = 3 := rfl

def clockRun (p : ℕ) (R v : ℝ) : Exec ℝ :=
  (alphaRun p R).thenDo fun α =>
    (opMul α v).thenDo fun x =>
      (opSub 1 x).thenDo fun b =>
        (powRun b (2^p)).thenDo fun m => opSub 1 m

theorem clockRun_exact (p : ℕ) (R v : ℝ) : (clockRun p R v).value = time p R v := by
  simp only [clockRun, Exec.thenDo, opMul, opSub, alphaRun_exact, powRun_exact, time]

theorem clockRun_cost (p : ℕ) (R v : ℝ) : (clockRun p R v).tape.length = p+2^p+8 := by
  simp [clockRun, Exec.thenDo, opMul, opSub, alphaRun_cost, powRun_cost]
  omega

def angleRun (R L z : ℝ) : Exec ℝ :=
  (opMul R R).thenDo fun r2 =>
    (opDiv r2 L).thenDo fun ψ =>
      (opSub (1/2) z).thenDo fun dz =>
        opMul ψ dz

theorem angleRun_exact (R L z : ℝ) : (angleRun R L z).value = tilt R L z := by
  simp only [angleRun, Exec.thenDo, opMul, opDiv, opSub, tilt, pow_two]

theorem angleRun_cost (R L z : ℝ) : (angleRun R L z).tape.length = 4 := rfl

def radialRun (t θ : ℝ) : Exec ℝ :=
  (opMul t t).thenDo fun t2 =>
    (opMul θ θ).thenDo fun θ2 =>
      (opSub 1 t2).thenDo fun a =>
        (opSub a θ2).thenDo opSqrt

theorem radialRun_exact (t θ : ℝ) : (radialRun t θ).value = radial t θ := by
  simp only [radialRun, Exec.thenDo, opMul, opSub, opSqrt, radial, pow_two]

theorem radialRun_cost (t θ : ℝ) : (radialRun t θ).tape.length = 5 := rfl

def speedNumeratorRun (τ R : ℝ) : Exec ℝ :=
  (opMul 2 R).thenDo fun q =>
    (opMul q q).thenDo fun q2 =>
      (opMul q2 q).thenDo fun q3 => opDiv τ q3

theorem speedNumeratorRun_exact (q τ : ℝ) :
    (speedNumeratorRun τ (R q τ)).value = V q τ := by
  simp only [speedNumeratorRun, Exec.thenDo, opMul, opDiv, V, pow_succ, pow_zero, one_mul]

theorem speedNumeratorRun_cost (τ R : ℝ) : (speedNumeratorRun τ R).tape.length = 4 := rfl

/-- Same tuple of scalar geometry stored by `gridRows`. -/
structure GeometryData where
  fraction : ℝ
  angle : ℝ
  radius : ℝ
  speed : ℝ

def geometryRun (p : ℕ) (r δ R L : ℝ) (j : Cube p) : Exec GeometryData :=
  (nodeRun p j.2.1).thenDo fun v =>
    (nodeRun p j.2.2).thenDo fun z =>
      (clockRun p R v).thenDo fun t =>
        (angleRun R L z).thenDo fun θ =>
          (radialRun t θ).thenDo fun β =>
            (opMul r β).thenDo fun r' =>
              (endpointRun R).thenDo fun ω =>
                (opDiv t ω).thenDo fun fraction =>
                  (opMul r θ).thenDo fun angle =>
                    (opMul r δ).thenDo fun τ =>
                      (speedNumeratorRun τ R).thenDo fun num =>
                        (opDiv num r').thenDo fun speed =>
                          Exec.pure ⟨fraction,angle,r',speed⟩

theorem geometryRun_exact (p : ℕ) (q r δ L : ℝ) (j : Cube p) :
    let R₀ := R q (r*δ)
    (geometryRun p r δ R₀ L j).value =
      ⟨tAt p R₀ j/endpoint R₀, r*θAt p R₀ L j, r*scale p R₀ L j,
        V q (r*δ)/(r*scale p R₀ L j)⟩ := by
  dsimp only
  simp only [geometryRun, Exec.thenDo, opMul, opDiv, Exec.pure, nodeRun_exact, clockRun_exact,
    angleRun_exact, radialRun_exact, endpointRun_exact, speedNumeratorRun_exact, tAt, θAt, scale]

theorem geometryRun_cost (p : ℕ) (r δ R L : ℝ) (j : Cube p) :
    (geometryRun p r δ R L j).tape.length = 7*p+3*j.2.1.val+3*j.2.2.val+2^p+33 := by
  simp only [geometryRun, Exec.thenDo, List.length_append, nodeRun_cost, clockRun_cost, angleRun_cost,
    radialRun_cost, endpointRun_cost, speedNumeratorRun_cost, opMul, opDiv, Exec.pure, List.length_cons,
    List.length_nil]
  omega

/-- Row assembly consumes its exact arguments from the previously run
shift, and computes all the old and new coefficient entries. -/
def fillRowRun {p d : ℕ} (R L : ℝ) (cfg : Config p d) (S G : Vec d) (j : Cube p) :
    Exec (Stored p d) :=
  let row := cfg.row
  (geometryRun p row.radius row.speed R L j).thenDo fun geom =>
    (affineCenterRun row.center S G geom.fraction geom.angle).thenDo fun y =>
      (opSub 1 geom.fraction).thenDo fun fraction =>
        (mapRun (fun aw : Addr p × ℝ => (opMul fraction aw.2).thenDo fun a => Exec.pure (aw.1, a))
            row.refs).thenDo fun old =>
          (mapRun (fun i : Cube p => (geometricCore p row.radius row.speed R L j i).thenDo fun a =>
              Exec.pure ((cfg.scope.length, Sum.inr i), a)) (allCube p)).thenDo fun fresh =>
            Exec.pure { center := y, radius := geom.radius, speed := geom.speed, refs := old ++ fresh }

theorem fillRowRun_exact {p d : ℕ} (q L : ℝ) (cfg : Config p d) (S G : Vec d) (j : Cube p) :
    (fillRowRun (R q (cfg.row.radius*cfg.row.speed)) L cfg S G j).value = gridRows q L cfg S G j := by
  simp only [fillRowRun, gridRows, Exec.thenDo, Exec.pure, geometryRun_exact, affineCenterRun_exact,
    opSub, opMul, mapRun_exact, geometricCore_exact]

theorem fillRowRun_cost_le {p d : ℕ} (R L : ℝ) (cfg : Config p d) (S G : Vec d) (j : Cube p) :
    (fillRowRun R L cfg S G j).tape.length ≤
      7*p+3*j.2.1.val+3*j.2.2.val+2^p+34 + 4*d + cfg.row.refs.length +
        blockSize p*(2048*(((2^p)^2:ℕ)+1)^3) := by
  let g := (geometryRun p cfg.row.radius cfg.row.speed R L j).value
  let old := fun aw : Addr p × ℝ =>
    (opMul (1-g.fraction) aw.2).thenDo fun a => Exec.pure (aw.1,a)
  let fresh := fun i : Cube p =>
    (geometricCore p cfg.row.radius cfg.row.speed R L j i).thenDo fun a =>
      Exec.pure (((cfg.scope.length, Sum.inr i) : Addr p),a)
  have h1 := affineCenterRun_cost_le cfg.row.center S G g.fraction g.angle
  have h2 := mapRun_cost_le old cfg.row.refs 1 (fun _ _ => by rfl)
  simp only [mul_one] at h2
  have h3 := mapRun_cost_le fresh (allCube p) (2048*(((2^p)^2:ℕ)+1)^3)
    (fun i _ => by
      simp only [fresh, Exec.thenDo, Exec.pure, List.append_nil]
      exact geometricCore_uniform p _ _ _ _ j i)
  rw [allCube_length] at h3
  change (mapRun fresh (allCube p)).tape.length ≤ blockSize p*(2048*(((2^p)^2:ℕ)+1)^3) at h3
  simp only [fillRowRun, Exec.thenDo, Exec.pure, opSub, List.append_nil,
    List.length_append, List.length_cons, List.length_nil, geometryRun_cost]
  simp only [zero_add]
  dsimp only [g, old, fresh, Exec.thenDo, Exec.pure] at h1 h2 h3
  simp only [List.append_nil] at h2 h3
  omega

def prepareRun {p d : ℕ} (q L σ₂ : ℝ) (cfg : Config p d)
    (refs : List (ℝ × Result d)) (N G : Vec d) :
    Exec (Vec d × List (Stored p d)) :=
  (opMul cfg.row.radius cfg.row.speed).thenDo fun τ =>
    (ratioRun q τ).thenDo fun ρ =>
      (shiftVectorRun ρ σ₂ cfg.scope cfg.row refs N).thenDo fun S =>
        (mapRun (fillRowRun ρ L cfg S G) (allCube p)).thenDo fun table =>
          Exec.pure (S,table)

theorem prepareRun_exact {p d : ℕ} (q L σ₂ : ℝ) (cfg : Config p d)
    (refs : List (ℝ × Result d)) (N G : Vec d) :
    let ρ := R q (cfg.row.radius*cfg.row.speed)
    let S := accumulate refs +
      (cfg.row.radius*√((endpoint ρ)^2 - σ₂*shiftNorm cfg.scope cfg.row^2)) • N
    (prepareRun q L σ₂ cfg refs N G).value =
      (S, (allCube p).map (gridRows q L cfg S G)) := by
  dsimp only
  simp only [prepareRun, Exec.thenDo, opMul, ratioRun_exact, shiftVectorRun_exact, mapRun_exact,
    fillRowRun_exact, Exec.pure]

private theorem p_le_order (p : ℕ) : p ≤ (2^p:ℕ) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ]
    have hh : 0 < (2^p:ℕ) := by positivity
    omega

theorem prepareRun_cost_le {p d : ℕ} (q L σ₂ : ℝ) (cfg : Config p d)
    (refs : List (ℝ × Result d)) (N G : Vec d) :
    let B := blockSize p
    let m := 2^p
    (prepareRun q L σ₂ cfg refs N G).tape.length ≤
      18+3*cfg.row.refs.length+2*d*(refs.length+1) +
      B*(14*m+34+4*d+cfg.row.refs.length) +
      B^2*(2048*(m^2+1)^3) := by
  dsimp only
  let ρ := (ratioRun q (cfg.row.radius*cfg.row.speed)).value
  let S := (shiftVectorRun ρ σ₂ cfg.scope cfg.row refs N).value
  have h1 := shiftVectorRun_cost_le ρ σ₂ cfg.scope cfg.row refs N
  let m := (2^p:ℕ)
  let b := 14*m+34+4*d+cfg.row.refs.length+blockSize p*(2048*(m^2+1)^3)
  have hfill (j : Cube p) : (fillRowRun ρ L cfg S G j).tape.length ≤ b := by
    have h2 : j.2.1.val ≤ m := Nat.le_of_lt_succ j.2.1.isLt
    have h3 : j.2.2.val ≤ m := Nat.le_of_lt_succ j.2.2.isLt
    have hp : p ≤ m := p_le_order p
    have ht := fillRowRun_cost_le ρ L cfg S G j
    change _ ≤ 7*p+3*j.2.1.val+3*j.2.2.val+m+34+4*d+cfg.row.refs.length+
      blockSize p*(2048*(m^2+1)^3) at ht
    unfold b
    exact ht.trans (by omega)
  have h2 := mapRun_cost_le (fillRowRun ρ L cfg S G) (allCube p) b (fun j _ => hfill j)
  rw [allCube_length] at h2
  change _ ≤ blockSize p*b at h2
  simp only [prepareRun, Exec.thenDo, Exec.pure, opMul, List.append_nil, List.length_append,
    List.length_cons, List.length_nil, ratioRun_cost]
  change 1+(6+((shiftVectorRun ρ σ₂ cfg.scope cfg.row refs N).tape.length +
    (mapRun (fillRowRun ρ L cfg S G) (allCube p)).tape.length)) ≤ _
  have h3 : blockSize p*b =
    blockSize p*(14*m+34+4*d+cfg.row.refs.length)+blockSize p^2*(2048*(m^2+1)^3) := by
    unfold b
    ring
  rw [h3] at h2
  change _ ≤ 18+3*cfg.row.refs.length+2*d*(refs.length+1) +
    blockSize p*(14*m+34+4*d+cfg.row.refs.length)+blockSize p^2*(2048*(m^2+1)^3)
  omega

/-- At the actual scales, all arithmetic of the prep kernel fits under
one uniform d·n⁶ bound. The number of references is pathwise. -/
theorem prepareRun_n6 {p d : ℕ} (q L σ₂ : ℝ) (cfg : Config p d)
    (refs : List (ℝ × Result d)) (N G : Vec d)
    (hp : 4 ≤ p) (hd : 1 ≤ d) (hg : Good cfg)
    (hS : cfg.scope.length ≤ (2^p)^4) (href : refs.length ≤ (activeRefs cfg.row).length) :
    (prepareRun q L σ₂ cfg refs N G).tape.length ≤ d*(((2^p)^4:ℕ)^6) := by
  let M := (2^p:ℕ)
  let n := M^4
  let B := blockSize p
  let r := cfg.row.refs.length
  have hm : 16 ≤ M := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hp
    norm_num at hh
    exact hh
  have hn : 16 ≤ n := hm.trans (Nat.le_self_pow (by decide) _)
  have hn1 : 1 ≤ n := by omega
  have hn4 : 4096 ≤ n := (show 4096 ≤ 16^4 by decide).trans (Nat.pow_le_pow_left hm 4)
  have hwn2 : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have hwn3 : n^2 ≤ n^3 := Nat.pow_le_pow_right hn1 (by decide)
  have hm1 : M+1 ≤ 2*M := by omega
  have hm2 : M^2+1 ≤ 2*M^2 := by
    have hh : 0 < M^2 := Nat.pow_pos (by omega)
    omega
  have hBn : B ≤ 8*n := by
    change (M^2+1)*(M+1)*(M+1) ≤ _
    exact (Nat.mul_le_mul (Nat.mul_le_mul hm2 hm1) hm1).trans_eq (by ring)
  have hr : r ≤ 8*n^2 :=
    (hg.1.2.trans (Nat.mul_le_mul hS hBn)).trans_eq (by ring)
  have hr' : refs.length ≤ 8*n^2 := href.trans
    ((List.length_filter_le _ _).trans hr)
  have hmatrix : B^2*(2048*(M^2+1)^3) ≤ n^5 := by
    have hc : 1048576 ≤ M^6 :=
      (show 1048576 ≤ 16^6 by decide).trans (Nat.pow_le_pow_left hm 6)
    calc
      _ ≤ (8*n)^2*(2048*(2*M^2)^3) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hBn 2) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm2 3))
      _ = 1048576*M^14 := by unfold n; ring
      _ ≤ M^6*M^14 := Nat.mul_le_mul_right _ hc
      _ = _ := by unfold n; ring
  have hM : M ≤ n := Nat.le_self_pow (by decide) _
  have h1 : 14*M+34+4*d+r ≤ 60*d*n^2 := by
    have hh : 1 ≤ d*n^2 := Nat.mul_pos hd (Nat.pow_pos hn1)
    have hMd : M ≤ d*n^2 := (hM.trans hwn2).trans (Nat.le_mul_of_pos_left _ hd)
    have hdN : d ≤ d*n^2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hn1)
    have hrN : r ≤ 8*(d*n^2) := hr.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hd))
    rw [mul_assoc]
    omega
  have h2 : B*(14*M+34+4*d+r) ≤ 480*d*n^3 :=
    (Nat.mul_le_mul hBn h1).trans_eq (by ring)
  have h3 : 18+3*r+2*d*(refs.length+1) ≤ 70*d*n^3 := by
    have hh : 1 ≤ d*n^3 := Nat.mul_pos hd (Nat.pow_pos hn1)
    have hrN : r ≤ 8*(d*n^3) := hr.trans (Nat.mul_le_mul_left _ (hwn3.trans
      (Nat.le_mul_of_pos_left _ hd)))
    have hrr : refs.length+1 ≤ 9*n^3 := by
      have hh := Nat.pow_pos (n:=3) hn1
      nlinarith only [hr',hwn3,hh]
    have hv : 2*d*(refs.length+1) ≤ 18*(d*n^3) :=
      (Nat.mul_le_mul_left (2*d) hrr).trans_eq (by ring)
    rw [mul_assoc 70 d (n^3)]
    omega
  have hsum : 18+3*r+2*d*(refs.length+1)+B*(14*M+34+4*d+r) ≤ d*n^4 := by
    have h := Nat.mul_le_mul_left (d*n^3) (show 550 ≤ n by omega)
    nlinarith only [h,h2,h3]
  have hh := prepareRun_cost_le q L σ₂ cfg refs N G
  change (prepareRun q L σ₂ cfg refs N G).tape.length ≤
    18+3*r+2*d*(refs.length+1)+B*(14*M+34+4*d+r)+B^2*(2048*(M^2+1)^3) at hh
  change _ ≤ d*n^6
  apply hh.trans
  apply (add_le_add hsum hmatrix).trans
  have hbase : d*n^4+n^5 ≤ (d*n^5)*2 :=
    (add_le_add (Nat.mul_le_mul_left d (Nat.pow_le_pow_right hn1 (show 4 ≤ 5 by decide)))
      (Nat.le_mul_of_pos_left (n^5) hd)).trans_eq (by ring)
  exact hbase.trans ((Nat.mul_le_mul_left _ (show 2 ≤ n by omega)).trans_eq (by ring))

end
end ColdStartV13.VisitLocalKernel
