import ColdStartV13.VisitController

/-!
# Numerical correction radius of the stored controller rows

The controller keeps disjoint columns in ordered lists. This module
connects the normalized sum computed from addresses back to the
Euclidean coefficient argument (§5), preserving both old and new speeds.
-/

namespace ColdStartV13.VisitStorageBridge

open Real Finset
open VisitController VisitShift VisitGrid VisitScales VisitCoefficients

noncomputable section

private theorem Fin.sum_list {n : ℕ} (f : Fin n → ℝ) :
    ((List.finRange n).map f).sum = ∑ i, f i :=
  (Fin.sum_univ_def f).symm

private theorem List.sum_flatMap_map {α β : Type*}
    (xs : List α) (ys : α → List β) (g : β → ℝ) :
    ((xs.flatMap ys).map g).sum = (xs.map (fun a => ((ys a).map g).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons, ih]

theorem allCube_sum (p : ℕ) (f : Cube p → ℝ) :
    ((allCube p).map f).sum = ∑ i, f i := by
  simp only [allCube, List.sum_flatMap_map, List.map_map, Function.comp_def, Fin.sum_list,
    Cube, Fintype.sum_prod_type]

def entrySq {p d : ℕ} (scope : Scope p d) (aw : Addr p × ℝ) : ℝ :=
  match scope.getRow aw.1 with
    | some referenced => (aw.2 / referenced.speed)^2
    | none => 0

theorem shiftNorm_sq_sum {p d : ℕ} (scope : Scope p d) (row : Stored p d) :
    shiftNorm scope row = √((row.refs.map (entrySq scope)).sum)/row.radius := rfl

private theorem List.sum_scale_map {I : Type*} (xs : List I) (a : ℝ) (f : I → ℝ) :
    (xs.map (fun x => a*f x)).sum = a*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private theorem List.sum_nonneg_map {I : Type*} (xs : List I) (f : I → ℝ)
    (h : ∀ i ∈ xs, 0 ≤ f i) : 0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact add_nonneg (h x (List.mem_cons_self ..)) (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

private theorem List.sum_map_congr {I : Type*} (xs : List I) (f g : I → ℝ)
    (h : ∀ i ∈ xs, f i = g i) : (xs.map f).sum = (xs.map g).sum := by
  exact congrArg List.sum (List.map_congr_left h)

private def saved {p d : ℕ} (table : Cube p → Stored p d) : Key p → Option (Stored p d) :=
  Sum.elim (fun _ => none) (fun index => some (table index))

/-- Squared contributions of the old columns preserve their speeds;
new columns are measured at the speeds in the appended grid table. -/
theorem row_sum_append {p d : ℕ} (q L : ℝ) (cfg : Config p d) (S G : Vec d)
    (h : Good cfg) (j : Cube p) :
    let table := gridRows q L cfg S G
    let scope := cfg.scope ++ [saved table]
    let τ := cfg.row.radius*cfg.row.speed
    let R₀ := R q τ
    let α := retained R₀ (tAt p R₀ j)
    let a := coefficient p cfg.row.radius cfg.row.speed R₀ L j
    ((table j).refs.map (entrySq scope)).sum =
      α^2 * ((cfg.row.refs.map (entrySq cfg.scope)).sum) +
        ∑ i, (a i / (V q τ/(cfg.row.radius * scale p R₀ L i)))^2 := by
  dsimp only
  simp only [gridRows, List.map_append, List.sum_append, List.map_map, Function.comp_def]
  congr 1
  · rw [← List.sum_scale_map]
    apply List.sum_map_congr
    intro aw hw
    have hinside := Scope.getRow_inside (h.1.1 aw hw)
    simp only [entrySq, Scope.getRow_append_of_inside _ _ _ hinside]
    split <;> simp only [mul_zero, retained, mul_pow, mul_div_assoc]
  · rw [← allCube_sum]
    apply List.sum_map_congr
    intro i _
    rw [entrySq, Scope.getRow_append_index]
    rfl

private theorem row_sum_nonneg {p d : ℕ} (scope : Scope p d) (row : Stored p d) :
    0 ≤ (row.refs.map (entrySq scope)).sum := by
  apply List.sum_nonneg_map
  intro aw _
  unfold entrySq
  split <;> positivity

/-- The controller's physical list implementation satisfies the same
local D recurrence as the finite vector model, without requiring an
isomorphism of Lean types for these two distinct storage layouts. -/
theorem grid_shift_bound {p d : ℕ} (q L : ℝ) (cfg : Config p d) (S G : Vec d)
    (h : Good cfg) (j : Cube p) (hq : 0 < q) (hr : 0 < cfg.row.radius) (hδ : 0 < cfg.row.speed)
    (hR : R q (cfg.row.radius*cfg.row.speed) ≤ 1/2) (hL : 2 ≤ L)
    {C : ℝ} (hC : 0 ≤ C)
    (hsize : normRow (coefficient p cfg.row.radius cfg.row.speed (R q (cfg.row.radius*cfg.row.speed)) L j) ≤
      C*(cfg.row.radius*cfg.row.speed)/(R q (cfg.row.radius*cfg.row.speed)^2*L)) :
    let table := gridRows q L cfg S G
    let scope := cfg.scope ++ [saved table]
    shiftNorm scope (table j) ≤ (1+2/L^2)*shiftNorm cfg.scope cfg.row + 16*C/L := by
  let table := gridRows q L cfg S G
  let scope := cfg.scope ++ [saved table]
  let r := cfg.row.radius
  let δ := cfg.row.speed
  let R₀ := R q (r*δ)
  let α := retained R₀ (tAt p R₀ j)
  let β := scale p R₀ L j
  let a := coefficient p r δ R₀ L j
  let H := (cfg.row.refs.map (entrySq cfg.scope)).sum
  have hRp : 0 < R₀ := R_pos hq _
  have hG := geometry hRp hR hL j
  have hβ : 0 < β := (scale_bounds hRp hR hL j).1
  have hpos := row_sum_nonneg cfg.scope cfg.row
  have hα := hG.retained_bounds.1
  have hn' : (∑ i, (a i / (V q (r*δ)/(r*scale p R₀ L i)))^2) ≤
      (((2*R₀)^3/δ)* normRow a)^2 := by
    rw [mul_pow, normRow_sq, mul_sum]
    exact sum_le_sum fun i _ => new_column hq hr hδ (scale_bounds hRp hR hL i).1
      (scale_bounds hRp hR hL i).2 (a i)
  have hblock : √(α^2 * H + (∑ i, (a i / (V q (r*δ)/(r*scale p R₀ L i)))^2)) ≤
      α*√H + ((2*R₀)^3/δ)*normRow a := by
    have h1 : 0 ≤ α*√H := by positivity
    have h2 : 0 ≤ ((2*R₀)^3/δ)*normRow a := mul_nonneg (by positivity) (normRow_nn _)
    apply (Real.sqrt_le_iff.mpr ⟨add_nonneg h1 h2, ?_⟩)
    nlinarith [Real.sq_sqrt hpos, hn', mul_nonneg h1 h2,
      show α^2 * H = (α*√H)^2 by rw [mul_pow, Real.sq_sqrt hpos]]
  have hlocal : ((2*R₀)^3/δ)*normRow a/(r*β) ≤ 16*C/L := by
    have hβ2 : R₀/2 ≤ β := hG.radial_bounds.2.2.1
    have hL0 : 0 < L := by linarith
    calc
      _ ≤ ((2*R₀)^3/δ) * (C*(r*δ)/(R₀^2*L))/(r*β) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsize (by positivity)) (by positivity)
      _ = (8*R₀/β)*C/L := by field_simp [show r ≠ 0 from hr.ne', show δ ≠ 0 from hδ.ne']; ring
      _ ≤ _ := by
        have he : 8*R₀/β ≤ 16 := (div_le_iff₀ hβ).mpr (by linarith)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he hC) hL0.le
  change shiftNorm scope (table j) ≤ _
  rw [shiftNorm_sq_sum, row_sum_append q L cfg S G h j]
  change √(α^2 * H + (∑ i, (a i / (V q (r*δ)/(r*scale p R₀ L i)))^2))/(r*β) ≤ _
  calc
    _ ≤ (α*√H + ((2*R₀)^3/δ)*normRow a)/(r*β) :=
      div_le_div_of_nonneg_right hblock (by positivity)
    _ = α/β*shiftNorm cfg.scope cfg.row + ((2*R₀)^3/δ)*normRow a/(r*β) := by
      rw [shiftNorm_sq_sum]
      change _ = α/β*(√H/r) + _
      rw [add_div]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hG.retained_bounds.2
      (by rw [shiftNorm_sq_sum]; positivity)) hlocal

structure ReadyRow {p d : ℕ} (q L : ℝ) (k : ℕ) (scope : Scope p d) (row : Stored p d) : Prop where
  shape : InScope q k row.radius row.speed
  bound : shiftNorm scope row ≤ (1+17*(k:ℝ))*112/L

private theorem shiftNorm_append_old {p d : ℕ} {scope : Scope p d} {row : Stored p d}
    (h : scope.Covers row) (last : Key p → Option (Stored p d)) :
    shiftNorm (scope ++ [last] : Scope p d) row = shiftNorm scope row := by
  rw [shiftNorm_sq_sum, shiftNorm_sq_sum]
  congr 2
  apply List.sum_map_congr
  intro aw hw
  unfold entrySq
  rw [Scope.getRow_append_of_inside scope last aw.1 (Scope.getRow_inside (h aw hw))]

theorem ReadyRow.older {p d k : ℕ} {q L : ℝ} {scope : Scope p d} {row : Stored p d}
    (hn : ReadyRow q L k scope row) (hL : 0 < L) :
    ReadyRow q L (k+1) scope row := by
  refine ⟨.older hn.shape, hn.bound.trans ?_⟩
  apply div_le_div_of_nonneg_right _ hL.le
  push_cast
  linarith

theorem ReadyRow.append_old {p d k : ℕ} {q L : ℝ} {scope : Scope p d} {row : Stored p d}
    (hn : ReadyRow q L k scope row) (h : scope.Covers row)
    (last : Key p → Option (Stored p d)) :
    ReadyRow q L k (scope ++ [last]) row :=
  ⟨hn.shape, by rw [shiftNorm_append_old h last]; exact hn.bound⟩

theorem shiftNorm_root_eq {p d : ℕ} (X Z : Vec d) (i : Clock p) :
    shiftNorm (initialScope X Z) (initialStored X Z i) =
      D (√(1-(Quadrature.node ((2^p)^2) i / 2)^2))
        (rootCoeff p (Quadrature.node ((2^p)^2) i)) (fun _ => 1/2) := by
  rw [shiftNorm_sq_sum, D, normRow]
  simp only [initialStored, List.map_map, Function.comp_def, entrySq]
  change √(((List.finRange ((2^p)^2+1)).map
    (fun j : Clock p => (rootCoeff p (Quadrature.node ((2^p)^2) i) j/(1/2))^2)).sum) / _ = _
  rw [Fin.sum_list]

theorem root_ready {A K s d : ℕ} (P : VisitValidity.Parameters A K s 112)
    (X Z : Vec d) (i : Clock (s*A)) :
    ReadyRow (Precision.q A K) (Precision.bits A K s) 0 (initialScope X Z) (initialStored X Z i) := by
  let p := s*A
  have hp : 1 ≤ p := P.p_pos
  let v := Quadrature.node ((2^p)^2) i
  have hv := QuadratureError.node_mem_unitInterval ((2^p)^2) i
  have hM : 2 ≤ (2^p:ℕ) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have hL : (0:ℝ) < Precision.bits A K s := by
    have h16 : (16:ℝ) ≤ K := by exact_mod_cast P.large
    nlinarith [P.bits_sq]
  have hLM : Precision.bits A K s ≤ (2^p:ℕ) := by
    have hb := Precision.bits_le P.large P.dyadic P.cutoff
    have hm := Nat.pow_le_pow_right (show 0 < K by have := P.large; omega)
      (show 3 ≤ A from P.exponent)
    exact (hb.trans hm).trans_eq (Precision.M₀_dyadic P.dyadic)
  have hGeneric := InitialRow.initial_ready (Precision.q A K) hM (order_gridN p hp)
    hv.1 hv.2 hL (by exact_mod_cast hLM) (show (2:ℝ) ≤ 112 by norm_num)
  refine ⟨hGeneric.scope, ?_⟩
  rw [shiftNorm_root_eq]
  have hd := hGeneric.bound
  let E : Clock p ≃ QuadratureFit.Grid (gridN p) :=
    finCongr (congrArg (fun k => k+1) (order_gridN p hp).symm)
  have he : D (√(1-(Quadrature.node ((2^p)^2) i / 2)^2))
        (rootCoeff p (Quadrature.node ((2^p)^2) i)) (fun _ => 1/2) =
      D (√(1-(Quadrature.node ((2^p)^2) i / 2)^2))
        (InitialRow.coeff (gridN p) (2^p) (Quadrature.node ((2^p)^2) i)) (fun _ => 1/2) := by
    unfold D normRow
    congr 2
    apply Fintype.sum_equiv E
    intro l
    beta_reduce
    rw [rootCoeff_exact hp]
    rfl
  rw [he]
  exact hd

private theorem propagate (L : ℝ) (k : ℕ) (hl : 8*((k:ℝ)+1) ≤ L) :
    (1+2/L^2)*((1 + 17*(k:ℝ))*112/L) + 16*112/L ≤
      (1+17*((k+1:ℕ):ℝ))*112/L := by
  have hn : 0 ≤ (k:ℝ) := by positivity
  have hlp : 0 < L := by linarith
  have hnum : 2*(1 + 17*(k:ℝ)) ≤ L^2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) hl 2]
  push_cast
  field_simp
  nlinarith only [hnum]

theorem grid_ready {A K s d k : ℕ} (P : VisitValidity.Parameters A K s 112) (hA : 18 ≤ A)
    (cfg : Config (s*A) d) (S G : Vec d) (h : Good cfg) (j : Cube (s*A))
    (ready : ReadyRow (Precision.q A K) (Precision.bits A K s) k cfg.scope cfg.row)
    (hk : k+1 < K/2) :
    let table := gridRows (Precision.q A K) (Precision.bits A K s) cfg S G
    let scope := cfg.scope ++ [saved table]
    ReadyRow (Precision.q A K) (Precision.bits A K s) (k+1) scope (table j) := by
  let q := Precision.q A K
  let L : ℝ := Precision.bits A K s
  let τ := cfg.row.radius*cfg.row.speed
  let R₀ := R q τ
  have hL : 8*((k:ℝ)+1) ≤ L := P.bits_step hk
  have hL2 : 2 ≤ L := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  obtain ⟨hq,hq'⟩ := P.q_range
  obtain ⟨hr,hr1,hδ,hτ,_⟩ := ready.shape.bounds hq hq'
  have hRp : 0 < R₀ := R_pos hq _
  have hR : R₀ ≤ 1/2 := (one_step hq hq' (mul_pos hr (by linarith)) hτ).2.1
  have hRlo : q^2 ≤ R₀ := (one_step hq hq' (mul_pos hr (by linarith)) hτ).1
  have hg := geometry hRp hR hL2 j
  obtain ⟨ha,hm⟩ := scheduled_precision P hA hRlo hR
  refine ⟨.grid ready.shape hg.radial_bounds.2.2.1 hg.radial_bounds.2.2.2, ?_⟩
  have hc := grid_shift_bound q L cfg S G h j hq hr (by linarith) hR hL2 (by norm_num)
    (coefficient_bound hr.le hr1 hδ hRp hR hL2 ha hm j)
  exact hc.trans ((add_le_add (mul_le_mul_of_nonneg_left ready.bound (by positivity)) le_rfl).trans
    (propagate L k hL))

structure ReadyConfig {p d : ℕ} (q L : ℝ) (k : ℕ) (cfg : Config p d) : Prop where
  good : Good cfg
  current : ReadyRow q L k cfg.scope cfg.row
  stored : ∀ a row, cfg.scope.getRow a = some row → ReadyRow q L k cfg.scope row

theorem initial_readyConfig {A K s d : ℕ} (P : VisitValidity.Parameters A K s 112)
    (X Z : Vec d) (task : Task) (i : Clock (s*A)) :
    ReadyConfig (Precision.q A K) (Precision.bits A K s) 0 (initialCfg task X Z i) := by
  refine ⟨initialCfg_good X Z task i, root_ready P X Z i, ?_⟩
  intro a row h
  rcases a with ⟨t,key⟩
  cases t with
  | zero =>
    cases key with
    | inl j => exact (by simpa [initialCfg, initialScope, Scope.getRow] using h.symm :
        row = initialStored X Z j) ▸ root_ready P X Z j
    | inr j => simp [initialCfg, initialScope, Scope.getRow] at h
  | succ t => simp [initialCfg, initialScope, Scope.getRow] at h

theorem refer_readyConfig {p d k : ℕ} {q L : ℝ} {cfg cfg' : Config p d} {a : Addr p}
    (h : ReadyConfig q L k cfg) (hr : referCfg cfg a = some cfg') (hL : 0 < L) :
    ReadyConfig q L (k+1) cfg' := by
  unfold referCfg at hr
  cases hs : cfg.scope.getRow a with
  | none => simp [hs] at hr
  | some row =>
    have hg := (referCfg_good h.good hr).1
    simp only [hs, Option.map_some] at hr
    have he : cfg' = { cfg with row := row, path := .reference a :: cfg.path, task := .auxiliary } :=
      (Option.some.inj hr).symm
    subst cfg'
    exact ⟨hg, (h.stored _ _ hs).older hL, fun b x hx => (h.stored b x hx).older hL⟩

theorem output_readyConfig {A K s d k : ℕ} (P : VisitValidity.Parameters A K s 112) (hA : 18 ≤ A)
    (cfg : Config (s*A) d) (S G : Vec d) (i : Clock (s*A))
    (h : ReadyConfig (Precision.q A K) (Precision.bits A K s) k cfg)
    (hk : k+1 < K/2) :
    ReadyConfig (Precision.q A K) (Precision.bits A K s) (k+1)
      (outputCfg cfg (gridRows (Precision.q A K) (Precision.bits A K s) cfg S G) i) := by
  let q := Precision.q A K
  let L : ℝ := Precision.bits A K s
  let table := gridRows q L cfg S G
  let R₀ := R q (cfg.row.radius*cfg.row.speed)
  have hL : 0 < L := by linarith [P.bits_step hk, Nat.cast_nonneg (α:=ℝ) k]
  have hg (j : Cube (s*A)) := grid_ready P hA cfg S G h.good j h.current hk
  refine ⟨output_good q L cfg S G h.good i, ?_, ?_⟩
  · have hs := (hg (outIndex i)).bound
    obtain ⟨hq,hq'⟩ := P.q_range
    obtain ⟨hr,_,hδ,hτ,_⟩ := h.current.shape.bounds hq hq'
    have hR : R₀ ≤ 1/2 := (one_step hq hq' (mul_pos hr (by linarith)) hτ).2.1
    have hRp : 0 < R₀ := R_pos hq _
    have hβ := (out_copy P.p_pos i hRp hR L).1
    refine ⟨?_, hs⟩
    change InScope q (k+1) (cfg.row.radius*scale (s*A) R₀ L (outIndex i)) cfg.row.speed
    rw [hβ]
    exact .output h.current.shape
  · intro a row hr
    let last := saved table
    change (cfg.scope ++ [last] : Scope (s*A) d).getRow a = some row at hr
    by_cases hi : a.1 < cfg.scope.length
    · rw [Scope.getRow_append_of_inside cfg.scope last a hi] at hr
      exact ((h.stored _ _ hr).older hL).append_old (h.good.2 _ _ hr).1 last
    · have hi' : a.1 < (cfg.scope ++ [last]).length :=
        Scope.getRow_inside (by rw [hr]; rfl)
      have ha : a.1 = cfg.scope.length := by simp at hi'; omega
      rcases a with ⟨index,key⟩
      have ha' : index = cfg.scope.length := ha
      subst index
      rw [Scope.getRow_append_index] at hr
      cases key with
      | inl j => simp [last, saved] at hr
      | inr j =>
        have hrow : table j = row := Option.some.inj hr
        rw [← hrow]
        exact hg j

theorem outputWeight_eq {A K s : ℕ} (P : VisitValidity.Parameters A K s 112) :
    ∀ i : Clock (s*A), outputWeight (s*A) i = Quadrature.clenshawCurtis (InitialRow.gridIndex A K) i := by
  intro i
  unfold outputWeight InitialRow.gridIndex
  rw [Precision.M₀_dyadic P.dyadic]

theorem concrete_shift_valid {A K s d k : ℕ} (P : VisitValidity.Parameters A K s 112)
    (cfg : Config (s*A) d)
    (h : ReadyConfig (Precision.q A K) (Precision.bits A K s) k cfg) (hk : k+1 < K/2) :
    shiftNorm cfg.scope cfg.row ≤ 1/4 ∧
    5/8 ≤ endpoint (R (Precision.q A K) (cfg.row.radius*cfg.row.speed))^2 -
      ForceTree.noiseVariance (outputWeight (s*A)) (K/2-(k+2))*shiftNorm cfg.scope cfg.row^2 := by
  let q := Precision.q A K
  let L : ℝ := Precision.bits A K s
  let D₀ := shiftNorm cfg.scope cfg.row
  have hx : 0 < L := by linarith [P.bits_step hk, Nat.cast_nonneg (α:=ℝ) k]
  have hK : (16:ℝ) ≤ K := by exact_mod_cast P.large
  have hcast : (k:ℝ) ≤ K := by exact_mod_cast (show k ≤ K by omega)
  obtain ⟨hq,hq'⟩ := P.q_range
  obtain ⟨hr,_,hδ,hτ,_⟩ := h.current.shape.bounds hq hq'
  have hp := R_pos hq (cfg.row.radius*cfg.row.speed)
  have hu := (one_step hq hq' (mul_pos hr (by linarith)) hτ).2.1
  have hD : D₀ ≤ 1/4 := by
    refine h.current.bound.trans ((div_le_iff₀ hx).mpr ?_)
    have hm := mul_le_mul_of_nonneg_right (show 1+17*(k:ℝ) ≤ 18*K by linarith)
      (show (0:ℝ) ≤ 112 by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left P.upper (show (0:ℝ) ≤ K by linarith), P.bits_sq]
  have huD := pow_le_pow_left₀ (show 0 ≤ D₀ by dsimp only [D₀]; rw [shiftNorm_sq_sum]; positivity) hD 2
  have hvar : ForceTree.noiseVariance (outputWeight (s*A)) (K/2-(k+2)) ≤ 2 := by
    have he : ForceTree.sqMass (outputWeight (s*A)) = ForceTree.sqMass (VisitValidity.weights A K) := by
      unfold ForceTree.sqMass outputWeight VisitValidity.weights
      rw [Fin.sum_univ_eq_sum_range (fun i => Quadrature.clenshawCurtis (((2^(s*A))^2)/2-1) i ^ 2),
        Fin.sum_univ_eq_sum_range (fun i => Quadrature.clenshawCurtis (InitialRow.gridIndex A K) i ^ 2)]
      rw [InitialRow.grid_order P.large P.dyadic P.exponent]
      unfold InitialRow.gridIndex
      rw [Precision.M₀_dyadic P.dyadic]
    have hp' (n : ℕ) : ForceTree.noiseVariance (outputWeight (s*A)) n =
        ForceTree.noiseVariance (VisitValidity.weights A K) n := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [ForceTree.noiseVariance, he, ih]
    rw [hp']
    exact (VisitValidity.variance_bound P _).2
  refine ⟨hD, ?_⟩
  change 5/8 ≤ endpoint (R q (cfg.row.radius*cfg.row.speed))^2 -
    ForceTree.noiseVariance (outputWeight (s*A)) (K/2-(k+2))*D₀^2
  rw [endpoint, sq_sqrt (by nlinarith)]
  nlinarith [mul_le_mul_of_nonneg_right hvar (sq_nonneg D₀)]

/-- A live configuration is one reached through the controller's actual
row builders and reference lookups. Allowing any S and G makes this a
pathwise statement, also covering every possible noise realization. -/
inductive Live (A K s d : ℕ) : ℕ → Config (s*A) d → Prop
  | root (task : Task) (X Z : Vec d) (i : Clock (s*A)) :
      Live A K s d 0 (initialCfg task X Z i)
  | reference {k cfg cfg'} (prev : Live A K s d k cfg) (a : Addr (s*A))
      (h : referCfg cfg a = some cfg') (depth : k+1 < K/2) :
      Live A K s d (k+1) cfg'
  | output {k cfg} (prev : Live A K s d k cfg) (S G : Vec d) (i : Clock (s*A))
      (depth : k+1 < K/2) :
      Live A K s d (k+1) (outputCfg cfg (gridRows (Precision.q A K) (Precision.bits A K s) cfg S G) i)

theorem Live.ready {A K s d k : ℕ} {cfg : Config (s*A) d} (live : Live A K s d k cfg)
    (P : VisitValidity.Parameters A K s 112) (hA : 18 ≤ A) :
    ReadyConfig (Precision.q A K) (Precision.bits A K s) k cfg := by
  have hL : (0:ℝ) < Precision.bits A K s := by
    have hK : (16:ℝ) ≤ K := by exact_mod_cast P.large
    nlinarith [P.bits_sq]
  induction live with
  | root t X Z i => exact initial_readyConfig P X Z t i
  | reference _ _ ha _ ih => exact refer_readyConfig ih ha hL
  | output _ S G i hk ih => exact output_readyConfig P hA _ S G i ih hk

/-- Uniform validity for every concrete shift reached by the traversal.
There is no supplied shift/radius input, no average-over-noise qualifier,
and no abstract coefficient-array norm obligation. -/
theorem Live.shift {A K s d k : ℕ} {cfg : Config (s*A) d} (live : Live A K s d k cfg)
    (hA : 90 ≤ A) (hk : 16 ≤ K) (hdy : K = 2^s) (hcut : A^2 ≤ K) (hd : k+1 < K/2) :
    shiftNorm cfg.scope cfg.row ≤ 1/4 ∧
    5/8 ≤ endpoint (R (Precision.q A K) (cfg.row.radius*cfg.row.speed))^2 -
      ForceTree.noiseVariance (outputWeight (s*A)) (K/2-(k+2))*shiftNorm cfg.scope cfg.row^2 := by
  have P := fixed_parameters hA hk hdy hcut
  exact concrete_shift_valid P cfg (live.ready P (by omega)) hd

end
end ColdStartV13.VisitStorageBridge
