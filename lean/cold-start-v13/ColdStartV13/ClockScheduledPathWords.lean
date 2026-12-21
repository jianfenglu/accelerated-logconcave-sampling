import ColdStartV13.ClockScheduledPathRenderer
/-! Literal ancestral observation words: unchanged rows have zero gain and
may be removed. Each word carries its exact finite scalar coefficient array. -/
namespace ColdStartV13.ClockScheduledPathWords
open Set MeasureTheory
open ColdStartV13.Quadrature ColdStartV13.QuadratureError ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitShift ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledTableAddresses
noncomputable section
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {p H : ℕ} {q L : ℝ}

structure Word (p : ℕ) (Y E : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  size : ℕ
  d : Fin size→ℝ
  slots : Fin size→Slot p Y E

variable (F : Frame p q L E) (R : Reads p Y E)
def one (d : ℝ) (s : Slot p Y E) : Word p Y E := ⟨1,fun _ => d,fun _ => s⟩
def more (w : Word p Y E) (g : ℝ) (s : Slot p Y E) : Word p Y E :=
  ⟨w.size+1, Fin.cases g w.d, Fin.cases s w.slots⟩
def rem (w : Word p Y E) : ℝ := 1-∑ i,(w.d i)^2
def read (w : Word p Y E) (z : E×Y) : E := z.1+∑ i,w.d i • render F R (w.slots i) z
omit [CompleteSpace E] in
theorem one_rem (d : ℝ) (s : Slot p Y E) : rem (one d s)=1-d^2 := by
  change 1-(∑ _i : Fin 1,d^2)=_
  simp
omit [CompleteSpace E] in
theorem more_rem (w : Word p Y E) (g : ℝ) (s : Slot p Y E) :
    rem (more w g s)=rem w-g^2 := by
  change 1-(∑ i : Fin (w.size+1),(Fin.cases (motive:=fun _=>ℝ) g w.d i)^2)=_
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero,Fin.cases_succ,rem]
  ring
theorem one_read (d : ℝ) (s : Slot p Y E) (z : E×Y) :
    read F R (one d s) z=z.1+d • render F R s z := by
  change z.1+(∑ _i : Fin 1,d • render F R s z)=_
  simp
theorem more_read (w : Word p Y E) (g : ℝ) (s : Slot p Y E) (z : E×Y) :
    read F R (more w g s) z=read F R w z+g • render F R s z := by
  change z.1+(∑ i : Fin (w.size+1),Fin.cases (motive:=fun _=>ℝ) g w.d i • render F R (Fin.cases s w.slots i) z)=_
  rw [Fin.sum_univ_succ]
  simp only [read,Fin.cases_zero,Fin.cases_succ]
  abel

def rootWord (i : Clock p) : Word p Y E :=
  one (node ((2^p)^2) i/2) (.initial (node ((2^p)^2) i))
def addOutput (w : Word p Y E) (i : Clock p) (h : List (Clock p)) (u : ℝ) : Word p Y E :=
  more w (radius q i h*endpoint (q^2)) (.localW i h u 1 (1/2))
def addCube (w : Word p Y E) (i : Clock p) (h : List (Clock p)) (b : Cube p) : Word p Y E :=
  let u := node ((2^p)^2) b.1
  let v := node (2^p) b.2.1
  let z := node (2^p) b.2.2
  more (more w (radius q i h*tAt p (q^2) b) (.localW i h u v z))
    (radius q i h*θAt p (q^2) L b) (.localG i h u z)
def prefixWord (q : ℝ) (i : Clock p) : List (Clock p)→Word p Y E
  | [] => rootWord i
  | j::h => addOutput (q:=q) (prefixWord q i h) i h (node ((2^p)^2) j)

omit [CompleteSpace E] in
theorem root_rem (i : Clock p) : rem (rootWord (E:=E) (Y:=Y) i)=(rootRadius p i)^2 := by
  rw [rootWord,one_rem,rootRadius,Real.sq_sqrt]
  have h := node_mem_unitInterval ((2^p)^2) i
  nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2)]

omit [CompleteSpace E] in
theorem output_rem (w : Word p Y E) (i : Clock p) (h : List (Clock p)) (u : ℝ)
    (hq : q^2≤1/2) (hw : rem w=(radius q i h)^2) :
    rem (addOutput (q:=q) w i h u)=(radius q i h*q^2)^2 := by
  rw [addOutput,more_rem,hw,mul_pow,endpoint,Real.sq_sqrt]
  · ring
  · have h' := sq_nonneg (q^2)
    nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hq)]

omit [CompleteSpace E] in
theorem prefix_rem (hq : q^2≤1/2) (i : Clock p) (h : List (Clock p)) :
    rem (prefixWord (Y:=Y) (E:=E) q i h)=(radius q i h)^2 := by
  induction h with
  | nil => simpa only [prefixWord,radius,List.length_nil,pow_zero,mul_one] using root_rem (Y:=Y) (E:=E) i
  | cons j h ih =>
    rw [prefixWord,output_rem _ _ _ _ hq ih]
    simp only [radius,List.length_cons,pow_succ,mul_assoc]

omit [CompleteSpace E] in
include F in
theorem cube_rem (w : Word p Y E) (i : Clock p) (h : List (Clock p)) (b : Cube p)
    (hw : rem w=(radius q i h)^2) :
    rem (addCube (q:=q) (L:=L) w i h b)=(radius q i h*scale p (q^2) L b)^2 := by
  unfold addCube
  rw [more_rem,more_rem,hw]
  have hgeom := (geometry (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor b).radial_bounds.1
  change _ = (radius q i h*radial (tAt p (q^2) b) (θAt p (q^2) L b))^2
  simp only [mul_pow,hgeom]
  ring

theorem prefix_read (hp : 1≤p) (i : Clock p) (h : List (Clock p)) (xy : E×Y) :
    read F R (prefixWord q i h) xy=(inputs F R i h xy).1 := by
  induction h with
  | nil => exact (one_read F R _ _ xy).trans (initial_at_node F R xy i)
  | cons j h ih =>
    rw [prefixWord,addOutput,more_read,ih]
    have hh := actual_local_grid_center F R xy i h (outIndex j)
    obtain ⟨ht,ha⟩ := out_coords hp j (q^2) L
    have hLast : node (2^p) (outIndex j).2.1=1 := last_node p
    have hMid : node (2^p) (outIndex j).2.2=1/2 := mid_node hp
    have hb := hh
    dsimp only at hb
    rw [ht,ha,hLast,hMid,mul_zero,zero_smul,add_zero] at hb
    exact hb

theorem cube_read (hp : 1≤p) (i : Clock p) (h : List (Clock p)) (b : Cube p) (xy : E×Y) :
    let a := inputs F R i h xy
    let hr := radius_bounds F.q_pos F.q_ceil i h
    read F R (addCube (q:=q) (L:=L) (prefixWord q i h) i h b) xy =
      F.localSolve (radius q i h) hr.1 hr.2 a.1 a.2.1 a.2.2 b := by
  intro a hr
  rw [addCube,more_read,more_read,prefix_read F R hp]
  exact actual_local_grid_center F R xy i h b

def row (q L t : ℝ) (u : Root p→Prefix p H→ℝ) : Option (Discrete p H)→Word p Y E
  | none => one t (.initial (2*t))
  | some none => one (1/2) .endpoint
  | some (some (i,none)) => rootWord i.val
  | some (some (i,some (a,none))) => prefixWord q i.val (List.ofFn a.2)
  | some (some (i,some (a,some none))) =>
    addOutput (q:=q) (prefixWord q i.val (List.ofFn a.2)) i.val (List.ofFn a.2) (u i a)
  | some (some (i,some (a,some (some j)))) =>
    addCube (q:=q) (L:=L) (prefixWord q i.val (List.ofFn a.2)) i.val (List.ofFn a.2) j

omit [CompleteSpace E] in
include F in
theorem row_nonzero (t : ℝ) (ht₀ : 0≤t) (ht₁ : t≤1/2) (u : Root p→Prefix p H→ℝ)
    (j : Option (Discrete p H)) : 0<rem (row (E:=E) (Y:=Y) q L t u j) := by
  rcases j with _|j
  · rw [row,one_rem]; nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr ht₁)]
  rcases j with _|⟨i,a⟩
  · rw [row,one_rem];norm_num
  rcases a with _|⟨a,m⟩
  · rw [row,root_rem]; exact sq_pos_of_pos (rootRadius_bounds p i.val).1
  let h := List.ofFn a.2
  have hr := (radius_bounds F.q_pos F.q_ceil i.val h).1
  have hw := prefix_rem (E:=E) (Y:=Y) F.q_ceil i.val h
  rcases m with _|m
  · rw [row];exact hw.symm ▸ sq_pos_of_pos hr
  rcases m with _|j
  · rw [row,output_rem _ _ _ _ F.q_ceil hw];exact sq_pos_of_pos (mul_pos hr (sq_pos_of_pos F.q_pos))
  · rw [row,cube_rem F _ _ _ _ hw];exact sq_pos_of_pos (mul_pos hr (scale_bounds (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor j).1)

end
end ColdStartV13.ClockScheduledPathWords
