import ColdStartV13.VisitDriverReadout

/-! Borel validity of the actual finite visit. Branches and address lookups are
fixed after erasing centers. No assumption on the sign of a Gaussian variance
or on the correctness of the recursive local approximation is used here. -/
namespace ColdStartV13.VisitControllerMeasurable

open MeasureTheory Real
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitScales
open ColdStartV13.Quadrature ColdStartV13.QuadratureFit ColdStartV13.VisitShift
noncomputable section

variable {p d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_fixed_smul {f : Ω→Vec d} (hf : Measurable f) (c : ℝ) :
    Measurable fun x => c • f x := hf.const_smul c

def eraseRow (r : Stored p d) : Stored p d := {r with center := 0}

def eraseScope (s : Scope p d) : Scope p d :=
  s.map fun t a => (t a).map eraseRow

def eraseConfig (c : Config p d) : Config p d :=
  {c with row := eraseRow c.row, scope := eraseScope c.scope}

theorem eraseScope_length (s : Scope p d) : (eraseScope s).length = s.length := by
  simp [eraseScope]

theorem eraseScope_get (s : Scope p d) (a : Addr p) :
    (eraseScope s).getRow a=(s.getRow a).map eraseRow := by
  simp only [Scope.getRow,eraseScope,List.getElem?_map]
  cases s[a.1]? <;> rfl

def rowCenter (o : Option (Stored p d)) : Vec d := (o.map Stored.center).getD 0

structure Stable (f : Ω→Config p d) (c : Config p d) : Prop where
  fixed : ∀ x, eraseConfig (f x)=c
  center : Measurable fun x => (f x).row.center
  lookupCenter : ∀ a, Measurable fun x => rowCenter ((f x).scope.getRow a)

theorem Stable.path {f : Ω→Config p d} {c : Config p d} (h : Stable f c) (x : Ω) :
    (f x).path=c.path := show (eraseConfig (f x)).path = c.path from congrArg Config.path (h.fixed x)

theorem Stable.task {f : Ω→Config p d} {c : Config p d} (h : Stable f c) (x : Ω) :
    (f x).task=c.task := show (eraseConfig (f x)).task = c.task from congrArg Config.task (h.fixed x)

theorem Stable.row {f : Ω→Config p d} {c : Config p d} (h : Stable f c) (x : Ω) :
    eraseRow (f x).row=c.row := congrArg Config.row (h.fixed x)

theorem Stable.radius {f : Ω→Config p d} {c : Config p d} (h : Stable f c) (x : Ω) :
    (f x).row.radius=c.row.radius := show (eraseRow (f x).row).radius = c.row.radius from congrArg Stored.radius (h.row x)

theorem Stable.speed {f : Ω→Config p d} {c : Config p d} (h : Stable f c) (x : Ω) :
    (f x).row.speed=c.row.speed := show (eraseRow (f x).row).speed = c.row.speed from congrArg Stored.speed (h.row x)

theorem Stable.scope {f : Ω→Config p d} {c : Config p d} (h : Stable f c) (x : Ω) :
    eraseScope (f x).scope=c.scope := congrArg Config.scope (h.fixed x)

theorem Stable.length {f : Ω→Config p d} {c : Config p d} (h : Stable f c) (x : Ω) :
    (f x).scope.length=c.scope.length := by
  rw [← h.scope x,eraseScope_length]

theorem Stable.lookup {f : Ω→Config p d} {c : Config p d} (h : Stable f c)
    (x : Ω) (a : Addr p) : (((f x).scope).getRow a).map eraseRow=c.scope.getRow a := by
  rw [← eraseScope_get,h.scope]

theorem Stable.activeRefs {f : Ω→Config p d} {c : Config p d} (h : Stable f c)
    (x : Ω) : activeRefs (f x).row=activeRefs c.row :=
  show VisitController.activeRefs (eraseRow (f x).row)=VisitController.activeRefs c.row from
    congrArg (@VisitController.activeRefs p d) (h.row x)

theorem eraseShift (s : Scope p d) (r : Stored p d) :
    shiftNorm (eraseScope s) (eraseRow r)=shiftNorm s r := by
  let F (t : Scope p d) (aw : Addr p × ℝ) :=
    match t.getRow aw.1 with
    | some referenced => (aw.2 / referenced.speed)^2
    | none => 0
  have he : r.refs.map (F (eraseScope s))=r.refs.map (F s) := by
    apply List.map_congr_left
    intro a _
    unfold F
    rw [eraseScope_get]
    cases s.getRow a.1 <;> rfl
  change √((r.refs.map (F (eraseScope s))).sum) / r.radius =
    √((r.refs.map (F s)).sum) / r.radius
  rw [he]

theorem Stable.shift {f : Ω→Config p d} {c : Config p d} (h : Stable f c) (x : Ω) :
    shiftNorm (f x).scope (f x).row=shiftNorm c.scope c.row := by
  rw [← h.scope x,← h.row x,eraseShift]

theorem Stable.refer_none {f : Ω→Config p d} {c : Config p d} (h : Stable f c)
    {a : Addr p} (ha : c.scope.getRow a=none) (x : Ω) :
    referCfg (f x) a=none := by
  unfold referCfg
  have hx := h.lookup x a
  rw [ha] at hx
  have hn : (f x).scope.getRow a = none := Option.map_eq_none_iff.mp hx
  simp [hn]

def referencedConfig (c : Config p d) (a : Addr p) (r : Stored p d) : Config p d :=
  { c with row := r, path := .reference a :: c.path, task := .auxiliary }

theorem Stable.refer_some {f : Ω→Config p d} {c : Config p d} (h : Stable f c)
    {a : Addr p} {r : Stored p d} (ha : c.scope.getRow a=some r) :
    ∃ g : Ω→Config p d, Stable g (referencedConfig c a r) ∧
      ∀ x, referCfg (f x) a=some (g x) := by
  classical
  have hx (x : Ω) : ∃ b, (f x).scope.getRow a=some b ∧ eraseRow b=r := by
    have he := h.lookup x a
    rw [ha] at he
    cases hg : (f x).scope.getRow a with
    | none => simp [hg] at he
    | some b => exact ⟨b,rfl,by simpa only [hg,Option.map_some,Option.some.injEq] using he⟩
  let g : Ω→Config p d := fun x => referencedConfig (f x) a (hx x).choose
  refine ⟨g, ⟨?_,?_,h.lookupCenter⟩,?_⟩
  · intro x
    change Config.mk (eraseRow (hx x).choose) (eraseScope (f x).scope)
      (.reference a :: (f x).path) .auxiliary = Config.mk r c.scope (.reference a :: c.path) .auxiliary
    rw [(hx x).choose_spec.2,h.scope x,h.path x]
  · convert h.lookupCenter a using 1
    funext x
    change (hx x).choose.center=rowCenter ((f x).scope.getRow a)
    exact (congrArg rowCenter (hx x).choose_spec.1).symm
  · intro x
    change ((f x).scope.getRow a).map (referencedConfig (f x) a)=some (g x)
    exact congrArg (Option.map (referencedConfig (f x) a)) (hx x).choose_spec.1

theorem Stable.grid {f : Ω→Config p d} {c : Config p d} (h : Stable f c)
    (q L : ℝ) (S G : Ω→Vec d) (hS : Measurable S) (hG : Measurable G) (j : Cube p) :
    (∀ x, eraseRow (gridRows q L (f x) (S x) (G x) j)=gridRows q L c 0 0 j) ∧
      Measurable fun x => (gridRows q L (f x) (S x) (G x) j).center := by
  refine ⟨?_,?_⟩
  · intro x
    have hc : c.row.center=0 := (congrArg Stored.center (h.row x)).symm
    have hr : (f x).row.refs=c.row.refs := by
      change (eraseRow (f x).row).refs=c.row.refs
      exact congrArg Stored.refs (h.row x)
    simp [eraseRow,gridRows,h.radius x,h.speed x,h.length x,hc,hr]
  · have he : (fun x => (gridRows q L (f x) (S x) (G x) j).center) =
        fun x => (f x).row.center +
          (tAt p (R q (c.row.radius*c.row.speed)) j / endpoint (R q (c.row.radius*c.row.speed))) • S x +
          (c.row.radius * θAt p (R q (c.row.radius*c.row.speed)) L j) • G x := by
      funext x
      simp only [gridRows,h.radius x,h.speed x]
    rw [he]
    exact (h.center.add (measurable_fixed_smul hS _)).add (measurable_fixed_smul hG _)

theorem Stable.output {f : Ω→Config p d} {c : Config p d} (h : Stable f c)
    (q L : ℝ) (S G : Ω→Vec d) (hS : Measurable S) (hG : Measurable G) (i : Clock p) :
    Stable (fun x => outputCfg (f x) (gridRows q L (f x) (S x) (G x)) i)
      (outputCfg c (gridRows q L c 0 0) i) := by
  have htab (j : Cube p) := (h.grid q L S G hS hG j).1
  let ck (x : Ω) : Key p→Option (Stored p d) :=
    Sum.elim (fun _ => none) (fun j => some (gridRows q L (f x) (S x) (G x) j))
  refine ⟨?_,(h.grid q L S G hS hG (outIndex i)).2,?_⟩
  · intro x
    change Config.mk _ _ (.output i.val :: (f x).path) (f x).task =
      Config.mk _ _ (.output i.val :: c.path) c.task
    rw [Config.mk.injEq]
    refine ⟨?_,?_,congrArg (List.cons (.output i.val)) (h.path x),h.task x⟩
    · have he := htab (outIndex i) x
      cases ht : gridRows q L (f x) (S x) (G x) (outIndex i)
      cases hc : gridRows q L c 0 0 (outIndex i)
      rw [ht,hc] at he
      obtain ⟨ha,hb,_,hd⟩ := Stored.mk.inj he
      simp [eraseRow,outputCfg,ht,h.speed x,← ha,hb,hd]
    · change eraseScope ((f x).scope ++ [ck x]) =
        c.scope ++ [Sum.elim (fun _ => none) (fun j => some (gridRows q L c 0 0 j))]
      unfold eraseScope
      rw [List.map_append]
      change eraseScope (f x).scope ++ [_] = c.scope ++ [_]
      rw [h.scope x]
      congr 2
      funext a
      cases a with
      | inl j => rfl
      | inr j => exact congrArg some (htab j x)
  · intro a
    change Measurable fun x => rowCenter (((f x).scope ++ [ck x]).getRow a)
    rcases lt_trichotomy a.1 c.scope.length with hi | he | ho
    · convert h.lookupCenter a using 1
      funext x
      rw [Scope.getRow_append_of_inside _ _ a (by rw [h.length]; exact hi)]
    · cases a with
      | mk n a' =>
        cases a' with
        | inl j =>
          have heq : (fun x => rowCenter (((f x).scope++[ck x]).getRow (n,Sum.inl j))) =
              fun _ => (0 : Vec d) := by
            funext x
            rw [show n=(f x).scope.length from he.trans (h.length x).symm,
              Scope.getRow_append_index]
            rfl
          rw [heq]
          exact measurable_const
        | inr j =>
          convert (h.grid q L S G hS hG j).2 using 1
          funext x
          rw [show n=(f x).scope.length from he.trans (h.length x).symm,
            Scope.getRow_append_index]
          rfl
    · have heq : (fun x => rowCenter (((f x).scope++[ck x]).getRow a))=fun _ => (0 : Vec d) := by
        funext x
        rw [Scope.getRow_of_outside _ _ (by simpa [h.length] using ho)]
        rfl
      rw [heq]
      exact measurable_const

theorem stable_initial (task : Task) (X Z : Ω→Vec d) (hX : Measurable X) (hZ : Measurable Z)
    (i : Clock p) : Stable (fun x => initialCfg task (X x) (Z x) i) (initialCfg task 0 0 i) := by
  have hrow (i : Clock p) : Measurable fun x => (initialStored (X x) (Z x) i).center :=
    hX.add (measurable_fixed_smul hZ _)
  refine ⟨?_,hrow i,?_⟩
  · intro x
    change Config.mk _ _ [.root i.val] task = Config.mk _ _ [.root i.val] task
    rw [Config.mk.injEq]
    refine ⟨by rw [show (initialCfg task (X x) (Z x) i).row=initialStored (X x) (Z x) i from rfl]; simp [eraseRow,initialStored],?_,rfl,rfl⟩
    change eraseScope (initialScope (X x) (Z x))=initialScope 0 0
    unfold initialScope eraseScope
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
    funext j
    cases j with
    | inl j => simp [eraseRow,initialStored]
    | inr j => rfl
  · rintro ⟨j,a⟩
    cases j with
    | zero =>
      cases a with
      | inl j => exact hrow j
      | inr j => exact measurable_const
    | succ j => exact measurable_const


theorem measurable_accumulate {B : Type*} (xs : List B) (weight : B→ℝ)
    (result : B→Ω→Result d) (hm : ∀ b ∈ xs, Measurable fun x => (result b x).value) :
    Measurable fun x => accumulate (xs.map fun b => (weight b,result b x)) := by
  have aux (acc : Ω→Vec d) (ha : Measurable acc) :
      Measurable fun x => (xs.map fun b => (weight b,result b x)).foldl
        (fun z v => z+v.1 • v.2.value) (acc x) := by
    induction xs generalizing acc with
    | nil => exact ha
    | cons b xs ih =>
      simp only [List.map_cons,List.foldl_cons]
      exact ih (fun v hv => hm v (List.mem_cons_of_mem b hv)) _
        (ha.add (measurable_fixed_smul (hm b List.mem_cons_self) (weight b)))
  exact aux _ measurable_const

theorem visit_value_output_measurable (q L : ℝ) {gradient : Vec d→Vec d}
    (hg : Measurable gradient) {noise : Ω→Noise p d}
    (hn : ∀ path role, Measurable fun x => noise x path role)
    (k : ℕ) {f : Ω→Config p d} {c : Config p d} (h : Stable f c) :
    (Measurable fun x => (visit q L gradient (noise x) k (f x)).value) ∧
      (Measurable fun x => (visit q L gradient (noise x) k (f x)).output.getD 0) := by
  induction k generalizing f c with
  | zero =>
    by_cases hd : c.task=.decode
    · have he (x : Ω) : (visit q L gradient (noise x) 0 (f x)) =
          ⟨0,some (f x).row.center,.stop⟩ := by simp [visit,h.task x,hd]
      simpa only [he,Option.getD_some] using And.intro (measurable_const (a := (0:Vec d))) h.center
    · have he (x : Ω) : (visit q L gradient (noise x) 0 (f x)) =
          ⟨gradient (f x).row.center,none,.gradient⟩ := by simp [visit,h.task x,hd]
      refine ⟨?_,?_⟩
      · rw [show (fun x => (visit q L gradient (noise x) 0 (f x)).value)=
          gradient ∘ (fun x => (f x).row.center) from funext fun x => congrArg Result.value (he x)]
        exact hg.comp h.center
      · rw [show (fun x => (visit q L gradient (noise x) 0 (f x)).output.getD 0)=
          (fun _ => (0 : Vec d)) from funext fun x => congrArg (fun r => r.output.getD 0) (he x)]
        exact measurable_const
  | succ k ih =>
    let G (x : Ω) := readGain (noise x) (f x)
    have hG : Measurable G := by
      have he : G=fun x => readGain (noise x) c := by funext x; simp [G,readGain,h.path x,h.task x]
      rw [he]
      exact hn _ _
    let ref (a : Addr p) (x : Ω) : Result d :=
      ((referCfg (f x) a).map fun v => visit q L gradient (noise x) k v).getD (bad d)
    have hRef (a : Addr p) : Measurable fun x => (ref a x).value := by
      cases hca : c.scope.getRow a with
      | none =>
        have he (x : Ω) : ref a x=bad d := by simp [ref,h.refer_none hca x]
        simpa only [he] using (show Measurable (fun _ : Ω => (bad d).value) from measurable_const)
      | some r =>
        obtain ⟨g,hg',he⟩ := h.refer_some hca
        have heq (x : Ω) : ref a x=visit q L gradient (noise x) k (g x) := by simp [ref,he x]
        simpa only [heq] using (ih hg').1
    let S (x : Ω) :=
      accumulate ((activeRefs (f x).row).map fun aw => (aw.2,ref aw.1 x)) +
        ((f x).row.radius * √((endpoint (R q ((f x).row.radius*(f x).row.speed)))^2 -
          ForceTree.noiseVariance (outputWeight p) k * (shiftNorm (f x).scope (f x).row)^2)) •
          noise x (f x).path .shift
    have hS : Measurable S := by
      have he (x : Ω) : S x =
          accumulate ((activeRefs c.row).map fun aw => (aw.2,ref aw.1 x)) +
            (c.row.radius * √((endpoint (R q (c.row.radius*c.row.speed)))^2 -
              ForceTree.noiseVariance (outputWeight p) k * (shiftNorm c.scope c.row)^2)) •
              noise x c.path .shift := by
        simp only [S,h.activeRefs x,h.radius x,h.speed x,h.shift x,h.path x]
      rw [funext he]
      exact (measurable_accumulate (activeRefs c.row) Prod.snd
        (fun a => ref a.1) (fun a _ => hRef a.1)).add (measurable_fixed_smul (hn c.path .shift)
          (c.row.radius * √((endpoint (R q (c.row.radius*c.row.speed)))^2 -
            ForceTree.noiseVariance (outputWeight p) k * (shiftNorm c.scope c.row)^2)))
    let child (i : Clock p) (x : Ω) := visit q L gradient (noise x) k
      (outputCfg (f x) (gridRows q L (f x) (S x) (G x)) i)
    have hChild (i : Clock p) := ih (h.output q L S G hS hG i)
    by_cases hd : c.task=.decode
    · have he (x : Ω) : (visit q L gradient (noise x) (k+1) (f x)).value=(child 0 x).value := by
        simp [visit,h.task x,hd,child,S,G,ref]
      have ho (x : Ω) : (visit q L gradient (noise x) (k+1) (f x)).output.getD 0=
          (child 0 x).output.getD 0 := by
        simp [visit,h.task x,hd,child,S,G,ref]
      exact ⟨by simpa only [he] using (hChild 0).1,by simpa only [ho] using (hChild 0).2⟩
    · let y (x : Ω) := accumulate ((List.finRange ((2^p)^2+1)).map fun i =>
          (outputWeight p i,child i x))
      have hy : Measurable y :=
        measurable_accumulate _ _ _ (fun i _ => (hChild i).1)
      have he (x : Ω) : (visit q L gradient (noise x) (k+1) (f x)).value =
          if c.task=.auxiliary then y x-c.row.speed⁻¹ • G x else y x := by
        simp [visit,h.task x,hd,y,child,S,G,ref,h.speed x]
      have ho (x : Ω) : (visit q L gradient (noise x) (k+1) (f x)).output.getD 0=(0 : Vec d) := by
        simp [visit,h.task x,hd]
      refine ⟨?_,by simpa only [ho] using (show Measurable (fun _ : Ω => (0 : Vec d)) from measurable_const)⟩
      by_cases ha : c.task=.auxiliary
      · rw [show (fun x => (visit q L gradient (noise x) (k+1) (f x)).value)=
            (fun x => y x-c.row.speed⁻¹ • G x) from funext fun x => by simp [he x,ha]]
        exact hy.sub (measurable_fixed_smul hG c.row.speed⁻¹)
      · rw [show (fun x => (visit q L gradient (noise x) (k+1) (f x)).value)=y from
            funext fun x => by simp [he x,ha]]
        exact hy

theorem physicalTraverse_measurable (q L : ℝ) (k : ℕ) {gradient : Vec d→Vec d}
    (hg : Measurable gradient) {X Z : Ω→Vec d} (hX : Measurable X) (hZ : Measurable Z)
    {noise : Ω→Noise p d} (hn : ∀ path role, Measurable fun x => noise x path role) :
    Measurable fun x => (physicalTraverse q L k (X x) (Z x) gradient (noise x)).value :=
  measurable_accumulate _ _ _ (fun i _ =>
    (visit_value_output_measurable q L hg hn k (stable_initial .physical X Z hX hZ i)).1)

theorem decodeTraverse_measurable (q L : ℝ) (k : ℕ) {gradient : Vec d→Vec d}
    (hg : Measurable gradient) {X Z : Ω→Vec d} (hX : Measurable X) (hZ : Measurable Z)
    {noise : Ω→Noise p d} (hn : ∀ path role, Measurable fun x => noise x path role) :
    Measurable fun x => (decodeTraverse q L k (X x) (Z x) gradient (noise x)).output.getD 0 :=
  (visit_value_output_measurable q L hg hn k (stable_initial .decode X Z hX hZ (firstRoot p))).2


end
end ColdStartV13.VisitControllerMeasurable

#print axioms ColdStartV13.VisitControllerMeasurable.visit_value_output_measurable
