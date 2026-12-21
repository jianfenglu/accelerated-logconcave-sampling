import ColdStartV13.VisitDecoderTapeLaw

/-!
# Exact decoder-ray Gaussian stage partition

Each stage gets its actual cached Gaussian, the raw shift at its ray node,
and all the raw address slots of that node's reference subtrees. The
partition is fixed by the last (rootward) prefix of output-zero edges.
Neither a Gaussian statement about the adjusted shifts nor any analytic
estimate for the resulting centers is claimed here.
-/
namespace ColdStartV13.VisitDecoderRayTape

open MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitController ColdStartV13.VisitDecoderArithmeticCore
open ColdStartV13.VisitProjectionCache ColdStartV13.VisitDecoderTapeLaw
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open scoped ProbabilityTheory

noncomputable section
variable {p k d : ℕ}

def rayPath (p j : ℕ) : List (Edge p) :=
  List.replicate j (Edge.output 0) ++ [Edge.root (firstRoot p).val]

def frontZeros : List (Edge p)→ℕ
  | .output 0::l => frontZeros l+1
  | _ => 0

def rayStage (a : List (Edge p)) : ℕ :=
  frontZeros a.reverse.tail

theorem frontZeros_replicate (p j : ℕ) :
    frontZeros (List.replicate j (Edge.output (p:=p) 0))=j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [List.replicate_succ,frontZeros,ih]

theorem frontZeros_ref (p j : ℕ) (a : Addr p) (l : List (Edge p)) :
    frontZeros (List.replicate j (.output 0) ++ .reference a :: l)=j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [List.replicate_succ,List.cons_append,frontZeros,ih]

theorem rayStage_ray (p j : ℕ) : rayStage (rayPath p j)=j := by
  simp only [rayPath,rayStage,List.reverse_append,List.reverse_singleton,List.singleton_append,
    List.tail_cons,List.reverse_replicate,frontZeros_replicate]

/-- Every descendant of a ray node's reference child uses that stage's
raw visit slots, even if it takes output edges inside the subtree. -/
theorem rayStage_reference_descendant (p j : ℕ) (a : Addr p) (l : List (Edge p)) :
    rayStage (l ++ Edge.reference a :: rayPath p j)=j := by
  simp only [rayStage,rayPath,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.reverse_replicate,List.nil_append,List.cons_append,List.tail_cons,
    List.append_assoc,frontZeros_ref]

def StageVisit (p : ℕ) (j : ℕ) :=
  {a : List (Edge p)×NoiseRole // rayStage a.1=j}

def BlockSlot (p : ℕ) : Option (Fin k)→Type
  | none => Unit
  | some j => Unit ⊕ StageVisit p j.val

def blockLabel (p : ℕ) : (i : Option (Fin k))→BlockSlot p i→DecoderLabel p k
  | none, _ => .root
  | some j, .inl _ => .ray j
  | some _, .inr a => .visit a.val.1 a.val.2

theorem blockLabel_injective (p k : ℕ) :
    Function.Injective (Sigma.uncurry (blockLabel (k:=k) p)) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  cases i with
  | none =>
    cases j with
    | none => cases u; cases v; rfl
    | some j => rcases v with a|a <;> cases h
  | some i =>
    cases j with
    | none => rcases u with a|a <;> cases h
    | some j =>
      rcases u with a|a <;> rcases v with b|b
      · have hij := DecoderLabel.ray.inj h
        subst j
        cases a; cases b; rfl
      · cases h
      · cases h
      · have ht := DecoderLabel.visit.inj h
        have he : a.val=b.val := Prod.ext ht.1 ht.2
        have hij : i=j := Fin.ext ((a.property.symm.trans
          (congrArg (fun x : List (Edge p)×NoiseRole => rayStage x.1) he)).trans b.property)
        subst j
        exact congrArg (fun v : StageVisit p i.val =>
          (⟨some i,Sum.inr v⟩ : Σ j : Option (Fin k), BlockSlot p j)) (Subtype.ext he)

abbrev GroupedDecoderTape (p k d : ℕ) :=
  (i : Option (Fin k))→BlockSlot p i→Space d

def groupedDecoderTapeLaw (p k d : ℕ) : Measure (GroupedDecoderTape p k d) :=
  Measure.infinitePi fun i : Option (Fin k) =>
    Measure.infinitePi fun _ : BlockSlot p i => stdGaussian (Space d)

def groupDecoderTape (ω : DecoderTape p k d) : GroupedDecoderTape p k d :=
  fun i j => ω (blockLabel p i j)

theorem groupDecoderTape_law (p k d : ℕ) :
    MeasurePreserving (groupDecoderTape (p:=p) (k:=k) (d:=d))
      (decoderTapeLaw p k d) (groupedDecoderTapeLaw p k d) := by
  let A := Σ i : Option (Fin k), BlockSlot p i
  let f (ω : DecoderTape p k d) (a : A) := ω (Sigma.uncurry (blockLabel p) a)
  let curry := MeasurableEquiv.piCurry (fun (i : Option (Fin k)) (_ : BlockSlot p i) => Space d)
  have hf : Measurable f := Measurable.of_eval (fun a => measurable_pi_apply _)
  have hl : (decoderTapeLaw p k d).map f=Measure.infinitePi (fun _ : A => stdGaussian (Space d)) :=
    Measure.map_infinitePi_infinitePi_of_inj (blockLabel_injective p k)
  refine ⟨curry.measurable.comp hf,?_⟩
  change (decoderTapeLaw p k d).map (curry ∘ f)=_
  rw [← Measure.map_map curry.measurable hf,hl]
  exact Measure.infinitePi_map_piCurry (fun _ _ => stdGaussian (Space d))

theorem actual_grouped_decoder_law (p k d : ℕ) :
    MeasurePreserving (groupDecoderTape (p:=p) (k:=k) (d:=d) ∘ readDecoderTape)
      (baseMeasure d) (groupedDecoderTapeLaw p k d) :=
  (groupDecoderTape_law p k d).comp (readDecoderTape_law p k d)

theorem grouped_move (ω : DecoderTape p k d) (j : Fin k) :
    groupDecoderTape ω (some j) (.inl ())=ω (.ray j) := rfl

theorem grouped_shift (ω : DecoderTape p k d) (j : Fin k) :
    groupDecoderTape ω (some j) (.inr ⟨(rayPath p j.val,.shift),rayStage_ray p j.val⟩)=
      ω (.visit (rayPath p j.val) .shift) := rfl

theorem grouped_reference (ω : DecoderTape p k d) (j : Fin k)
    (a : Addr p) (l : List (Edge p)) (r : NoiseRole) :
    groupDecoderTape ω (some j)
      (.inr ⟨(l ++ Edge.reference a :: rayPath p j.val,r),rayStage_reference_descendant p j.val a l⟩)=
      ω (.visit (l ++ Edge.reference a :: rayPath p j.val) r) := rfl

/-- Decoder cache lookup actually fetches the slot at the matching depth,
not just a value at some visited key. -/
theorem decoderCache_get (path : List (Edge p)) (z : Fin k→Vec d) (i : Fin k) :
    cacheRead (List.replicate i.val (.output 0)++path)
      ((decoderPaths path k).zip (List.ofFn z)) = some (z i) := by
  classical
  induction k generalizing path with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [decoderPaths,List.ofFn_succ,List.zip_cons_cons]
      simp [cacheRead]
    · let a := List.replicate j.succ.val (Edge.output (p:=p) 0)++path
      have hn : a ≠ path := by
        intro h
        have hL := congrArg List.length h
        simp only [a,List.length_append,List.length_replicate,Fin.val_succ] at hL
        omega
      have ha : a=List.replicate j.val (.output 0)++(.output 0::path) := by
        simp only [a,Fin.val_succ,List.replicate_add,List.replicate_one,List.append_assoc,
          List.singleton_append]
      change cacheRead a ((decoderPaths path (k+1)).zip (List.ofFn z))=some (z j.succ)
      rw [decoderPaths,List.ofFn_succ,List.zip_cons_cons]
      have hh : cacheRead a ((path,z 0)::
          ((decoderPaths (.output 0::path) k).zip (List.ofFn (fun i => z i.succ)))) =
          cacheRead a ((decoderPaths (.output 0::path) k).zip (List.ofFn (fun i => z i.succ))) := by
        simp [cacheRead,hn]
      rw [hh,ha]
      exact ih (.output 0::path) (fun i => z i.succ) j

theorem exact_ray_cache_input (ω : DecoderTape p k d) (j : Fin k) :
    cacheNoise ((initialDecoderPaths p k).zip ((rayRows p k d).map fun f => f ω))
      (fun a r => (ω (.visit a r)).ofLp) (rayPath p j.val) .physical =
        (groupDecoderTape ω (some j) (.inl ())).ofLp := by
  simp only [cacheNoise,initialDecoderPaths,rayPath,rayRows,List.map_ofFn,
    Function.comp_def,grouped_move,decoderCache_get,Option.getD_some]

end
end ColdStartV13.VisitDecoderRayTape

#print axioms ColdStartV13.VisitDecoderRayTape.actual_grouped_decoder_law
#print axioms ColdStartV13.VisitDecoderRayTape.exact_ray_cache_input
