import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainRayJoin
import ColdStartV13.ClockScheduledPathWords

/-! Coefficients of the real prefix word, zero-padded at its physical
G slots, and the actual last W/G pair. No thermal probability theorem
or alternate chart is required for this deterministic K identity. -/
namespace ColdStartV13.V0808GainLiteralLocalK
open Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.ComparisonPhysicalDraws (Input comparisonZ readBlock)
open ColdStartV13.ComparisonTableTree (Frame radius radius_bounds)
open ColdStartV13.VisitStackArrayRows (Idx idxFinite read)
open ColdStartV13.VisitStackProgramRoutes (unpack)
open ColdStartV13.VisitNativeChronologicalBridge (label label_mem label_injective read_pack packs_position)
open ColdStartV13.VisitStackTapeIso (splitCLM split_pack)
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitGrid (tAt θAt Clock outIndex out_coords time tilt time_bounds tilt_abs)
open ColdStartV13.VisitController (rootIndices)
open ColdStartV13.VisitShift (endpoint radial Geometry)
open ColdStartV13.Quadrature (node)
open ColdStartV13.QuadratureError (node_mem_unitInterval)
open ColdStartV13.VisitLocalReadoutGrowth (UBox)
open ColdStartV13.VisitLocalActualRayEnvelope (actualLocalReadout actualLocalReadout_node actualW actualG boxNode rayPath)
open ColdStartV13.VisitRootMomentumInverse (primitiveWeight actual_initial_momentum_diffeomorphism_three)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout_node rootRayIndex)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledPathWords (rem prefixWord prefix_rem rootWord one_rem addOutput more_rem)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size)
open ColdStartV13.V0808GainPhysicalSlots (atNode fullSlots rows_nodup)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitTerminalRealizeInput (draw realized)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open scoped BigOperators ContDiff ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

def addPair {n : ℕ} (c : Idx n→ℝ) (a b : ℝ) : Idx (n+1)→ℝ
  | .inl k => c k
  | .inr false => a
  | .inr true => b

def prefixCoeff {p : ℕ} (q : ℝ) (i : Clock p) :
    (l : List (Clock p)) → Idx l.length→ℝ
  | [],_ => node ((2^p)^2) i/2
  | _::l,k => addPair (prefixCoeff q i l) (radius q i l*endpoint (q^2)) 0 k

def observed {n : ℕ} (c : Idx n→ℝ) (T : Tape X n) : X :=
  ∑ k,c k • read k (unpack T)

theorem append_mass {n : ℕ} (c : Idx n→ℝ) (a b : ℝ) :
    (∑ k,(addPair c a b k)^2)=(∑ k,(c k)^2)+a^2+b^2 := by
  change (∑ k : Idx n ⊕ Bool,(addPair c a b k)^2)=_
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  simp only [addPair,add_assoc]
  ring

theorem append_observed {n : ℕ} (c : Idx n→ℝ) (a b : ℝ) (T : Tape X n) (O : X×X) :
    observed (addPair c a b) (T,O)=observed c T+a • O.1+b • O.2 := by
  change (∑ k : Idx n ⊕ Bool,addPair c a b k •
    VisitStackArrayRows.read (n:=n+1) k (unpack (n:=n+1) (T,O)))=
      (∑ k,c k • VisitStackArrayRows.read (n:=n) k (unpack T))+a • O.1+b • O.2
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  change (∑ k,c k • VisitStackArrayRows.read (n:=n) k (unpack T))+(b • O.2+a • O.1)=
    (∑ k,c k • VisitStackArrayRows.read (n:=n) k (unpack T))+a • O.1+b • O.2
  abel

theorem prefix_mass (C : Data d) (i : Clock C.p) (l : List (Clock C.p)) :
    1-(∑ k,(prefixCoeff C.q i l k)^2)=rem (prefixWord (Y:=C.Y) (E:=X) C.q i l) := by
  induction l with
  | nil =>
    rw [prefixWord,rootWord,one_rem]
    change 1-(∑ _k : Unit,(node ((2^C.p)^2) i/2)^2)=1-(node ((2^C.p)^2) i/2)^2
    simp
  | cons j l ih =>
    change 1-(∑ k,(addPair (prefixCoeff C.q i l) (radius C.q i l*endpoint (C.q^2)) 0 k)^2)=
      rem (addOutput (q:=C.q) (prefixWord (Y:=C.Y) (E:=X) C.q i l) i l (node ((2^C.p)^2) j))
    rw [append_mass,addOutput,more_rem,←ih]
    ring

theorem prefix_observed (C : Data d) (i : Clock C.p) (l : List (Clock C.p))
    (hl : l.length≤h) (g₁ g₂ : ℝ) (z : Input C.p (h+1) d) :
    z.1.1+observed (prefixCoeff C.q i l) (obsTrace C.frame C.p1 g₁ g₂ i z l hl)=
      rawCenter C.frame g₁ g₂ i l z := by
  induction l with
  | nil =>
    let v := node ((2^C.p)^2) i
    have hA : 90≤C.A := by have := C.hA;omega
    obtain ⟨e,he,hRead,_,_⟩ := actual_initial_momentum_diffeomorphism_three (depth:=h) hA
      C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode v (node_mem_unitInterval _ _)
    let B := comparisonZ g₁ g₂ z-∑ j,primitiveWeight C.p C.p1 v j •
      C.frame.force (ComparisonTableTree.rootRadius C.p j) (C.frame.rootSolve z.1.1 (comparisonZ g₁ g₂ z) j)
    have hB : e z.1.1 (comparisonZ g₁ g₂ z)=B := he _ _
    change z.1.1+(∑ _k : Unit,(v/2) • B)=_
    have hs : (∑ _k : Unit,(v/2) • B)=(v/2) • B := by simp
    rw [hs,←hB]
    have hr : centerRay C.frame g₁ g₂ (rootRayIndex i) z=rawCenter C.frame g₁ g₂ i [] z := by
      simp only [centerRay,rootRayIndex,List.ofFn_zero,rawCenter]
    exact (hRead g₁ g₂ z).symm.trans ((rootReadout_node C.frame g₁ g₂ i z).trans hr)
  | cons j l ih =>
    have hp : l.length≤h := Nat.le_of_succ_le (show l.length+1≤h from hl)
    let w := rayAt i l hp
    let r := radius C.q i l
    let O := actualLocalReadout C.frame g₁ g₂ w (boxNode (outIndex j)) z
    change z.1.1+observed (addPair (prefixCoeff C.q i l) (r*endpoint (C.q^2)) 0)
      (obsTrace C.frame C.p1 g₁ g₂ i z l hp,O)=_
    rw [append_observed,zero_smul,add_zero,←add_assoc,ih hp]
    have hp' : rayPath w=l := rayPath_rayAt i l hp
    have hcw : centerRay C.frame g₁ g₂ w z=rawCenter C.frame g₁ g₂ i l z :=
      centerRay_eq_raw C.frame g₁ g₂ i l hp z
    obtain ⟨hT,hG⟩ := out_coords C.p1 j (C.q^2) C.L
    have hn := (actualLocalReadout_node C.frame g₁ g₂ w (outIndex j) z).symm
    change rawCenter C.frame g₁ g₂ i l z+(r*endpoint (C.q^2)) • O.1=
      C.frame.localSolve r (radius_bounds C.frame.q_pos C.frame.q_ceil i l).1
        (radius_bounds C.frame.q_pos C.frame.q_ceil i l).2 (rawCenter C.frame g₁ g₂ i l z)
        (ComparisonPhysicalDraws.comparisonW (ComparisonTableTree.Frame.nodePath i l) z)
        (ComparisonPhysicalDraws.comparisonG g₁ g₂ (ComparisonTableTree.Frame.nodePath i l) z) (outIndex j)
    simpa only [r,O,hp',hcw,hT,hG,mul_zero,zero_smul,add_zero,
      actualW,actualG,show w.2.1=i from rfl] using hn

theorem exact_padded {m n : ℕ} (s : Slots m n) (hs : s.rows.Nodup)
    (sp : Fin m) (hsp : sp∉s.rows) (b : Idx n→ℝ) :
    ∃ c : Fin m→ℝ,c sp=0 ∧ (∑ j,(c j)^2)=∑ i,(b i)^2 ∧
      ∀ y : State d m,(lift (d:=d) c).adjoint y.2=observed b (s.pack y) := by
  classical
  let f : Idx n ↪ Fin m := ⟨label s,label_injective s hs⟩
  let c := fun j=>∑ i,if f i=j then b i else 0
  have hon (i : Idx n) : c (f i)=b i := by
    simp only [c,f.injective.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hoff (j : Fin m) (h : j∉Finset.univ.map f) : c j=0 := by
    have hneq : ∀ i,f i≠j := fun i hi=>h (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
    simp only [c,hneq,ite_false,Finset.sum_const_zero]
  have hres (v : Fin m→ℝ) : (∑ j,c j*v j)=∑ i,b i*v (f i) := by
    calc
      _ = ∑ j ∈ Finset.univ.map f,c j*v j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        rw [hoff j hj,zero_mul]
      _ = _ := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl (fun i _=>by rw [hon])
  refine ⟨c,hoff sp ?_,?_,?_⟩
  · intro hmem
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hmem
    exact hsp (hi ▸ label_mem s i)
  · simp only [pow_two]
    rw [hres c]
    exact Finset.sum_congr rfl (fun i _=>by rw [hon])
  · intro y
    have hL : (lift (d:=d) c).adjoint y.2=∑ i,b i • readBlock (f i) y.2 := by
      apply PiLp.ext
      intro k
      rw [adjoint_apply_coord,hres]
      change _=(EuclideanSpace.proj (𝕜:=ℝ) k) (∑ i,b i • readBlock (f i) y.2)
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,smul_eq_mul]
      rfl
    refine hL.trans (Finset.sum_congr rfl fun i _=>?_)
    exact congrArg (fun a : X=>b i • a) (read_pack s y i).symm

theorem obs_head (C : Data d) (i : Clock C.p) (l : List (Clock C.p))
    (hl : l.length≤h) (g₁ g₂ : ℝ) (z : Input C.p (h+1) d) :
    (splitCLM l.length (obsTrace C.frame C.p1 g₁ g₂ i z l hl)).1=z.1.1 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have h' : l.length≤h := Nat.le_of_succ_le (show l.length+1≤h from hl)
    change (splitCLM l.length (obsTrace C.frame C.p1 g₁ g₂ i z l h')).1=_
    exact ih h'

/-- K on the literal selected native packed read. The radius comes from
the same original prefix word and the exact appended physical pair. -/
theorem packed (C : Data d) (i : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : l.length<h) (u : UBox) :
    let w := atNode i hi l hl
    let r := radius C.q i l
    let g := time C.p (C.q^2) u.2.1
    let a := tilt (C.q^2) C.L u.2.2
    let ρ := r*radial g a
    let hh : (i::l).length≤h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    let s := fullSlots i hi (i::l) hh
    let sp := Fin.last (physicalCount C.p h+size C.p h)
    ∃ c : Fin (M C.p h)→ℝ,c sp=0 ∧ ρ^2=1-(∑ j,(c j)^2) ∧ 0<ρ ∧
      ∀ (g₁ g₂ : ℝ) (z : Input C.p (h+1) d) (y : State d (M C.p h)),
        let O := actualLocalReadout C.frame g₁ g₂ w.val u z
        s.pack y=(obsTrace C.frame C.p1 g₁ g₂ i z l hl.le,O) →
        y.1+(lift (d:=d) c).adjoint y.2=
          rawCenter C.frame g₁ g₂ i l z+(r*g) • O.1+(r*a) • O.2 := by
  intro w r g a ρ hh s sp
  have hn : s.rows.Nodup := rows_nodup i hi (i::l) hh
  have hsp : sp∉s.rows := by
    intro hmem
    change sp∈(fullSlots i hi (i::l) hh).rows at hmem
    rw [V0808GainPhysicalSlots.rows_eq] at hmem
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hmem
    exact ColdStartV13.VisitStackAuxiliaryFullLabels.not_spare j hj
  let b := addPair (prefixCoeff C.q i l) (r*g) (r*a)
  obtain ⟨c,hoff,hm,hRead⟩ := exact_padded (d:=d) s hn sp hsp b
  have hr := radius_bounds C.frame.q_pos C.frame.q_ceil i l
  have hg := time_bounds C.p (C.q^2) u.2.1.2.1 u.2.1.2.2
  have ha := tilt_abs (R₀:=C.q^2) (L:=(C.L:ℝ))
    (by linarith [C.frame.L_floor]) u.2.2.2.1 u.2.2.2.2
  have hGeom : Geometry (C.q^2) C.L g a :=
    ⟨sq_pos_of_pos C.frame.q_pos,C.frame.q_ceil,C.frame.L_floor,hg.1,hg.2,ha⟩
  have hpos : 0<radial g a := by
    linarith only [hGeom.radial_bounds.2.2.1,sq_pos_of_pos C.frame.q_pos]
  refine ⟨c,hoff,?_,mul_pos hr.1 hpos,?_⟩
  · have hBase : 1-(∑ k,(prefixCoeff C.q i l k)^2)=r^2 :=
      (prefix_mass C i l).trans (prefix_rem C.frame.q_ceil i l)
    have hD : 0≤1-g^2-a^2 := by linarith only [hGeom.radial_bounds.1,sq_nonneg (radial g a)]
    have hSum : (∑ k : Idx ((i::l).length),(b k)^2)=
        (∑ k,(prefixCoeff C.q i l k)^2)+(r*g)^2+(r*a)^2 :=
      append_mass (n:=l.length) (prefixCoeff C.q i l) (r*g) (r*a)
    rw [hm,hSum]
    change (r*Real.sqrt (1-g^2-a^2))^2=_
    rw [mul_pow,Real.sq_sqrt hD,show ∑ k,(prefixCoeff C.q i l k)^2=1-r^2 by linarith only [hBase]]
    ring
  · intro g₁ g₂ z y O hy
    let π : Tape X (l.length+1)→X := fun Z=>(splitCLM (l.length+1) Z).1
    let A := unpack (s.pack y)
    have hPa : s.pack y=VisitStackProgramRoutes.pack y.1 A := packs_position s y
    have hL : π (s.pack y)=y.1 :=
      (congrArg π hPa).trans (congrArg Prod.fst (split_pack (l.length+1) y.1 A))
    have hR : π (s.pack y)=z.1.1 := (congrArg π hy).trans (obs_head C i l hl.le g₁ g₂ z)
    have hHead : y.1=z.1.1 := hL.symm.trans hR
    rw [hRead y,hy,show b=addPair (prefixCoeff C.q i l) (r*g) (r*a) from rfl,append_observed,
      hHead,←add_assoc,←add_assoc,prefix_observed C i l hl.le g₁ g₂ z]

/-- The SAME reinserted original local chart supplies K and full W. -/
theorem actual (C : Data d) (H : C.H=h+1) (i : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : l.length<h) (u : UBox) :
    let w := atNode i hi l hl
    let r := radius C.q i l
    let g := time C.p (C.q^2) u.2.1
    let a := tilt (C.q^2) C.L u.2.2
    let ρ := r*radial g a
    let S := State d (M C.p h)
    let hh : (i::l).length≤h := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    let s := fullSlots i hi (i::l) hh
    let hs := rows_nodup i hi (i::l) hh
    let sp := Fin.last (physicalCount C.p h+size C.p h)
    ∃ (e : Tape X (l.length+1)≃Tape X (l.length+1)) (c : Fin (M C.p h)→ℝ),
      let E := VisitNativeTraceReinsertion.chart s hs e
      ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧ (∀ y : S,(E y).1=y.1) ∧
      (∀ y : S,peek sp (E y)=peek sp y) ∧
      (∀ (y : S) (v : X),E (y+atom sp v)=E y+atom sp v) ∧
      c sp=0 ∧ ρ^2=1-(∑ j,(c j)^2) ∧ 0<ρ ∧
      (∀ (g₁ g₂ : ℝ) (y : S),
        let z := draw g₁ g₂ (pack C.p h d y)
        let O := actualLocalReadout C.frame g₁ g₂ w.val u z
        (E y).1+(lift (d:=d) c).adjoint (E y).2=
          rawCenter C.frame g₁ g₂ i l z+(r*g) • O.1+(r*a) • O.2) ∧
      ∀ {t : ℝ},t∈Icc 0 (1/2)→∀ (choice : C.ClockChoice) (x z : X)
        (y : ArraySpace (Total C.p C.H+1) d) (b : Fin (M C.p h)→ℝ), (∑ k,(b k)^2≤4) →
        ENNReal.ofReal (‖displacement E b (take H (x,y)) z‖^2)≤
          ENNReal.ofReal (C.q⁻¹^100*C.a)*
            weighted t (fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row C t choice x k y z)) := by
  intro w r g a ρ S hh s hs sp
  obtain ⟨e,_,_,_,hE,hI,hX,hsp,hMove,hPack,hW⟩ := V0808GainRayJoin.actual C H i hi l hl u
  obtain ⟨c,h0,hm,hp,hCentre⟩ := packed C i hi l hl u
  refine ⟨e,c,hE,hI,hX,hsp,hMove,h0,hm,hp,?_,hW⟩
  intro g₁ g₂ y
  exact hCentre g₁ g₂ (draw g₁ g₂ (pack C.p h d y)) _ (hPack g₁ g₂ y)

#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainLiteralLocalK.actual
end
end ColdStartV13.V0808GainLiteralLocalK
