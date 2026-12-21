import ColdStartV13.VisitStackNativeReferenceWitness
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainFullRootRow
import ColdStartV13.V0808GainNativeSpareShift
import ColdStartV13.VisitCoefficientSourceAddresses

/-! At both original root addresses, construct the *actual* Bτ fibre,
including τ=0. Only the scalar root coefficient is read from its
observed position slot. The sealed FullRootRow payment proof is used
at arbitrary τ on that same fibre, not the different τ=1/2 chart. -/
namespace ColdStartV13.V0808GainLiteralRootBook
open Set MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size slot not_spare)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackScaledPath (Program center weightsOk)
open ColdStartV13.VisitStackScaleConjugacy (scaled Radii)
open ColdStartV13.VisitStackActualReferenceProduct (Book)
open ColdStartV13.VisitStackNativeLeaves (Realized)
open ColdStartV13.VisitRootMomentumInverse (primitiveWeight)
open ColdStartV13.VisitStackThermalProgram (Thermal)
open ColdStartV13.VisitStackNativeReadAddress (routed_eq)
open ColdStartV13.VisitStackPhysicalJetField (nativeRead smooth_mono)
open ColdStartV13.VisitNativeChronologicalBridge (selectArray select_pair)
open ColdStartV13.VisitStackPureGlobalFirst (DiscreteH)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram)
open ColdStartV13.VisitStackDiscreteCurvatureUnique (discreteH_unique)
open ColdStartV13.V0808GainPhysicalWCoeff (firstC)
open ColdStartV13.VisitStackArrayRows (fromRows)
open ColdStartV13.VisitStackScalarColumn (colArray)
open ColdStartV13.VisitStackFlatRows (flatten)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (read_keep_root)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitTerminalRealizeInput (draw realized)
open ColdStartV13.VisitTerminalAllNodeTape (B source)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout rootRayIndex)
open ColdStartV13.VisitFiniteRayEnvelope (forceRay)
open ColdStartV13.ComparisonTableTree (radius rootRadius)
open ColdStartV13.ComparisonTableTree.Frame (physicalCenter physicalForce)
open ColdStartV13.ClockScheduledPathRenderer (initialB initialWeight initialWeight_scaled initial_at_node)
open ColdStartV13.VisitController (rootCoeff)
open ColdStartV13.VisitInitialMarkedReadWeights (identityReads)
open ColdStartV13.ComparisonPhysicalDraws (readBlock comparisonZ)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total reads)
open ColdStartV13.ClockScheduledTableAddresses (Root)
open ColdStartV13.Quadrature (node)
open ColdStartV13.QuadratureError (node_mem_unitInterval)
open ColdStartV13.VisitActualPathHessianPrice (pathRead pathRadius)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.VisitCoefficientTableSelection (root_le)
open ColdStartV13.VisitCoefficientSplitArray (keep)
open ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- Read the literal root primitive from its native realization;
the free case avoids eliminating on the numerical equation v/2=τ. -/
private theorem rootFormula (C : Data d) {n : ℕ} {R : Radii n} {P : Program X n}
    (h : Realized C.frame C.p1 R P) :
    match P with
    | .root τ f => ∀ z : X×X,f z=z.2-∑ j,primitiveWeight C.p C.p1 (2*τ) j •
        C.frame.force (rootRadius C.p j) (C.frame.rootSolve z.1 z.2 j)
    | .block .. => True := by
  cases h with
  | root v hv f hf =>
    intro z
    rw [show 2*(v/2)=v by ring]
    exact hf z
  | append => trivial

/-- Continuous (including zero) and grid initial roots retain the
original one-row Book on their already chosen ambient chart. -/
def RootMaterial (C : Data d) (E : State d (M C.p h)≃State d (M C.p h))
    (c : Fin (M C.p h)→ℝ) (τ : ℝ) : Prop :=
  let s : Slots (M C.p h) 0 := .root (slot (p:=C.p) (h:=h) none)
  let hs : s.rows.Nodup := List.nodup_singleton _
  ∃ (b : X×X→X) (e : Tape X 0≃Tape X 0),
    let P : Program X 0 := .root τ b
    E=VisitNativeTraceReinsertion.chart s hs e ∧ weightsOk (scaled .root P) ∧
    ContDiff ℝ 3 e ∧ τ∈Icc (0:ℝ) (1/2) ∧
    (∀ z : X×X,b z=z.2-∑ j,primitiveWeight C.p C.p1 (2*τ) j •
      C.frame.force (rootRadius C.p j) (C.frame.rootSolve z.1 z.2 j)) ∧
    (∀ y : State d (M C.p h),center P (s.pack y)=y.1+(lift (d:=d) c).adjoint y.2) ∧
    (∀ μ : Measure X,∃ j,Book μ (.root : Radii 0) P (Real.sqrt (1-τ^2)) e j)

set_option maxHeartbeats 800000 in
theorem actual (C : Data d) (H : C.H=h+1)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice) (i : Option (Root C.p)) :
    let S := State d (M C.p h)
    let Y := ArraySpace (Total C.p C.H+1) d
    let j := i.elim none (VisitCoefficientSourceAddresses.root C)
    let r := pathRadius (C.w t u j).d
    let sp := Fin.last (physicalCount C.p h+size C.p h)
    ∃ (E : S≃S) (c : Fin (M C.p h)→ℝ),
      let D := (lift (d:=d) c).adjoint
      RootMaterial C E c (i.elim t (fun k=>node ((2^C.p)^2) k.val/2)) ∧ ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧ (∀ y : S,(E y).1=y.1) ∧
      (∀ y : S,peek sp (E y)=peek sp y) ∧
      (∀ (y : S) (a : X),E (y+atom sp a)=E y+atom sp a) ∧
      c sp=0 ∧ r^2=1-(∑ j,(c j)^2) ∧ 0<r ∧ r≤1 ∧
      (∀ (x : X) (y : Y),(E (take H (x,y))).1+D (E (take H (x,y))).2=
        pathRead x (C.w t u j).d (C.obs t u j x) (keep y)) ∧
      ∀ (x z : X) (y : Y) (v : Fin (M C.p h)→ℝ), (∑ j,(v j)^2≤4) →
        ENNReal.ofReal (‖displacement E v (take H (x,y)) z‖^2)≤
          ENNReal.ofReal (C.q⁻¹^100*C.a)*
            weighted t (fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row C t u x k y z)) := by
  intro S Y j r sp
  let τ := i.elim t (fun k=>node ((2^C.p)^2) k.val/2)
  have hτ : τ∈Icc (0:ℝ) (1/2) := by
    cases i with
    | none => exact ht
    | some k =>
      change node ((2^C.p)^2) k.val/2 ∈ Icc (0:ℝ) (1/2)
      have hv := node_mem_unitInterval ((2^C.p)^2) k.val
      exact ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hRτ : r=Real.sqrt (1-τ^2) := by
    cases i with
    | none =>
      change Real.sqrt (1-∑ _i : Fin 1,t^2)=Real.sqrt (1-t^2)
      simp
    | some k => exact (VisitCoefficientSourceAddresses.root_at C t u k 0 0).1
  let k := slot (p:=C.p) (h:=h) none
  have hA : 90≤C.A := by have := C.hA;omega
  let μ := gibbs (scaledPotential C.U C.a)
  obtain ⟨b,e,hReal,hFib,hSmooth,hWeight,hMixed,heD,heI,he,hRead⟩ :=
    V0808GainPhysicalRootFibre.actual (depth:=h) hA C.k16 rfl C.cut
      C.hk C.hsc C.hU C.hlip C.x₀ C.hmode τ hτ
  let P : Program X 0 := .root τ b
  let s : Slots (M C.p h) 0 := .root k
  let hs : s.rows.Nodup := List.nodup_singleton _
  let E : S≃S := VisitNativeTraceReinsertion.chart s hs e
  have hJets := VisitTraceExtension.parallelChart_jets
    (s.pack (d:=d)) s.fill (pack_fill s hs) e heD heI
  have hPacked (y : S) : s.pack (E y)=e (s.pack y) := read_write s hs y (e (s.pack y))
  have hcap := (VisitStackScheduledRoutedBudget.actual_budget hA C.k16 rfl C.cut (by omega : 0≤C.k)).1
  obtain ⟨Q,hQ,hFirst⟩ :=
    VisitStackWholeNativeW.all_rows hA C.k16 rfl C.cut C.hk C.hU C.hsc C.hlip
      C.x₀ C.hmode .root P (smooth_mono (by norm_num) P hSmooth) hReal trivial hWeight hMixed hcap
  obtain ⟨Q₀,hQ₀,hNonneg,_⟩ := VisitStackPureGlobalFirst.native_first hA C.k16 rfl C.cut C.hk C.hU C.hsc C.hlip
    C.x₀ C.hmode .root P (smooth_mono (by norm_num) P hSmooth) hReal
  have hEqQ := discreteH_unique C.frame μ hQ₀ hQ
  subst Q₀
  have hCanon : DiscreteH C.frame μ .root (fun a z=>initialGram C.frame μ a z z) := .root
  have hPort (y : S) :
      rootReadout C.frame 0 0 (2*τ) (draw 0 0 (pack C.p h d y))=y.1+τ • peek k (E y) := by
    let z := draw 0 0 (pack C.p h d y)
    have hz : comparisonZ 0 0 z=(s.pack y).2 :=
      congrArg (fun a : B C.p h d=>a.1.2) (realized 0 0 (pack C.p h d y))
    have hraw := hRead 0 0 z
    change rootReadout C.frame 0 0 (2*τ) z=y.1+τ • (e (y.1,comparisonZ 0 0 z)).2 at hraw
    rw [hz] at hraw
    have hy := congrArg (fun a : Tape X 0=>a.2) (hPacked y)
    change peek k (E y)=(e (s.pack y)).2 at hy
    rw [hy]; exact hraw
  have hX (y : S) : (E y).1=y.1 := by
    have hy := congrArg (fun w : Tape X 0=>w.1) (hPacked y)
    change (E y).1=(e (s.pack y)).1 at hy
    rw [hy,he]
    rfl
  have hOff : sp∉s.rows := by
    change sp∉[k]
    intro h
    exact not_spare none (List.mem_singleton.mp h).symm
  obtain ⟨hSp,hShift⟩ := V0808GainNativeSpareShift.chart_spare s hs e sp hOff
  let c := fun a : Fin (M C.p h)=>if a=k then τ else 0
  have hcs : c sp=0 := by
    have hus : sp≠k := (not_spare none).symm
    simp [c,hus]
  have hcMass : (∑ a,(c a)^2)=τ^2 := by
    unfold c
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hb
      simp [hb]
    · simp
  have hAdj (y : S) : (lift (d:=d) c).adjoint y.2=τ • peek k y := by
    ext a
    simp only [adjoint_apply_coord,c,PiLp.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · change (if k=k then τ else 0)*y.2 (k,a)=τ*(peek k y) a
      exact congrArg (fun r : ℝ=>r*y.2 (k,a)) (ite_eq_left (rfl : k=k))
    · intro j _ hb
      simp [hb]
    · simp
  have hPos : 0<1-τ^2 := by
    nlinarith only [hτ.1,hτ.2,mul_nonneg hτ.1 (sub_nonneg.mpr hτ.2)]
  have hOne : r≤1 := by
    rw [hRτ]
    exact Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg τ))
  have hMat : RootMaterial C E c τ := by
    refine ⟨b,e,rfl,hWeight,heD,hτ,rootFormula C hReal,?_,?_⟩
    · intro y
      change y.1+τ • peek k y=y.1+(lift (d:=d) c).adjoint y.2
      rw [hAdj]
    · intro μ
      have hT : Thermal (.root : Radii 0) P (Real.sqrt (1-τ^2)) := Thermal.root τ hτ b
      obtain ⟨c₀,J,hc₀,_,_,hD,_⟩ := VisitStackNativeDetBook.product P hFib
      obtain ⟨j,hJ⟩ := VisitStackActualReferenceProduct.of_native (μ:=μ) hT hD
      have hEq : c₀=e := Equiv.ext (fun y=>(hc₀ y).trans (he y).symm)
      exact ⟨j,hEq ▸ hJ⟩
  refine ⟨E,c,hMat,hJets.1,hJets.2,hX,hSp,hShift,hcs,?_,hRτ.symm ▸ Real.sqrt_pos.mpr hPos,hOne,?_,?_⟩
  · rw [hcMass,hRτ,Real.sq_sqrt hPos.le]
  · intro x y
    let raw := take H (x,y)
    let z := draw 0 0 (pack C.p h d raw)
    have hZ : comparisonZ 0 0 z=readBlock (0:Fin (Total C.p C.H)) (keep y) := by
      let y' : ArraySpace (Total C.p (h+1)+1) d := (congrArg (fun j=>Total C.p j+1) H) ▸ y
      have h0 := read_keep_root (p:=C.p) (h:=h) y'
      have hCast (n : ℕ) (hn : n=h+1) (a : ArraySpace (Total C.p n+1) d) :
          readBlock (0:Fin (Total C.p n)) (keep a)=
            readBlock 0 ((congrArg (fun j=>Total C.p j+1) hn) ▸ a) := by
        subst n
        exact VisitCoefficientFreshPhysicalCenter.keep_block 0 a
      have hb := congrArg (fun a : B C.p h d=>a.1.2) (realized 0 0 (pack C.p h d raw))
      exact hb.trans (h0.trans (hCast C.H H y).symm)
    have hForce (i : VisitGrid.Clock C.p) :
        forceRay C.frame 0 0 (rootRayIndex i) z=
          C.frame.force (rootRadius C.p i) (C.frame.rootSolve x (comparisonZ 0 0 z) i) := by
      simp only [forceRay,rootRayIndex,List.ofFn_zero,physicalForce,physicalCenter,radius,
        List.length_nil,pow_zero,mul_one]
      rfl
    have htEq : 2*τ/2=τ := by ring
    have hDirect : rootReadout C.frame 0 0 (2*τ) z=
        x+τ • initialB C.frame (reads C.p C.H d) (2*τ) (x,keep y) := by
      simp only [rootReadout,hForce,htEq,hZ,initialB,reads,smul_add,
        Finset.smul_sum,←add_assoc]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      have hScalar : τ*initialWeight C.p (2*τ) k=rootCoeff C.p (2*τ) k :=
        (congrArg (fun v : ℝ=>v*initialWeight C.p (2*τ) k) htEq.symm).trans
          (initialWeight_scaled C.p (2*τ) k)
      rw [smul_smul,hScalar]
    change (E raw).1+(lift (d:=d) c).adjoint (E raw).2=_
    rw [hX raw,hAdj (E raw),←hPort raw,hDirect]
    cases i with
    | none =>
      change x+t • initialB C.frame (reads C.p C.H d) (2*t) (x,keep y)=
        x+∑ _i : Fin 1,t • initialB C.frame (reads C.p C.H d) (2*t) (x,keep y)
      rw [Fin.sum_univ_one]
    | some k =>
      change x+(node ((2^C.p)^2) k.val/2) • initialB C.frame (reads C.p C.H d)
        (2*(node ((2^C.p)^2) k.val/2)) (x,keep y)=_
      rw [show 2*(node ((2^C.p)^2) k.val/2)=node ((2^C.p)^2) k.val by ring]
      exact (initial_at_node C.frame (reads C.p C.H d) (x,keep y) k.val).trans
        (VisitCoefficientSourceAddresses.root_at C t u k x (keep y)).2.symm
  · intro x z y v hv
    let raw := take H (x,y)
    let T := fun a=>ENNReal.ofReal (VisitCoefficientRetainedRows.row C t u x a y z)
    let W := displacement E v raw z
    let zz := draw 0 0 (pack C.p h d raw)
    have hB : initialGram C.frame μ (zz.1.1,comparisonZ 0 0 zz) z z =
        ∑ i : Root C.p,VisitCoefficientRetainedRows.row C t u x (VisitCoefficientSourceAddresses.root C i) y z :=
      VisitStackOriginalInitialCurvatureBank.actual C H t u 0 0 x z y
    have hz : comparisonZ 0 0 zz=(s.pack raw).2 :=
      congrArg (fun a : B C.p h d=>a.1.2) (realized 0 0 (pack C.p h d raw))
    have hSelect := congrArg (fun a : X×X=>a.2) (select_pair s raw.1 raw.2)
    change (s.pack raw).2=selectArray s raw.2 at hSelect
    have hN : nativeRead .root P (raw.1,selectArray s raw.2)=(zz.1.1,comparisonZ 0 0 zz) := by
      rw [routed_eq]
      change (raw.1,selectArray s raw.2)=(zz.1.1,comparisonZ 0 0 zz)
      exact Prod.ext rfl (hSelect.symm.trans hz.symm)
    have hBank : ENNReal.ofReal (Q (nativeRead .root P (raw.1,selectArray s raw.2)) z)≤weighted t T := by
      rw [hN,discreteH_unique C.frame μ hQ hCanon]
      change ENNReal.ofReal (initialGram C.frame μ (zz.1.1,comparisonZ 0 0 zz) z z)≤weighted t T
      rw [hB,ENNReal.ofReal_sum_of_nonneg (fun a _=>VisitCoefficientRetainedRows.nonneg C ht u _ _ _ _)]
      exact root_le C t T
    let v₀ := fromRows (fun j=>v (VisitNativeChronologicalBridge.label s j))
    let A := Q (nativeRead .root P (raw.1,selectArray s raw.2)) z
    have hF : 0≤firstC C.q C.a 0 := by unfold firstC; have := C.pars.1; positivity
    have hn : 0≤A := hNonneg _ _
    have hRaw := hFirst raw.1 (selectArray s raw.2) z v₀
    change ‖flatten (d:=d) (VisitStackPhysicalJetField.liftField P (colArray v₀ z)
      (raw.1,selectArray s raw.2))‖^2≤firstC C.q C.a 0*‖v₀‖^2*A at hRaw
    have hW : ‖W‖^2≤firstC C.q C.a 0*(∑j,(v j)^2)*A :=
      (V0808GainPhysicalTrace.norm_eq s hs P e he heD heI raw v z).trans_le
        (hRaw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (V0808GainPhysicalTrace.restrict_sq s v) hF) hn))
    apply V0808GainPhysicalWCoeff.absorb C (Nat.zero_le _) (Finset.sum_nonneg (fun j _=>sq_nonneg (v j))) hv
      (weighted t T) hW
    simpa only [Nat.zero_add,Nat.cast_one,one_mul] using hBank

#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainLiteralRootBook.actual
end
end ColdStartV13.V0808GainLiteralRootBook
