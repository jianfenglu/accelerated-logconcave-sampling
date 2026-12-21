import ColdStartV13.V0806BookPhysicalRead
import ColdStartV13.VisitStackAuxiliaryBPActualRootOriginalBundle
import ColdStartV13.V0806BookSchedule
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0806BookOutputRows
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitController
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots rows_nodup atNode)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitActualStackFullWitness (LiteralChronology)
open ColdStartV13.VisitRootMomentumInverse (primitiveWeight)
open ColdStartV13.VisitShift (endpoint)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackScaledReadRows (ReadIdx)
open ColdStartV13.VisitStackAuxiliaryRawTailRouting (raw_prefix)
open ColdStartV13.VisitStackBookLagStep (rawPrefix)
open ColdStartV13.VisitStackLocalLagLift (mark)
open ColdStartV13.VisitStackBookSourceSmooth (rootLog)
open ColdStartV13.VisitStackPaidRiesz (rootPaid)
open ColdStartV13.VisitStackAuxiliaryCompactCoefficientRoot (rootVec)
open ColdStartV13.VisitStackAuxiliaryBPActualRootView (rootView at_chart)
open ColdStartV13.VisitTerminalActualUpperLaw (pack)
open ColdStartV13.VisitFreshLiteralPair (correction)
open ColdStartV13.VisitCoefficientInitialNativeLag (Matches)
open ColdStartV13.VisitCoefficientFreshRefresh (port)
open ColdStartV13.VisitCoefficientLocalPiolaChart (times)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.V0806BookSchedule (tags clock)
open ColdStartV13.V0806NativeMarkedTape (Direct)
open ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open scoped ENNReal BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "Sₐ" C:max => State d (M (Data.p C) h)

open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitCoefficientInitialPiolaLift (split)
open ColdStartV13.ImplicitRowBlockLift (projectBlock_basis)
open InnerProductSpace
open scoped RealInnerProductSpace

/-- Coordinate in the actual root Riesz covector. This uses no
separate root-residual or thermal-law assumption. -/
private theorem rootCoordinate (M : (X×X)→L[ℝ]ℝ) (k : Bool×Fin d) :
    rootPaid M k.1 k.2=M (split (basisDir k)) := by
  rcases k with ⟨b,j⟩
  cases b
  · have H : inner ℝ (rootPaid M false) (basisDir j)=M (basisDir j,0) := by
      exact toDual_symm_apply
    have hx : split (basisDir (false,j))=(basisDir j,(0:X)) := by
      simp [split,projectBlock_basis]
    rw [hx]
    simpa [basisDir,EuclideanSpace.inner_single_right] using H
  · have H : inner ℝ (rootPaid M true) (basisDir j)=M (0,basisDir j) := by
      exact toDual_symm_apply
    have hx : split (basisDir (true,j))=((0:X),basisDir j) := by
      simp [split,projectBlock_basis]
    rw [hx]
    simpa [basisDir,EuclideanSpace.inner_single_right] using H


/-- Coordinatewise Riesz identity for the root of the actual book.
The incoming array covector may contain any dependence on off-path rows. -/
theorem root_energy (C : Data d) (t : ℝ) (θ : X→X≃ᵐX) (E : Sₐ C≃Sₐ C)
    (f : Sₐ C→ℝ) (y : Sₐ C) :
    let j := slot (p:=C.p) (h:=h) none
    let R := VisitNativeTraceRead.Slots.root j
    let p := ((fderiv ℝ f y).comp R.fill).comp (ContinuousLinearMap.inr ℝ X X)
    let g := mark (fun x=>(θ x).toEquiv) (rootLog (gibbs (scaledPotential C.U C.a)) t θ) (R.pack y) p
    ∑b : Bool,‖rootPaid g b‖^2=‖rootView C t E θ f (pack (E y))‖^2 := by
  intro j R p g
  rw [at_chart]
  conv_lhs =>
    enter [2,b]
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro k _
  apply congrArg (fun v : ℝ=>v^2)
  change rootPaid g b k=_
  exact (rootCoordinate g (b,k)).trans rfl

def rows {p : ℕ} (i : Clock p) (hi : i∈rootIndices p) (l : List (Clock p)) (hl : l.length≤h) :
    Finset (N p h) := ((tags i hi l hl).map Prod.fst).toFinset

/-- All actual ancestral derivative sources of the chronological thermal
density telescope equal the root mark plus the selected output rows'
original measured costs, on each raw realization. No coordinate in the
complement and no unvisited node is charged to the displayed sum. -/
theorem prefix_rows (C : Data d) (i : Clock C.p) (hi : i∈rootIndices C.p)
    (a b : ℝ) (E : Sₐ C≃Sₐ C) (f : Sₐ C→ℝ)
    (θ₀ : X→X≃ᵐX) (h₀ : Matches C ((clock i).val/2) θ₀)
    (θ : N C.p h→X→B≃ᵐB) {l : List (Clock C.p)} {R : Radii l.length} {P : Program X l.length}
    (hTag : LiteralChronology (depth:=h) C.frame i l R P) :
    ∀(hl : l.length≤h),
    (∀k∈tags i hi l hl,let w := k.1
      let hr := radius_bounds C.frame.q_pos C.frame.q_ceil w.val.2.1 (rayPath w.val)
      ∀x z,θ w x z=z+correction C.frame hr.1 hr.2 (boxNode (outIndex k.2)) x z) →
    KnownFibres P →
    (∀z : Input C.p (h+1) d,chart P (rawTrace a b i z l)=obsTrace C.frame C.p1 a b i z l hl) →
    ∀(y : Sₐ C) (m : ReadIdx l.length→X),
    Direct (gibbs (scaledPotential C.U C.a)) R P ((fullSlots i hi l hl).pack y)
      ((fderiv ℝ f y).comp (fullSlots i hi l hl).fill) m →
    ENNReal.ofReal (∑k,‖m k‖^2)=ENNReal.ofReal (‖rootView C ((clock i).val/2) E θ₀ f (pack (E y))‖^2)+
      ∑w∈rows i hi l hl,V0806SignedLocalObserved.cost C w a b (endpoint (C.q^2)) 0 E (θ w) f (E y) := by
  classical
  induction hTag with
  | nil F =>
    intro hl _ _ hfit y m hm
    cases hm with
    | root _ _ τ hτ _ _ =>
      have eq0 : τ=θ₀ := by
        funext x
        apply MeasurableEquiv.ext
        funext v
        obtain ⟨z,hz⟩ := V0806BookPhysicalRead.trace_surj (d:=d) i hi [] hl a b (x,v)
        have hF := congrArg Prod.snd (hfit z)
        have ha : z.1.1=x := congrArg Prod.fst hz
        have hb : comparisonZ a b z=v := congrArg Prod.snd hz
        change F (z.1.1,comparisonZ a b z)=_ at hF
        rw [ha,hb] at hF
        rw [hτ,h₀,show 2*((clock i).val/2)=(clock i).val by ring]
        simpa only [obsTrace,clock,ha,hb] using hF
      subst τ
      simp only [rows,tags,List.map_nil,List.toFinset_nil,Finset.sum_empty,add_zero]
      exact congrArg ENNReal.ofReal (root_energy C _ θ₀ E f y)
  | @append l R P j hTag r hr A B₀ F hR hA hB hParent ih =>
    intro hl hθ hFib hfit y m hm
    let w : N C.p h := atNode i hi l (show l.length<h from hl)
    let hlen := Nat.le_of_succ_le hl
    let S₀ := fullSlots i hi l hlen
    let S₁ := fullSlots i hi (j::l) hl
    have ht₀ : ∀z : Input C.p (h+1) d,chart P (rawTrace a b i z l)=obsTrace C.frame C.p1 a b i z l hlen :=
      fun z=>congrArg Prod.fst (hfit z)
    cases hFib with
    | block hf _ _ _ D hD hDS hDI =>
      cases hm with
      | append _ _ _ _ τ hτ _ _ m₀ hm₀ =>
        have ht (z : Input C.p (h+1) d) :
            τ (center P (chart P (rawTrace a b i z l))) (actualW w.val z,actualG a b w.val z)=
              actualLocalReadout C.frame a b w.val (boxNode (outIndex j)) z := by
          rw [hτ]
          have ht := congrArg Prod.snd (hfit z)
          rw [V0806BookPhysicalRead.input_pair i j l hl a b z] at ht
          exact ht
        have hmatch := V0806BookPhysicalRead.match_last C.frame i j hi l hl (boxNode (outIndex j)) P hf τ a b
          (hParent a b) ht
        have hw := hθ (w,j) List.mem_cons_self
        have he : τ=θ w := by
          funext x
          apply MeasurableEquiv.ext
          funext z
          exact (hmatch x z).trans (hw x z).symm
        have hpre : Direct (gibbs (scaledPotential C.U C.a)) R P (S₀.pack y) ((fderiv ℝ f y).comp S₀.fill) m₀ := by
          rw [←raw_prefix S₀ (slot (some (.inl w))) (slot (some (.inr w))) (fderiv ℝ f y)]
          exact hm₀
        have hp := ih hlen (fun k hk=>hθ k (List.mem_cons_of_mem _ hk)) hf ht₀ y m₀ hpre
        have hlast := V0806BookPhysicalRead.last_cost C i j hi l hl P τ a b
          (endpoint (C.q^2)) 0 E f (hParent a b) y
        have hqa : A/r=endpoint (C.q^2) := by rw [hA,mul_comm r,mul_div_cancel_right₀ _ hr.ne']
        have hqb : B₀/r=0 := by rw [hB,zero_div]
        change ENNReal.ofReal (∑k : ReadIdx l.length ⊕ Option Bool,_) =_
        rw [Fintype.sum_sum_type,ENNReal.ofReal_add (Finset.sum_nonneg (fun k _=>sq_nonneg _))
          (Finset.sum_nonneg (fun k _=>sq_nonneg _))]
        have hRows : rows i hi (j::l) hl=insert w (rows i hi l hlen) := by
          simp only [rows,tags,List.map_cons,List.toFinset_cons,w]
        have hFresh : w∉rows i hi l hlen := by
          intro hw
          have e := List.mem_toFinset.mp hw
          exact (List.nodup_cons.mp (V0806BookSchedule.nodup i hi (j::l) hl)).1 e
        rw [hRows,Finset.sum_insert hFresh]
        change ENNReal.ofReal (∑k,‖m₀ k‖^2)+ENNReal.ofReal (∑k : Option Bool,_) =_
        rw [hp,hqa,hqb,hR]
        dsimp only at hlast
        dsimp only [VisitStackPaidLagPacking.appendMarks,Sum.elim]
        erw [hlast,he]
        ac_rfl

/-- At an arbitrary signed terminal read, the complete list splits into
the paid root and actual output ancestors, and exactly one fresh source
with both manuscript gains. -/
theorem terminal (C : Data d) (i j : Clock C.p) (hi : i∈rootIndices C.p)
    (l : List (Clock C.p)) (hl : l.length+1≤h) (a b : ℝ) (u : VisitLocalReadoutGrowth.UBox)
    (E : Sₐ C≃Sₐ C) (f : Sₐ C→ℝ) (θ₀ : X→X≃ᵐX) (h₀ : Matches C ((clock i).val/2) θ₀)
    (θ : N C.p h→X→B≃ᵐB) (θ₁ : X→B≃ᵐB)
    (R : Radii l.length) (P : Program X l.length) (F : X×B→B)
    (hP : KnownFibres P) (hTag : LiteralChronology (depth:=h) C.frame i l R P) :
    let w := atNode i hi l (by omega)
    let r := radius C.q i l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i l
    let S := fullSlots i hi (j::l) hl
    let g := time C.p (C.q^2) u.2.1
    let s := tilt (C.q^2) C.L u.2.2
    let P₁ := Program.block P (r*g) (r*s) F
    (∀x z,θ₁ x z=z+correction C.frame (radius_bounds C.frame.q_pos C.frame.q_ceil
      w.val.2.1 (rayPath w.val)).1 (radius_bounds C.frame.q_pos C.frame.q_ceil w.val.2.1 (rayPath w.val)).2 u x z) →
    (∀k∈tags i hi l (Nat.le_of_succ_le hl),let v := k.1
      let hv := radius_bounds C.frame.q_pos C.frame.q_ceil v.val.2.1 (rayPath v.val)
      ∀x z,θ v x z=z+correction C.frame hv.1 hv.2 (boxNode (outIndex k.2)) x z) →
    (∀z : Input C.p (h+1) d,VisitMeanForceLeafDirection.leafCenter P z.1.1
      (VisitStackProgramRoutes.unpack (rawTrace a b i z l))=rawCenter C.frame a b i l z) →
    (∀z : Input C.p (h+1) d,chart P₁ (rawTrace a b i z l,actualW w.val z,actualG a b w.val z)=
      (obsTrace C.frame C.p1 a b i z l (Nat.le_of_succ_le hl),actualLocalReadout C.frame a b w.val u z)) →
    ∀(y : Sₐ C) (m : ReadIdx (l.length+1)→X),
    Direct (gibbs (scaledPotential C.U C.a)) (R.append r hr.1) P₁ (S.pack y) ((fderiv ℝ f y).comp S.fill) m →
    ENNReal.ofReal (∑k,‖m k‖^2)=
      (ENNReal.ofReal (‖rootView C ((clock i).val/2) E θ₀ f (pack (E y))‖^2)+
      ∑v∈rows i hi l (Nat.le_of_succ_le hl),
        V0806SignedLocalObserved.cost C v a b (endpoint (C.q^2)) 0 E (θ v) f (E y))+
      V0806SignedLocalObserved.cost C w a b g s E θ₁ f (E y) := by
  intro w r hr S g s P₁ hθ₁ hθ hParent hfit y m hm
  let S₀ := fullSlots i hi l (Nat.le_of_succ_le hl)
  dsimp only [P₁] at hm
  cases hm with
  | append _ _ _ _ τ hτ _ _ m₀ hm₀ =>
    have hmatch := V0806BookPhysicalRead.match_last C.frame i j hi l hl u P hP τ a b hParent
      (fun z=>(hτ (center P (chart P (rawTrace a b i z l))) (actualW w.val z,actualG a b w.val z)).trans
        (congrArg Prod.snd (hfit z)))
    have he : τ=θ₁ := by
      funext x
      apply MeasurableEquiv.ext
      funext z
      exact (hmatch x z).trans (hθ₁ x z).symm
    have hpre : Direct (gibbs (scaledPotential C.U C.a)) R P (S₀.pack y) ((fderiv ℝ f y).comp S₀.fill) m₀ := by
      rw [←raw_prefix S₀ (slot (some (.inl w))) (slot (some (.inr w))) (fderiv ℝ f y)]
      exact hm₀
    have hp := prefix_rows C i hi a b E f θ₀ h₀ θ hTag (Nat.le_of_succ_le hl) hθ hP
      (fun z=>congrArg Prod.fst (hfit z)) y m₀ hpre
    have hlast := V0806BookPhysicalRead.last_cost C i j hi l hl P τ a b g s E f hParent y
    have hqa (c : ℝ) : r*c/r=c := by rw [mul_comm r,mul_div_cancel_right₀ _ hr.1.ne']
    change ENNReal.ofReal (∑k : ReadIdx l.length ⊕ Option Bool,_) =_
    rw [Fintype.sum_sum_type,ENNReal.ofReal_add (Finset.sum_nonneg (fun k _=>sq_nonneg _))
      (Finset.sum_nonneg (fun k _=>sq_nonneg _))]
    change ENNReal.ofReal (∑k,‖m₀ k‖^2)+ENNReal.ofReal (∑k : Option Bool,_) =_
    rw [hp,hqa,hqa]
    dsimp only at hlast
    dsimp only [VisitStackPaidLagPacking.appendMarks,Sum.elim]
    erw [hlast,he]

#print axioms terminal
#print axioms root_energy
#print axioms prefix_rows
end
end ColdStartV13.V0806BookOutputRows

#assert_standard_axioms ColdStartV13.V0806BookOutputRows.terminal
