import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainLiteralRootBook
import ColdStartV13.V0808GainLiteralEnteringBook
import ColdStartV13.V0808GainLiteralLocalBookAddress
import ColdStartV13.V0808GainEndpointStarMaterial
import ColdStartV13.VisitCoefficientSourceAddresses

/-! A single deterministic physical selector over the original
optional coefficient addresses. Every leaf uses an actual native
constructor, with the affine center of its own original scheduled word. -/
namespace ColdStartV13.V0808GainAllChartBook
open Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total reads)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M N size)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement)
open ColdStartV13.VisitCoefficientSplitArray (keep)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.VisitActualPathHessianPrice (pathRead pathRadius)
open ColdStartV13.ComparisonTableTree (radius rootRadius)
open ColdStartV13.ClockScheduledPathRenderer (inputs)
open ColdStartV13.VisitCoefficientSourceAddresses (prefixAddr prefix_at root_at)
open ColdStartV13.VisitGrid (Cube)
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem height (C : Data d) : C.H=C.H-1+1 := by
  have := C.k16
  change C.k/2=C.k/2-1+1
  omega

def node (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) : N C.p (C.H-1) :=
  ⟨⟨⟨a.1.val,Nat.lt_succ_of_le a.1.isLt.le⟩,i.val,a.2⟩,a.1.isLt,i.property⟩

/-- Route-specific native data, on the exact E/c returned by the
combined all-address selector. Root/entering/local branches carry
their chronological Books. The full-tree branch carries its genuine
star realization, whose separate full-table score price is not here. -/
def Material (C : Data d) (t : ℝ) (u : C.ClockChoice) (j : C.Idx)
    (E : State d (M C.p (C.H-1))≃State d (M C.p (C.H-1)))
    (c : Fin (M C.p (C.H-1))→ℝ) : Prop :=
  match j with
  | none => V0808GainLiteralRootBook.RootMaterial C E c t
  | some none => V0808GainEndpointStarMaterial.StarMaterial C (height C) E c
  | some (some ⟨i,none⟩) =>
    V0808GainLiteralRootBook.RootMaterial C E c (ColdStartV13.Quadrature.node ((2^C.p)^2) i.val/2)
  | some (some ⟨i,some ⟨a,none⟩⟩) =>
    if a.1.val=0 then
      V0808GainLiteralRootBook.RootMaterial C E c (ColdStartV13.Quadrature.node ((2^C.p)^2) i.val/2)
    else V0808GainLiteralEnteringBook.EnteringMaterial C (height C) (node C i a) E c
  | some (some ⟨i,some ⟨a,some b⟩⟩) =>
    V0808GainLiteralLocalBookAddress.LocalMaterial C (height C) (node C i a) u b E c

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (j : C.Idx) :
    let h := C.H-1
    let S := State d (M C.p h)
    let Y := ArraySpace (Total C.p C.H+1) d
    let r := pathRadius (C.w t u j).d
    let sp := Fin.last (physicalCount C.p h+size C.p h)
    ∃ (E : S≃S) (c : Fin (M C.p h)→ℝ),
      let D := (lift (d:=d) c).adjoint
      Material C t u j E c ∧ ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧ (∀ y : S,(E y).1=y.1) ∧
      (∀ y : S,peek sp (E y)=peek sp y) ∧
      (∀ (y : S) (a : X),E (y+atom sp a)=E y+atom sp a) ∧
      c sp=0 ∧ r^2=1-(∑ k,(c k)^2) ∧ 0<r ∧ r≤1 ∧
      (∀ (x : X) (y : Y),(E (take (height C) (x,y))).1+D (E (take (height C) (x,y))).2=
        pathRead x (C.w t u j).d (C.obs t u j x) (keep y)) ∧
      ∀ (x z : X) (y : Y) (v : Fin (M C.p h)→ℝ), (∑ k,(v k)^2≤4) →
        ENNReal.ofReal (‖displacement E v (take (height C) (x,y)) z‖^2)≤
          ENNReal.ofReal (C.q⁻¹^100*C.a)*
            weighted t (fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row C t u x k y z)) := by
  cases j with
  | none => exact V0808GainLiteralRootBook.actual C (height C) ht u none
  | some j =>
    cases j with
    | none =>
      obtain ⟨H,E,c,hStar,hE,hI,hX,hsp,hShift,hc,hr,hp,hOne,hK,hW⟩ :=
        V0808GainEndpointStarMaterial.actual C ht u
      exact ⟨E,c,hStar,hE,hI,hX,hsp,hShift,hc,hr,hp,hOne,hK,hW⟩
    | some j =>
      obtain ⟨i,b⟩ := j
      cases b with
      | none => exact V0808GainLiteralRootBook.actual C (height C) ht u (some i)
      | some b =>
        obtain ⟨a,k⟩ := b
        let w := node C i a
        cases k with
        | some k =>
          cases k with
          | none => exact V0808GainLiteralLocalBookAddress.actual C (height C) w ht u none
          | some b => exact V0808GainLiteralLocalBookAddress.actual C (height C) w ht u (some b)
        | none =>
          by_cases hd : a.1.val=0
          · have hLen : (List.ofFn a.2).length=0 := List.length_ofFn.trans hd
            have hL : List.ofFn a.2=[] := List.length_eq_zero_iff.mp hLen
            let j₀ := VisitCoefficientSourceAddresses.root C i
            let j := prefixAddr C i a
            have hR : pathRadius (C.w t u j₀).d=pathRadius (C.w t u j).d := by
              have h₀ : pathRadius (C.w t u j₀).d=rootRadius C.p i.val :=
                (root_at C t u i 0 0).1
              have h₁ : pathRadius (C.w t u j).d=radius C.q i.val (List.ofFn a.2) :=
                (prefix_at C t u i a 0 0).1
              rw [h₀,h₁,hL]
              simp only [radius,List.length_nil,pow_zero,mul_one]
            obtain ⟨E,c,hBook,hE,hI,hX,hsp,hTrans,hc,hm,hpos,hOne,hK,hW⟩ :=
              V0808GainLiteralRootBook.actual C (height C) ht u (some i)
            refine ⟨E,c,?_,hE,hI,hX,hsp,hTrans,hc,hR ▸ hm,hR ▸ hpos,hR ▸ hOne,?_,hW⟩
            · change V0808GainLiteralRootBook.RootMaterial C E c (Quadrature.node ((2^C.p)^2) i.val/2) at hBook
              simpa only [Material,ite_eq_left hd] using hBook
            intro x y
            have hPrefix : pathRead x (C.w t u j).d (C.obs t u j x) (keep y)=
                (inputs C.frame (reads C.p C.H d) i.val (List.ofFn a.2) (x,keep y)).1 :=
              (prefix_at C t u i a x (keep y)).2
            have hRoot : pathRead x (C.w t u j₀).d (C.obs t u j₀ x) (keep y)=
                C.frame.rootSolve x ((reads C.p C.H d).Z (keep y)) i.val :=
              (root_at C t u i x (keep y)).2
            have hEmpty : (inputs C.frame (reads C.p C.H d) i.val (List.ofFn a.2) (x,keep y)).1=
                C.frame.rootSolve x ((reads C.p C.H d).Z (keep y)) i.val := by
              rw [hL]
              rfl
            exact (hK x y).trans (hRoot.trans (hPrefix.trans hEmpty).symm)
          · obtain ⟨E,c,hBook,hE,hI,hX,hsp,hTrans,hc,hm,hpos,hOne,hK,hW⟩ :=
                V0808GainLiteralEnteringBook.actual C (height C) w hd ht u
            exact ⟨E,c,by simpa only [Material,ite_eq_right hd] using hBook,
              hE,hI,hX,hsp,hTrans,hc,hm,hpos,hOne,hK,hW⟩

#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainAllChartBook.actual
end
end ColdStartV13.V0808GainAllChartBook
