import ColdStartV13.VisitGaussianV0704NativeResidual
import ColdStartV13.VisitGaussianV0704Step35FixedHistoryIndex

namespace ColdStartV13.VisitGaussianV0704Step36IndexedClockPrice
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeSolve
open ColdStartV13.VisitGaussianOffTreeReturnRMS ColdStartV13.VisitGaussianOffTreeEndG
open ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step17FixedTrace ColdStartV13.VisitGaussianV0704Step20WeightedIndex
open ColdStartV13.VisitGaussianV0704Step31HistoryProduct ColdStartV13.VisitGaussianV0704Step33MeasuredCursor
open ColdStartV13.VisitGaussianV0704Step34CursorTrace ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.VisitRMS (rms)
open MeasureTheory
noncomputable section
variable {d : ℕ}
local notation "E" => ColdStartV13.VisitArrayConditioning.Space d
local notation "Z" => E×E

private theorem fitG_transport (C : Data d) {r R δ r' R' δ' : ℝ}
    (h : Valid C r R δ) (h' : Valid C r' R' δ')
    (hr : r=r') (hR : R=R') (hδ : δ=δ') (x : E) (z : Z) :
    fitG C h x z=fitG C h' x z := by
  subst r'
  subst R'
  subst δ'
  rfl

set_option maxHeartbeats 360000 in
/-- Any fixed original visit index has its own same-realization
numerical clock error, uniformly priced by the selected native B.
The current visit is indexed before any realizations are known.
There is no independence or stationarity assumption for the table. -/
theorem actual (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B)
    (p : ℕ) (price : Priced.{0} C B p) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (j : I C B) :
    let f:=fun w : Realization d=>
      residual C B (CNoise C P t g₁ g₂ w)
        (entryAt C B g (CNoise C P t g₁ g₂ w) X (CRoot C P t g₁ g₂ w) j)
    MemLp f 2 (baseMeasure d) ∧ rms (baseMeasure d) f≤((base C)⁻¹)^p := by
  classical
  intro f
  obtain ⟨k,b,V,hV⟩:=VisitGaussianV0704Step35FixedHistoryIndex.actual C B bank g X P t g₁ g₂ j
  have hz : (0:ℝ)≤((base C)⁻¹)^p := by unfold base;positivity
  cases k with
  | zero =>
    have e : f=(fun _=>0 : Realization d→E) := by
      funext w
      rw [show f w=residual C B _ _ from rfl,hV w]
      rfl
    rw [e]
    exact ⟨MemLp.zero',by simpa only [rms,eLpNorm_fun_zero,ENNReal.toReal_zero] using hz⟩
  | succ k =>
    have ht (w : Realization d) :
        (V.run w).cmp.cfg.task=V.cfg.task := by
      rw [V.same w]
      exact congrArg Layout.task (V.cursor.family.layout (entry C P t g₁ g₂ V.past w))
    by_cases aux : V.cfg.task=.auxiliary
    · have hC := VisitGaussianV0704Step33MeasuredCursor.price C B bank p price V.cursor aux P t g₁ g₂
      let δ := V.cfg.row.speed
      let r := V.cfg.row.radius
      let R := VisitScales.R C.q (r*δ)
      let hv := valid C V.cursor.family.ready
      let F := fun w : Realization d=>
        let s := VisitGaussianV0704Step33MeasuredCursor.actual V.cursor P t g₁ g₂ w
        let a := step C B (CNoise C P t g₁ g₂ w) k s
        δ⁻¹ • ((B r R δ (center s) 1 (a.W,a.G)).2-fitG C hv (center s) (a.W,a.G))
      have hF : f=F := by
        funext w
        rw [show f w=residual C B _ _ from rfl,hV w]
        let s := (V.run w).cmp
        let a := step C B (CNoise C P t g₁ g₂ w) k s
        let x:=center s
        let z:=(a.W,a.G)
        have hA : (V.run w).cmp.cfg.task=.auxiliary := (ht w).trans aux
        have hL : layout s.cfg=layout V.cfg := by
          change layout (V.run w).cmp.cfg=_
          rw [V.same w]
          exact V.cursor.family.layout (entry C P t g₁ g₂ V.past w)
        have hr : s.cfg.row.radius=r := congrArg (Label.r ∘ Layout.row) hL
        have hd : s.cfg.row.speed=δ := congrArg (Label.δ ∘ Layout.row) hL
        have hR : radiusRatio C s=R := by simp only [radiusRatio,R,hr,hd]
        have hk : fitG C (valid C (V.run w).hCmp) x z=fitG C hv x z :=
          fitG_transport C _ hv hr hR hd x z
        have hB : (B s.cfg.row.radius (radiusRatio C s) s.cfg.row.speed x 1 z).2 =
            (B r R δ x 1 z).2 := by rw [hr,hR,hd]
        let s₁ := VisitGaussianV0704Step33MeasuredCursor.actual V.cursor P t g₁ g₂ w
        let a₁ := step C B (CNoise C P t g₁ g₂ w) k s₁
        let z₁ : Z := (a₁.W,a₁.G)
        have hCenter : x=center s₁ := congrArg center (V.same w)
        have hPair : z=z₁ := congrArg (fun u : State C.p d=>
          let m := step C B (CNoise C P t g₁ g₂ w) k u
          (m.W,m.G)) (V.same w)
        simp only [residual,hA,ite_true]
        change s.cfg.row.speed⁻¹ • ((B s.cfg.row.radius (radiusRatio C s) s.cfg.row.speed x 1 z).2 -
          fitG C (valid C (V.run w).hCmp) x z)=F w
        rw [hB,hk,hd]
        change δ⁻¹ • ((B r R δ x 1 z).2-fitG C hv x z)=
          δ⁻¹ • ((B r R δ (center s₁) 1 z₁).2-fitG C hv (center s₁) z₁)
        rw [hCenter,hPair]
      rw [hF]
      exact hC
    · have e : f=(fun _=>0 : Realization d→E) := by
        funext w
        rw [show f w=residual C B _ _ from rfl,hV w]
        simp only [residual,ht w,aux,ite_false]
      rw [e]
      exact ⟨MemLp.zero',by simpa only [rms,eLpNorm_fun_zero,ENNReal.toReal_zero] using hz⟩

/-- Select one genuine original bank once; it pays all clock errors
in the fixed finite native trace at the target precision. -/
theorem bank (p : ℕ) :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A→
      ∃ B : ClockBank d,VisitGaussianOffTreeHistoryState.GenuineBank C B ∧
        ∀ (g : Vec d→Vec d) (X P : ColdStartV13.VisitArrayConditioning.Space d)
          (t : ℕ) (g₁ g₂ : ℝ) (j : I C B),
          let f:=fun w : Realization d=>
            residual C B (CNoise C P t g₁ g₂ w)
              (entryAt C B g (CNoise C P t g₁ g₂ w) X (CRoot C P t g₁ g₂ w) j)
          MemLp f 2 (baseMeasure d) ∧ rms (baseMeasure d) f≤((base C)⁻¹)^p := by
  obtain ⟨Amin,h⟩:=VisitGaussianOffTreeReturnRMS.bank.{0} p
  refine ⟨Amin,?_⟩
  intro d C hA
  obtain ⟨B,HB,HP⟩:=h C hA
  exact ⟨B,HB,fun g X P t g₁ g₂ j=>actual C B HB p HP g X P t g₁ g₂ j⟩

end
end ColdStartV13.VisitGaussianV0704Step36IndexedClockPrice
#print axioms ColdStartV13.VisitGaussianV0704Step36IndexedClockPrice.actual
#print axioms ColdStartV13.VisitGaussianV0704Step36IndexedClockPrice.bank
