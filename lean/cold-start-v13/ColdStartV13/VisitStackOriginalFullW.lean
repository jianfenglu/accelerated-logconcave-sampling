import ColdStartV13.VisitNativeChronologicalBridge
import ColdStartV13.VisitStackFullSourceLaw

namespace ColdStartV13.VisitStackOriginalFullW
open Set Finset MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeChronologicalBridge
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackArrayRows ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackScalarColumn ColdStartV13.VisitStackFlatRows
open ColdStartV13.VisitStackPhysicalJetField ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitPositionFixedStackChart (input)
open ColdStartV13.VisitGramGeometry ColdStartV13.VisitPhysicalDiagonalMark
open ColdStartV13.VisitTraceExtension ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitStackActualReferenceProduct (Book)
open scoped ContDiff
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "A" => Array X n
local notation "T" => Tape X n
local notation "S" => State d m

/-- The thermal Book chart and the fixed-position tested chart are
the same full tagged array map, pointwise, not just on the sampled trace. -/
theorem fitted_eq (r : Slots m n) (hr : r.rows.Nodup) (P : Program X n)
    (e : T≃T) (c : X×A≃X×A)
    (he : ∀z,e z=VisitStackScaledPath.chart P z)
    (hc : ∀z,(c z).1=z.1) (hObs : ∀z,(c z).2=observedArray P z) :
    VisitStackFullSourceLaw.fitted r hr e = fullFor r hr c := by
  let t : (X×A)≃L[ℝ]T := tapeIso n
  have heq : e=t.symm.toEquiv.trans (c.trans t.toEquiv) := by
    apply Equiv.ext
    intro z
    change e z=t (c (t.symm z))
    let y : X×A := t.symm z
    have hy : pack y.1 y.2=z := (packCLM_apply n y.1 y.2).symm.trans (t.apply_symm_apply z)
    have hcy : c y=(y.1,observedArray P y) := Prod.ext (hc y) (hObs y)
    calc
      e z=VisitStackScaledPath.chart P z := he z
      _=VisitStackScaledPath.chart P (pack y.1 y.2) := congrArg (VisitStackScaledPath.chart P) hy.symm
      _=pack y.1 (observedArray P y) := packed_chart_split P y.1 y.2
      _=t (c y) := (packCLM_apply n y.1 (observedArray P y)).symm.trans (congrArg t hcy.symm)
  exact congrArg (VisitStackFullSourceLaw.fitted r hr) heq

/-- No number of unused ambient coordinates enters restriction of the
manuscript's literal scalar column. -/
theorem restrict_norm_sq (r : Slots m n) (b : Fin m→ℝ) :
    ‖fromRows (fun i=>b (label r i))‖^2≤∑ k, (b k)^2 := by
  have h0 : 0≤∑ k, (b k)^2 := sum_nonneg (fun k _=>sq_nonneg (b k))
  have hM : ‖fromRows (fun i=>b (label r i))‖≤Real.sqrt (∑ k, (b k)^2) := by
    apply max_le_all_rows
    intro i
    rw [read_fromRows,Real.norm_eq_abs]
    apply (Real.le_sqrt (abs_nonneg _) h0).2
    rw [sq_abs]
    exact single_le_sum (fun k _=>sq_nonneg (b k)) (mem_univ (label r i))
  exact (pow_le_pow_left₀ (norm_nonneg _) hM 2).trans_eq (Real.sq_sqrt h0)

/-- A Paid source's actual Book itself supplies all smoothness and
chart-identification hypotheses needed below. -/
theorem book_jets {ν : Measure X} {R : Radii n} {P : Program X n} {ρ : ℝ}
    {e : T≃T} {j : Fin (n+1)→T→ℝ} (B : Book ν R P ρ e j) :
    (∀z,e z=VisitStackScaledPath.chart P z) ∧
      ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm ∧ smooth 3 P := by
  induction B with
  | root t ht f θ hθ hF hI =>
    let g := fun x=>(θ x).toEquiv
    obtain ⟨hD,hDi⟩ := extend_jets (Equiv.refl X) id g
      contDiff_id contDiff_id contDiff_id hF hI
    have hf : ContDiff ℝ 3 f := (funext hθ) ▸ hF
    exact ⟨fun y=>Prod.ext rfl (hθ y),hD,hDi,hf⟩
  | @append n R P ρ c j B hCi hr g₁ g₂ hg f θ hθ hF hI ih =>
    obtain ⟨he,hC,_,hP⟩ := ih
    let g := fun x=>(θ x).toEquiv
    obtain ⟨hD,hDi⟩ := tape_extend_jets c (VisitStackScaledPath.center P) g hC hCi (center_smooth P) hF hI
    have hf : ContDiff ℝ 3 f := (funext hθ) ▸ hF
    refine ⟨?_,hD,hDi,hP,hf⟩
    intro y
    change (c y.1,θ (VisitStackScaledPath.center P (c y.1)) y.2) =
      (VisitStackScaledPath.chart P y.1,f (VisitStackScaledPath.center P (VisitStackScaledPath.chart P y.1),y.2))
    rw [he y.1]
    exact Prod.ext rfl (hθ (VisitStackScaledPath.center P (VisitStackScaledPath.chart P y.1),y.2))

/-- Exact unscaled W and radius-weighted fixed-observation derivative
on the same full fitted chart used for the paid original density.
Both equalities are for the literal ambient v, with z held constant. -/
theorem fixed {J : Type*} [Fintype J] (basis : OrthonormalBasis J ℝ X)
    (r : Slots m n) (hr : r.rows.Nodup) (R : Radii n)
    (P : Program X n) (e : T≃T) (c : X×A≃X×A)
    (he : ∀z,e z=VisitStackScaledPath.chart P z)
    (hE : ContDiff ℝ 3 e) (hI : ContDiff ℝ 3 e.symm)
    (hc : ∀z,(c z).1=z.1) (hObs : ∀z,(c z).2=observedArray P z)
    (hcD : Differentiable ℝ c) (hcI : Differentiable ℝ c.symm)
    (hP : smooth 2 P) (a' : ArraySpace m d) (x z : X) (b : Fin m→ℝ) :
    let C := VisitStackFullSourceLaw.fitted r hr e
    let s := assignedRadius r R
    let hs := fun k=>(assignedRadius_pos r R k).ne'
    let v := fromRows (fun i=>b (label r i))
    let W₀ := fun y=>liftField P (colArray v z) (y,input c y (selectArray r a'))
    let W₁ := fun y=>dArray C (C.symm (y,a')) (lift b z)-lift b z
    ‖W₁ x‖^2=‖flatten (d:=d) (W₀ x)‖^2 ∧
    hsSq basis (fderiv ℝ (fun y=>scale s hs (W₁ y)) x) =
      hsSq basis ((flatten (d:=d)).comp ((forward R).comp (fderiv ℝ W₀ x))) := by
  have hF := fitted_eq r hr P e c he hc hObs
  have hFull : ContDiff ℝ 3 (VisitStackFullSourceLaw.fitted r hr e) :=
    (parallelChart_jets r.pack r.fill (pack_fill r hr) e hE hI).1
  rw [hF] at hFull ⊢
  exact full_native_stack_prices basis r hr R P c hc hObs hcD hcI
    (hFull.differentiable (by norm_num)) hP a' x z b

/-- The physical Book supplies the true full chart and the tested
native chart supplies just its two coordinate identities and C¹. -/
theorem fixed_book {J : Type*} [Fintype J] (basis : OrthonormalBasis J ℝ X)
    {ν : Measure X} {R : Radii n} {P : Program X n} {ρ : ℝ}
    {e : T≃T} {j : Fin (n+1)→T→ℝ} (B : Book ν R P ρ e j)
    (r : Slots m n) (hr : r.rows.Nodup) (c : X×A≃X×A)
    (hc : ∀z,(c z).1=z.1) (hObs : ∀z,(c z).2=observedArray P z)
    (hcD : ContDiff ℝ 1 c) (hcI : ContDiff ℝ 1 c.symm)
    (a' : ArraySpace m d) (x z : X) (b : Fin m→ℝ) :
    let C := VisitStackFullSourceLaw.fitted r hr e
    let s := assignedRadius r R
    let hs := fun k=>(assignedRadius_pos r R k).ne'
    let v := fromRows (fun i=>b (label r i))
    let W₀ := fun y=>liftField P (colArray v z) (y,input c y (selectArray r a'))
    let W₁ := fun y=>dArray C (C.symm (y,a')) (lift b z)-lift b z
    ‖W₁ x‖^2=‖flatten (d:=d) (W₀ x)‖^2 ∧
    hsSq basis (fderiv ℝ (fun y=>scale s hs (W₁ y)) x) =
      hsSq basis ((flatten (d:=d)).comp ((forward R).comp (fderiv ℝ W₀ x))) := by
  obtain ⟨he,hE,hI,hP⟩ := book_jets B
  exact fixed basis r hr R P e c he hE hI hc hObs
    (hcD.differentiable (by norm_num)) (hcI.differentiable (by norm_num))
    (smooth_mono (by norm_num) P hP) a' x z b

end
end ColdStartV13.VisitStackOriginalFullW
#print axioms ColdStartV13.VisitStackOriginalFullW.fitted_eq
#print axioms ColdStartV13.VisitStackOriginalFullW.restrict_norm_sq
#print axioms ColdStartV13.VisitStackOriginalFullW.fixed

#print axioms ColdStartV13.VisitStackOriginalFullW.book_jets
#print axioms ColdStartV13.VisitStackOriginalFullW.fixed_book
