import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainB2SelectedAv
import ColdStartV13.V0808GainUniformPhysicalTangent
import ColdStartV13.VisitActualMatrixAdjoint

/-! Bind the actual native gain-window derivative on the zero-spare
record to SelectedAv's exact pointwise sampled cost. The finite tested
direction is the gain of the original physical reduction, not the
length tangent. The width, normalized spare and observed old momentum
mark are from the same `ζθ`, `p`, and selected map E. -/
namespace ColdStartV13.V0808GainNativeWindowB2Charge
open Set MeasureTheory InformationTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (atom peek)
open ColdStartV13.VisitNativeChronologicalBridge (dArray)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.V0808GainB2IntegratedGeometry (cost spare)
open ColdStartV13.V0808GainB2Pointwise (Certificate)
open ColdStartV13.V0808GainB2SelectedAv (oldLikelihood)
open ColdStartV13.V0808GainUniformPhysicalTangent (uniform test test_mass)
open ColdStartV13.V0808GainB2WholeTable.Radius (physicalRadius bounds)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.RelativeDeBruijn
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d n h : ℕ}
local notation "X" => Space d
local notation "A" n:max => ArraySpace n d
local notation "S" n:max => State d n

/-- Exactly the nonspare side obtained by removing the observed spare. -/
def fixedArray (j : Fin n) (y : S n) : A n :=
  y.2-(atom j (peek j y)).2

theorem reinsert (j : Fin n) (y : S n) :
    y.2=fixedArray j y+(atom j (peek j y)).2 :=
  (sub_add_cancel y.2 (atom j (peek j y)).2).symm

/-- The physical W field on the fixed side in PhysicalHardEasy. -/
def physicalW (E : S n≃S n) (a : A n) (v : Fin n→ℝ) (x : X) : X→L[ℝ]A n :=
  ((dArray E (E.symm (x,a)))-ContinuousLinearMap.id ℝ (A n)).comp (lift v)

private theorem spare_frozen (E : S n≃S n) (hE : Differentiable ℝ E)
    (j : Fin n) (hMove : ∀y z,E (y+atom j z)=E y+atom j z)
    (R : A n→L[ℝ]A n) (v : Fin n→ℝ) (a : A n) (o z : X) :
    (fun x : X=>R (physicalW E a v x z))=
      (fun x : X=>R (dArray E (E.symm (x,a+(atom j o).2)) (lift v z)-lift v z)) := by
  funext x
  let c := atom j o
  have hInv : E.symm (x,a+c.2)=E.symm (x,a)+c := by
    apply E.injective
    calc
      E (E.symm (x,a+c.2)) = (x,a+c.2) := E.apply_symm_apply _
      _ = (x,a)+c := Prod.ext (by change x=x+(0:X);simp only [add_zero]) rfl
      _ = E (E.symm (x,a))+c :=
        congrArg (fun w : S n=>w+c) (E.apply_symm_apply (x,a)).symm
      _ = E (E.symm (x,a)+c) := (hMove (E.symm (x,a)) o).symm
  have hF (y : S n) : fderiv ℝ E (y+c)=fderiv ℝ E y := by
    have hL : HasFDerivAt (fun w : S n=>w+c) (ContinuousLinearMap.id ℝ (S n)) y :=
      (hasFDerivAt_id y).add_const c
    have hOld : HasFDerivAt (fun w : S n=>E (w+c)) (fderiv ℝ E (y+c)) y := by
      simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using
        ((hE (y+c)).hasFDerivAt.comp y hL)
    have hNew : HasFDerivAt (fun w : S n=>E w+c) (fderiv ℝ E y) y :=
      (hE y).hasFDerivAt.add_const c
    rw [show (fun w : S n=>E (w+c))=(fun w : S n=>E w+c) from funext (fun w=>hMove w o)] at hOld
    exact hOld.unique hNew
  change _=R (dArray E (E.symm (x,a+c.2)) (lift v z)-lift v z)
  rw [hInv]
  have hD : dArray E (E.symm (x,a)+c)=dArray E (E.symm (x,a)) := by
    unfold dArray
    rw [hF]
  rw [hD]
  simp only [physicalW,comp_apply,sub_apply,id_apply]

/-- Match the original fixed-side high augmentation to the actual
compact cost before any integration. The old mark is frozen before
the spatial derivative. -/
theorem eq_cost (E : S n≃S n) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (j : Fin n) (hMove : ∀y z,E (y+atom j z)=E y+atom j z)
    (R : A n→L[ℝ]A n) (v b : Fin n→ℝ) (k : Joint X→ℝ)
    (τ r p : ℝ) (y : S n) :
    let z := observedMark k p b E y
    ENNReal.ofReal (τ^2*hsSq (std (I:=Fin d)) (fderiv ℝ
      (fun x : X=>R (physicalW E (fixedArray j y) v x (r • z))) y.1))=
      cost std E R v b k τ r p y := by
  intro z
  unfold cost
  rw [V0808GainB2IntegratedGeometry.tangent_eq E (hE.of_le (by norm_num)) (hI.of_le (by norm_num))]
  rw [spare_frozen E (hE.differentiable (by norm_num)) j hMove R v (fixedArray j y) (peek j y) (r • z),
    ←reinsert j y]
  let F := fun x : X=>R (dArray E (E.symm (x,y.2)) (lift v z)-lift v z)
  have hF : Differentiable ℝ F := by
    have hQ := V0808GainB2IntegratedGeometry.frozen_reg E
      (hE.of_le (by norm_num)) (hI.of_le (by norm_num)) R v
    change Differentiable ℝ (fun x : X=>V0808GainB2IntegratedGeometry.frozen E R v (x,(y.2,z)))
    have hIn : Differentiable ℝ (fun x : X=>(x,(y.2,z))) :=
      differentiable_id.prodMk (differentiable_const (y.2,z))
    exact (hQ.differentiable one_ne_zero).comp hIn
  have he : (fun x : X=>R (dArray E (E.symm (x,y.2)) (lift v (r • z))-lift v (r • z)))=
      (fun x : X=>r • F x) := by
    funext x
    simp [F,map_smul,←smul_sub]
  have hDer : fderiv ℝ (fun x : X=>r • F x) y.1=r • fderiv ℝ F y.1 := by
    change fderiv ℝ (r • F) y.1=r • fderiv ℝ F y.1
    exact ((hF y.1).hasFDerivAt.const_smul r).fderiv
  rw [he,hDer]
  unfold hsSq
  simp_rw [smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [←Finset.mul_sum]
  change ENNReal.ofReal (τ^2*(r^2*∑i,‖fderiv ℝ F y.1 (std i)‖^2))=
    ENNReal.ofReal (τ^2*r^2*∑i,‖fderiv ℝ F y.1 (std i)‖^2)
  congr 1
  ring

def window (D : Data d) (H : D.H=h+1)
    (E : S (M D.p h)≃S (M D.p h)) (ζ : Reduction D.p D.H)
    (θ : Icc (0:ℝ) 1) (k : ℝ→Joint X→ℝ) (τ s p : ℝ) (y : S (M D.p h)) : ℝ≥0∞ :=
  let ζθ := uniform ζ θ
  let b := column (H ▸ ζθ : Reduction D.p (h+1)) s p
  let v := test (H ▸ ζ : Reduction D.p (h+1)) s
  let j : Fin (M D.p h) := Fin.last (physicalCount D.p h+size D.p h)
  let sr : Fin (M D.p h)→ℝ := physicalRadius D.q
  let R := (scale (d:=d) sr (fun j=>(bounds D.frame j).1.ne')).toContinuousLinearMap
  let z := spare D ζθ s p • observedMark (k p) p b E y
  ENNReal.ofReal (τ^2*hsSq (std (I:=Fin d))
    (fderiv ℝ (fun x : X=>R (physicalW E (fixedArray j y) v x z)) y.1))

theorem window_eq (D : Data d) (H : D.H=h+1)
    (E : S (M D.p h)≃S (M D.p h)) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hMove : ∀y z,E (y+atom (Fin.last (physicalCount D.p h+size D.p h)) z)=
      E y+atom (Fin.last (physicalCount D.p h+size D.p h)) z)
    (ζ : Reduction D.p D.H) (θ : Icc (0:ℝ) 1) (k : ℝ→Joint X→ℝ)
    (τ s p : ℝ) (y : S (M D.p h)) :
    let ζθ := uniform ζ θ
    let b := column (H ▸ ζθ : Reduction D.p (h+1)) s p
    let v := test (H ▸ ζ : Reduction D.p (h+1)) s
    let sr : Fin (M D.p h)→ℝ := physicalRadius D.q
    let R := (scale (d:=d) sr (fun j=>(bounds D.frame j).1.ne')).toContinuousLinearMap
    window D H E ζ θ k τ s p y=cost std E R v b (k p) τ (spare D ζθ s p) p y := by
  intro ζθ b v sr R
  exact eq_cost E hE hI _ hMove R v b (k p) τ (spare D ζθ s p) p y

/-- The original sampled window square, with the genuine old phase,
one selected chart E throughout, and its true uniform gain direction.
This is just the paid derivative term in the upper second square. -/
theorem scheduled (D : Data d) (H : D.H=h+1)
    (E : S (M D.p h)≃S (M D.p h)) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hPos : ∀y : S (M D.p h),(E y).1=y.1) (hB2 : Certificate D H E)
    (hMove : ∀y z,E (y+atom (Fin.last (physicalCount D.p h+size D.p h)) z)=
      E y+atom (Fin.last (physicalCount D.p h+size D.p h)) z)
    (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (step : ℕ)
    {t τ : ℝ} (ht : t∈Icc 0 (1/2)) (hτ : τ^2≤1) (u : D.ClockChoice)
    (ν : Measure X) [IsProbabilityMeasure ν] (Ipos : ℝ≥0∞)
    (ζ : Reduction D.p D.H) (θ : Icc (0:ℝ) 1) :
    let Λ := phaseLaw D.frame depth ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.frame depth ξ history (step+1)).1
    let k := oldLikelihood D depth ξ history step
    klDiv Λ (ν.prod (stdGaussian X))≠⊤ →
    let ζθ := uniform ζ θ
    (∫⁻ s,∫⁻ p,∫⁻ y,window D H E ζ θ k τ s (max 10 p) y
      ∂observed Λ ζθ s (max 10 p) H E ∂bracketMeasure D.L ∂law d step)≤
      V0808GainSquareBills.A D*ENNReal.ofReal D.a*V0808GainAvTail.bill D step Λ ν Ipos := by
  intro Λ k hKL ζθ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.frame depth ξ history (step+1)).1
  let ζ₀ : Reduction D.p (h+1) := H ▸ ζ
  have hv (s : ℝ) (hS : s∈Icc (0:ℝ) (1/16)) (p : ℝ) (_hp : 10≤p) :
      (∑j,(test ζ₀ s j)^2)≤4 :=
    (test_mass D.p1 ζ₀ s).trans ((pow_le_pow_left₀ hS.1 hS.2 2).trans (by norm_num))
  simp_rw [window_eq D H E hE hI hMove ζ θ k]
  exact V0808GainB2SelectedAv.scheduled std D H E hE hI hPos hB2 depth hξ history step
    ht hτ u ν Ipos ζθ (fun s _=>test ζ₀ s) hv hKL

end
end ColdStartV13.V0808GainNativeWindowB2Charge
#assert_standard_axioms ColdStartV13.V0808GainNativeWindowB2Charge.eq_cost
#assert_standard_axioms ColdStartV13.V0808GainNativeWindowB2Charge.window_eq
#assert_standard_axioms ColdStartV13.V0808GainNativeWindowB2Charge.scheduled
#print axioms ColdStartV13.V0808GainNativeWindowB2Charge.scheduled
