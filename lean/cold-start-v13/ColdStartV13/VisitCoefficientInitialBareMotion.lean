import ColdStartV13.VisitCoefficientInitialBareRows
namespace ColdStartV13.VisitCoefficientInitialBareMotion
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitCoefficientInitialMaterial
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientSourceAddresses
open ColdStartV13.VisitCoefficientInitialBareRows ColdStartV13.VisitInitialMarkedReadWeights
open ColdStartV13.VisitInitialFibreMarkedEnergy ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.VisitInitialSupportedOutput ColdStartV13.VisitInitialLagMarkedEnergy
open ColdStartV13.VisitInitialSupportedLag ColdStartV13.VisitCoefficientScheduledMaterial
open ColdStartV13.ForceMixing ColdStartV13.GibbsCurvature ColdStartV13.VisitCoefficients
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitCoefficientJointFramePrice
open ColdStartV13.OuterTableColumns ColdStartV13.VisitCoefficientRetainedRows
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def coeff (C : Data d) := 2+1792*(C.q⁻¹)^5
def elem (C : Data d) (t : ℝ) (x : X) (f : Field) (k : Fin d) (y : ArraySpace (Total C.p C.H+1) d) : ℝ :=
  (mark C.frame t x (zslot C y) f) k

theorem reg (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (x : X) (f : Field) (n : ℕ) :
    ContDiff ℝ n (fun z=>mark C.frame t x z f) := by
  let embed := fun z : X=>includeBlock false x+includeBlock true z
  have he : ContDiff ℝ n embed := contDiff_const.add (includeBlock (ι:=Fin d) true : X→L[ℝ]V (Bool×Fin d)).contDiff
  have hx (z : X) : projectBlock false (embed z)=x := by ext i;simp [embed]
  have hz (z : X) : projectBlock true (embed z)=z := by ext i;simp [embed]
  have hA : 90≤C.A := by have := C.hA;omega
  have hh := (VisitInitialPhysicalMarks.actual_initial_marked_jets hA C.k16 rfl C.cut C.hk C.hU C.hsc C.hlip C.x₀ C.hmode
    ht 0 false (n:=1) (by decide) (by decide)).1
  change ∀ b,ContDiff ℝ ω (VisitInitialPhysicalMarks.read C.frame t b) at hh
  have g₀ : ContDiff ℝ n (fun z=>B C.frame t x z-z) := by
    have h := ((hh false).of_le (show (n:WithTop ℕ∞)≤ω by simp)).comp he
    simpa only [Function.comp_def,VisitInitialPhysicalMarks.read,hx,hz,B] using h
  have g₁ : ContDiff ℝ n (fun z=>deriv (fun s=>B C.frame s x z) t) := by
    have h := ((hh true).of_le (show (n:WithTop ℕ∞)≤ω by simp)).comp he
    simpa only [Function.comp_def,VisitInitialPhysicalMarks.read,hx,hz,B] using h
  have hb : ContDiff ℝ n (B C.frame t x) := by simpa only [id_eq,sub_add_cancel] using g₀.add contDiff_id
  have hρ : 0<Real.sqrt (1-t^2) := Real.sqrt_pos.mpr (by nlinarith [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)])
  have hforce (r : ℝ) : C.frame.force r=meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a) r := by
    unfold Data.frame ScheduledComparisonLaw.posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA C.k16 rfl C.cut = hD
    rcases hD with ⟨_,_,_,_,_,_,_⟩
    rfl
  have hf : ContDiff ℝ n (Fout C.frame t x) := by
    apply ContDiff.comp _ (g:=C.frame.force _) (f:=fun z=>x+t • B C.frame t x z)
    · exact contDiff_const.add (hb.const_smul t)
    · rw [hforce];exact ClockTableHessian.actual_physical_force_smooth C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode _ hρ n
  cases f with
  | position => exact hf.sub contDiff_const
  | array => exact g₀.add (hf.const_smul t)
  | delta => exact g₁.add hf

theorem elem_reg (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (x : X) (f : Field) (k : Fin d) (n : ℕ) :
    ContDiff ℝ n (elem C t x f k) :=
  ((EuclideanSpace.proj k : X→L[ℝ]ℝ).contDiff.comp (reg C ht x f n)).comp (zslot C).contDiff

theorem vector (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (x : X) (f : Field) (ζ : Reduction C.p C.H)
    (μ : Measure X) {s β : ℝ} (y : ArraySpace (Total C.p C.H+1) d) :
    let e := full β (retained C.p C.H ζ s)
    let h := tangent β (retained C.p C.H ζ s) (bare C.p C.H ζ)
    let v := z μ β (normalizedRead β e y)
    (∑ k,(motion μ β e h (elem C t x f) k y)^2)=‖fderiv ℝ (fun w=>mark C.frame t x w f) (zslot C y) v‖^2 := by
  intro e h v
  have hz : zslot C (velocity μ β e h y)=v := by
    ext k
    change h ((0:Fin (Total C.p C.H)).castSucc)*v k=v k
    simp only [h,tangent,Fin.lastCases_castSucc]
    change (1:ℝ)*_= _
    rw [one_mul]
  have hg := ((reg C ht x f 1).differentiable one_ne_zero (zslot C y)).hasFDerivAt
  rw [EuclideanSpace.real_norm_sq_eq]
  apply sum_congr rfl
  intro k _
  have hd := (EuclideanSpace.proj k : X→L[ℝ]ℝ).hasFDerivAt.comp y (hg.comp y (zslot C).hasFDerivAt)
  change (fderiv ℝ (elem C t x f k) y (velocity μ β e h y))^2=_
  rw [show fderiv ℝ (elem C t x f k) y = _ from hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply,hz]
  rfl

theorem first (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (x z : X) (f : Field) (v : X) :
    ‖fderiv ℝ (fun w=>mark C.frame t x w f) z v‖ ≤
      coeff C*Real.sqrt (C.a*supportedPrice (gibbs (scaledPotential C.U C.a)) C.frame t x z v) := by
  have hA : 90≤C.A := by have := C.hA;omega
  exact (scheduled_initial_supported_mark hA C.k16 rfl C.cut C.hk C.hU C.hsc C.hlip C.x₀ C.hmode ht x z f).forward v
end
end ColdStartV13.VisitCoefficientInitialBareMotion
#print axioms ColdStartV13.VisitCoefficientInitialBareMotion.vector
#print axioms ColdStartV13.VisitCoefficientInitialBareMotion.first
