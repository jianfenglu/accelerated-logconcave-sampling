import ColdStartV13.VisitCoefficientInitialBareMotion
import ColdStartV13.VisitCoefficientInitialNativePrice
import ColdStartV13.VisitCoefficientInitialEndpoint

namespace ColdStartV13.VisitCoefficientInitialJointBorel
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitInitialOutputMarkedEnergy (B Fout)
open ColdStartV13.VisitInitialLagMarkedEnergy (Field mark)
open ColdStartV13.VisitCoefficientInitialBareRows (zslot)
open ColdStartV13.VisitCoefficientInitialBareMotion (elem)
open ColdStartV13.VisitCoefficientInitialNativePrice (which bareScore bareDelta)
open ColdStartV13.VisitCoefficientInitialEndpoint (scoreN)
open ColdStartV13.VisitCoefficientNativeTwoFields (rowMap)
open ColdStartV13.VisitCoefficientInitialMaterial (initialT)
open ColdStartV13.VisitCoefficientBlockExtraction (initialP)
open ColdStartV13.VisitCoefficientConcreteInitial (matrix)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.ImplicitRowBlockLift
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Bool×Fin d)
local notation "A" C:max => ArraySpace (Total (Data.p C) (Data.H C)+1) d

/-- Bare initial row fields jointly in their actual retained position
and the actual physical initial Gaussian input. -/
theorem bare_joint (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (f : Field) :
    Continuous (fun z : X×X=>mark C.frame t z.1 z.2 f) := by
  let embed : X×X→W := fun z=>includeBlock false z.1+includeBlock true z.2
  have he : Continuous embed := ((includeBlock false : X→L[ℝ]W).continuous.comp continuous_fst).add
    ((includeBlock true : X→L[ℝ]W).continuous.comp continuous_snd)
  have hx (z : X×X) : projectBlock false (embed z)=z.1 := by ext i;simp [embed]
  have hz (z : X×X) : projectBlock true (embed z)=z.2 := by ext i;simp [embed]
  have hA : 90≤C.A := by have h:=C.hA;omega
  have hh := (VisitInitialPhysicalMarks.actual_initial_marked_jets hA C.k16 rfl C.cut C.hk C.hU
    C.hsc C.hlip C.x₀ C.hmode ht 0 false (n:=1) (by decide) (by decide)).1
  change ∀ b,ContDiff ℝ ω (VisitInitialPhysicalMarks.read C.frame t b) at hh
  have g₀ : Continuous (fun z : X×X=>B C.frame t z.1 z.2-z.2) := by
    have h := (hh false).continuous.comp he
    simpa only [Function.comp_def,VisitInitialPhysicalMarks.read,hx,hz,B] using h
  have g₁ : Continuous (fun z : X×X=>deriv (fun s=>B C.frame s z.1 z.2) t) := by
    have h := (hh true).continuous.comp he
    simpa only [Function.comp_def,VisitInitialPhysicalMarks.read,hx,hz,B] using h
  have hB : Continuous (fun z : X×X=>B C.frame t z.1 z.2) := by
    have h := g₀.add (continuous_snd : Continuous (Prod.snd : X×X→X))
    change Continuous (fun z : X×X=>B C.frame t z.1 z.2-z.2+z.2) at h
    simpa only [sub_add_cancel] using h
  have hρ : 0<Real.sqrt (1-t^2) := Real.sqrt_pos.mpr
    (by nlinarith [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)])
  have hforce (r : ℝ) : C.frame.force r=meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a) r := by
    unfold Data.frame ScheduledComparisonLaw.posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA C.k16 rfl C.cut = hD
    rcases hD with ⟨_,_,_,_,_,_,_⟩
    rfl
  have hF₀ : Continuous (C.frame.force (Real.sqrt (1-t^2))) := by
    rw [hforce]
    exact (ClockTableHessian.actual_physical_force_smooth C.hk C.pars.1 C.hU C.hsc C.hlip
      C.x₀ C.hmode _ hρ 1).continuous
  have hFp : Continuous (fun z : X×X=>Fout C.frame t z.1 z.2) :=
    hF₀.comp (continuous_fst.add (hB.const_smul t))
  have hFr : Continuous (fun z : X×X=>C.frame.force 1 z.1) := by
    rw [hforce]
    exact ((ClockTableHessian.actual_physical_force_smooth C.hk C.pars.1 C.hU C.hsc C.hlip
      C.x₀ C.hmode 1 zero_lt_one 1).continuous).comp continuous_fst
  cases f
  · exact hFp.sub hFr
  · exact g₀.add (hFp.const_smul t)
  · exact g₁.add hFp

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    (∀j,Continuous (fun z : X×(A C)=>bareScore C t z.1 j z.2)) ∧
    (∀j,Continuous (fun z : X×(A C)=>scoreN C t z.1 j z.2)) ∧
    ∀j,Continuous (fun z : X×(A C)=>bareDelta C t z.1 j z.2) := by
  have core (f : Field) (k : Fin d) :
      Continuous (fun z : X×(A C)=>elem C t z.1 f k z.2) :=
    (EuclideanSpace.proj k : X→L[ℝ]ℝ).continuous.comp
      ((bare_joint C ht f).comp (continuous_fst.prodMk ((zslot C).continuous.comp continuous_snd)))
  refine ⟨fun j=>core (which j.1) j.2,?_,fun j=>core .delta j⟩
  intro j
  have hT : Continuous (fun z : X×(A C)=>initialT C.p C.H d z.1 z.2) :=
    ((includeBlock false : X→L[ℝ]W).continuous.comp continuous_fst).add
      ((initialP C.p C.H d).continuous.comp continuous_snd)
  exact (rowMap (initialP C.p C.H d) j).continuous.comp
    (((VisitCoefficientConcreteInitial.native C ht).1.continuous).comp hT)

end
end ColdStartV13.VisitCoefficientInitialJointBorel
#print axioms ColdStartV13.VisitCoefficientInitialJointBorel.bare_joint
#print axioms ColdStartV13.VisitCoefficientInitialJointBorel.actual
