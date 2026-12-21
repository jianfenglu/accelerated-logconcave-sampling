import ColdStartV13.VisitPhysicalChartInverse
import ColdStartV13.VisitNearIdentityClockDiffeo
open private ColdStartV13.ClockActualFittedWeightedBanks.rawBank_fderiv from ColdStartV13.ClockActualFittedWeightedBanks
open private ColdStartV13.ClockScheduledPhysicalSkewMark.bound_grow from ColdStartV13.ClockScheduledPhysicalSkewMark
namespace ColdStartV13.VisitScheduledPhysicalScore
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowTensorPadding ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowPhysicalScale ColdStartV13.ImplicitRowTensorSums
open ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature ColdStartV13.V13PosteriorForce
open ColdStartV13.RegSpaceFiniteRows ColdStartV13.RegSpaceForceIdentity ColdStartV13.ForceMixing
open ColdStartV13.CumulantMajorant ColdStartV13.ClockActualFittedWeightedBanks
open ColdStartV13.ClockFittedAllSlots ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.VisitClockMarkPolynomial ColdStartV13.VisitInverseScoreBanks
open ColdStartV13.VisitLocalAugmentedClockRows
open scoped ContDiff
noncomputable section

open ColdStartV13.VisitScheduledInverseScore ColdStartV13.VisitScoreBlockCoordinates
open ColdStartV13.VisitPhysicalChartInverse ColdStartV13.VisitNearIdentityClockDiffeo
def physicalN {B ι : Type} [Fintype B] [Fintype ι] [DecidableEq B]
    (b : B) (r : ℝ) (P : V (B×ι)→V (B×ι)) (z : V (B×ι)) :=
  (r⁻¹ • C (ι:=ι) b r).comp (((C b r).comp (E₀ (fderiv ℝ P) z)).comp (C b r⁻¹)).adjoint

def literalN {B ι : Type} [Fintype B] [Fintype ι] [DecidableEq B]
    (b : B) (r : ℝ) (base : V (B×ι)) (P : V (B×ι)→V (B×ι)) (z : V (B×ι)) :=
  (r⁻¹ • C (ι:=ι) b r).comp ((Ring.inverse (fderiv ℝ (chart b r base P) (base+C b r z)))-ContinuousLinearMap.id ℝ _).adjoint

theorem actual_physical_from_uniform {B ι : Type} [Fintype B] [Fintype ι] [DecidableEq B] [DecidableEq ι]
    (P : V (B×ι)→V (B×ι)) (b : B) (zeroP : ∀ z,Q b (P z)=0)
    (hP : ContDiff ℝ ω P) (H : V (B×ι)→((B×ι)→ℝ)→ℝ) (hH : ∀ z w,0≤H z w)
    {q a r : ℝ} (hq : 0<q) (ha : 0<a) (hr : 0<r)
    (hsm : priceC q*(a*r)≤1/2)
    (raw : ∀ z n,n≤2→Bound (rawBank (fderiv ℝ P) z n) (H z) (priceC q*(a*r)) (priceC q*(a*r)))
    (z : V (B×ι)) :
    let N := physicalN b r P
    let c := 12*priceC q*a
    (∃ e : V (B×ι)≃ₜV (B×ι),(∀ z,e z=z+P z) ∧ ContDiff ℝ ω e ∧ ContDiff ℝ ω e.symm) ∧
    (∀ base,literalN b r base P=N) ∧
    (∀ y,(Q b).comp (E₀ (fderiv ℝ P) y)=0) ∧
    Bound (b0 N z) (H z) c c ∧ Bound (b1 N z) (H z) c c ∧ Bound (b2 N z) (H z) c c := by
  intro N c
  let K := fderiv ℝ P
  have hK : ContDiff ℝ 2 K := hP.fderiv_right (by simp)
  have hB (y) := native_raw_to_banks K y hK (H y) (raw y 0 (by decide)) (raw y 1 (by decide)) (raw y 2 (by decide))
  have hm : 0≤priceC q*(a*r) := by unfold priceC;positivity
  have hsmall (y) : ‖K y‖≤1/2 := (b0_op_of_splits K y hm (hB y).1.1).trans hsm
  have hz (y) := zero_center_inverse P hP hsmall b zeroP y
  have he : N=score K r := funext (fun y=>normalized_physical _ b hr (hz y))
  refine ⟨actual_diffeo P hP hsmall,?_,hz,?_⟩
  · intro base
    funext y
    rw [literalN,exact_deviation b hr base P hP hsmall y]
    rfl
  rw [he]
  exact actual_score_from_uniform_raw P hP H hH hq ha hr hsm raw z

open ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.VisitShift

theorem scheduled_local_physical_score {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (hu : u∈Icc (0:ℝ) 1)
    (Z : Joint (Fin d)) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let L := (Precision.bits B K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let R := physicalClockRadius p q L r
    let Y := physicalClockRows terminal F hr hr1 x u
    let H := fun (z : Joint (Fin d)) w => ∑ j : Cube p,smoothHessian μ (R (.inl j)) (Y z (.inl j))
      (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    let Wt := fun z w=>Real.sqrt (blockReference (fun v=>H z v/a) w)
    let P := fittedCorrection terminal F hr hr1 x u
    let N := physicalN none r P
    let c := 12*priceC q*a
    (∃ e : Joint (Fin d)≃ₜJoint (Fin d),(∀ z,e z=z+P z) ∧ ContDiff ℝ ω e ∧ ContDiff ℝ ω e.symm) ∧
    (∀ base,literalN none r base P=N) ∧
    (∀ y,(Q none).comp (E₀ (fderiv ℝ P) y)=0) ∧
    Bound (b0 N Z) (Wt Z) c c ∧ Bound (b1 N Z) (Wt Z) c c ∧ Bound (b2 N Z) (Wt Z) c c := by
  intro p a q L F μ R Y H Wt P N c
  obtain ⟨_,hq,hq2,_,_,_,_⟩ := scheduled_row_inputs hB hK hdy hCut
  have ha : 0<a := Precision.a_pos (by omega)
  have ht (z n) := actual_fitted_correction_banks hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode terminal x hu z n
  have hzero (y) : Q none (P y)=0 := by
    ext i
    rcases i with ⟨k,i⟩
    cases k <;> simp [Q_apply,P,fittedCorrection]
  apply actual_physical_from_uniform P none hzero (ht Z 0).1 Wt (fun _ _=>Real.sqrt_nonneg _) hq ha hr
    (priceC_small hq hq2 hB hr hr1) _ Z
  intro z n hn
  exact ColdStartV13.ClockScheduledPhysicalSkewMark.bound_grow (fun _=>Real.sqrt_nonneg _) (ht z n).2
    (local_raw_cap hB hK hdy hCut hr hr1 hn) (local_raw_cap hB hK hdy hCut hr hr1 hn)

theorem scheduled_initial_physical_score {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (Z : VisitInitialMarkedClock.Joint (Fin d)) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let H := fun (z : VisitInitialMarkedClock.Joint (Fin d)) w=>∑ j : Clock p,
      smoothHessian μ (rootRadius p j) (F.rootSolve (projectBlock false z) (projectBlock true z) j)
        (WithLp.toLp 2 w) (WithLp.toLp 2 w)
    let Wt := fun z w=>Real.sqrt (blockReference (fun v=>H z v/a) w)
    let P := includeBlock true ∘ VisitInitialPhysicalMarks.read F t false
    let N := physicalN false 1 P
    let c := 12*priceC q*a
    (∃ e : VisitInitialMarkedClock.Joint (Fin d)≃ₜVisitInitialMarkedClock.Joint (Fin d),(∀ z,e z=z+P z) ∧ ContDiff ℝ ω e ∧ ContDiff ℝ ω e.symm) ∧
    (∀ base,literalN false 1 base P=N) ∧
    (∀ y,(Q false).comp (E₀ (fderiv ℝ P) y)=0) ∧
    Bound (b0 N Z) (Wt Z) c c ∧ Bound (b1 N Z) (Wt Z) c c ∧ Bound (b2 N Z) (Wt Z) c c := by
  intro p a q F μ H Wt P N c
  obtain ⟨_,hq,hq2,_,_,_,_⟩ := scheduled_row_inputs hB hK hdy hCut
  have ha : 0<a := Precision.a_pos (by omega)
  have hqi := (actual_velocity_prefactors hB hK hdy hCut).1
  have hsource (z : VisitInitialMarkedClock.Joint (Fin d)) {n : ℕ} (hn : n≤2) :=
    VisitInitialPhysicalMarks.actual_initial_marked_jets hB hK hdy hCut hk hU hsc hLip x₀ hmode ht z true (n:=n+1) (by omega) (by omega)
  have hR := (hsource Z (n:=0) (by decide)).1 false
  have hP := (includeBlock (ι:=Fin d) true).contDiff.comp hR
  have hzero (y) : Q false (P y)=0 := by
    ext i
    rcases i with ⟨k,i⟩
    cases k <;> simp [Q_apply,P,Function.comp_apply]
  apply actual_physical_from_uniform P false hzero hP Wt (fun _ _=>Real.sqrt_nonneg _) hq ha (r:=1) (by norm_num)
    (priceC_small hq hq2 hB (by norm_num) (by norm_num)) _ Z
  intro z n hn
  obtain ⟨hs,hh⟩ := hsource z hn
  let C := 14680064*(q⁻¹)^5*a
  have hnrm :
      allSplits (coeffTensor (jet P z (n+1))) C ∧
      allTests (coeffTensor (jet P z (n+1))) (fun _ w=>Wt z w) C := by
    rw [show P=includeBlock true ∘ VisitInitialPhysicalMarks.read F t false from rfl,
      lifted_output_coeffTensor true (VisitInitialPhysicalMarks.read F t false) (hs false)]
    exact hh.2 false
  have hraw : iteratedFDeriv ℝ (n+1) P z = ((n+1).factorial:ℝ) • jet P z (n+1) := by
    rw [jet,smul_smul,mul_inv_cancel₀ (by positivity : ((n+1).factorial:ℝ) ≠ 0),one_smul]
  rw [ColdStartV13.ClockActualFittedWeightedBanks.rawBank_fderiv]
  apply ColdStartV13.ClockScheduledPhysicalSkewMark.bound_grow (fun _=>Real.sqrt_nonneg _) _
    (initial_raw_cap hq hqi ha hn) (initial_raw_cap hq hqi ha hn)
  apply bound_endpointTensor
  · rw [hraw,coeffTensor_smul]
    exact (scaled_controls hnrm.1 hnrm.2 (by positivity)).1
  · rw [hraw,coeffTensor_smul]
    exact (scaled_controls hnrm.1 hnrm.2 (by positivity)).2

end
end ColdStartV13.VisitScheduledPhysicalScore
#print axioms ColdStartV13.VisitScheduledPhysicalScore.scheduled_local_physical_score
#print axioms ColdStartV13.VisitScheduledPhysicalScore.scheduled_initial_physical_score
