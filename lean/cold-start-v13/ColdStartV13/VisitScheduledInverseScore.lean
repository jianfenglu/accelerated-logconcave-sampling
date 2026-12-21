import ColdStartV13.VisitInverseScoreBanks
import ColdStartV13.VisitInitialPhysicalMarks
open private ColdStartV13.ClockActualFittedWeightedBanks.rawBank_fderiv from ColdStartV13.ClockActualFittedWeightedBanks
open private ColdStartV13.ClockScheduledPhysicalSkewMark.bound_grow from ColdStartV13.ClockScheduledPhysicalSkewMark
namespace ColdStartV13.VisitScheduledInverseScore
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
def priceC (q : ℝ) := (2:ℝ)^30*(q⁻¹)^9

theorem priceC_small {q : ℝ} (hq : 0<q) (hq2 : q≤1/2) {B : ℕ} (hB : 90≤B) {r : ℝ} (hr : 0<r) (hr1 : r≤1) :
    priceC q*(q^B*r)≤1/2 := by
  have hq1 : q≤1 := hq2.trans (by norm_num)
  have hx : q^(B-9)≤(1/2:ℝ)^31 :=
    (pow_le_pow_of_le_one hq.le hq1 (by omega : 31≤B-9)).trans (pow_le_pow_left₀ hq.le hq2 _)
  have e : q^B=q^9*q^(B-9) := by rw [←pow_add,show 9+(B-9)=B by omega]
  rw [priceC,e,inv_pow]
  have he : (2:ℝ)^30*(q^9)⁻¹*(q^9*q^(B-9)*r)=2^30*q^(B-9)*r := by field_simp
  rw [he]
  exact (mul_le_of_le_one_right (by positivity) hr1).trans ((mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ)≤2^30)).trans_eq (by norm_num))

theorem actual_score_from_uniform_raw {I : Type} [Fintype I] [DecidableEq I] (P : V I→V I)
    (hP : ContDiff ℝ ω P) (H : V I→(I→ℝ)→ℝ) (hH : ∀ z w,0≤H z w)
    {q a r : ℝ} (hq : 0<q) (ha : 0<a) (hr : 0<r)
    (hsm : priceC q*(a*r)≤1/2)
    (raw : ∀ z n,n≤2→Bound (rawBank (fderiv ℝ P) z n) (H z) (priceC q*(a*r)) (priceC q*(a*r)))
    (z : V I) :
    let K := fderiv ℝ P
    let N := score K r
    let c := 12*priceC q*a
    Bound (b0 N z) (H z) c c ∧ Bound (b1 N z) (H z) c c ∧ Bound (b2 N z) (H z) c c := by
  intro K N c
  have hK : ContDiff ℝ 2 K := hP.fderiv_right (by simp)
  have hB (y) := native_raw_to_banks K y hK (H y) (raw y 0 (by decide)) (raw y 1 (by decide)) (raw y 2 (by decide))
  have hm : 0≤priceC q*(a*r) := by unfold priceC;positivity
  have hinv (y) : ‖K y‖≤1/2 := (b0_op_of_splits K y hm (hB y).1.1).trans hsm
  have hh := normalized_score_banks K hK z (H z) (hH z) hr hm hsm hinv (hB z).1 (hB z).2.1 (hB z).2.2
  have e : r⁻¹*(12*(priceC q*(a*r)))=c := by dsimp [c];field_simp
  dsimp only at hh
  rwa [e] at hh

theorem local_raw_cap {A K s n : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {r : ℝ} (hr : 0<r) (_hr1 : r≤1) (hn : n≤2) :
    let p := s*A
    let q := Precision.q A K
    let a := Precision.a A K
    let σ := r*(q^2/2)
    let c := ((n+1).factorial:ℝ)*(a*rowBound p q*(16*r)^(n+1)*σ/σ^(n+1))
    c+c≤priceC q*(a*r) := by
  intro p q a σ c
  obtain ⟨hi,_,hRow⟩ := actual_velocity_prefactors hA hK hdy hCut
  have hq : 0<q := Precision.q_pos (by omega)
  have ha : 0<a := Precision.a_pos (by omega)
  have hf : ((n+1).factorial:ℝ)≤6 := by interval_cases n <;> norm_num [Nat.factorial]
  have hσ := literal_scale_cancel hr hq hi (n:=n+1) (by omega) (by omega)
  have hrb : 0≤rowBound p q := by unfold rowBound; positivity
  have hcap : c≤6*(a*(896*(q⁻¹)^5))*(16384*r*(q⁻¹)^4) := by
    calc
      _=(((n+1).factorial:ℝ)*(a*rowBound p q))*((16*r)^(n+1)*σ/σ^(n+1)) := by dsimp [c];ring
      _≤_:=mul_le_mul (mul_le_mul hf (mul_le_mul_of_nonneg_left hRow ha.le) (mul_nonneg ha.le hrb) (by norm_num))
        hσ (by positivity) (by positivity)
  have he : 2*(6*(a*(896*(q⁻¹)^5))*(16384*r*(q⁻¹)^4))=176160768*(q⁻¹)^9*(a*r) := by ring
  exact ((add_le_add hcap hcap).trans_eq ((two_mul _).symm.trans he)).trans (by unfold priceC;gcongr;norm_num)

theorem initial_raw_cap {q a : ℝ} (hq : 0<q) (hqi : 1≤q⁻¹) (ha : 0<a) {n : ℕ} (hn : n≤2) :
    ((n+1).factorial:ℝ)*(14680064*(q⁻¹)^5*a)≤priceC q*(a*1) := by
  have hf : ((n+1).factorial:ℝ)≤6 := by interval_cases n <;> norm_num [Nat.factorial]
  calc
    _ ≤ 6 * (14680064*(q⁻¹)^5*a) := mul_le_mul_of_nonneg_right hf (by positivity)
    _ = 88080384*(q⁻¹)^5*a := by ring
    _ ≤ _ := by unfold priceC;rw [mul_one];gcongr <;> norm_num

open ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.VisitShift

theorem scheduled_local_inverse_score {B K s d : ℕ}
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
    let N := score (fderiv ℝ P) r
    let c := 12*priceC q*a
    Bound (b0 N Z) (Wt Z) c c ∧ Bound (b1 N Z) (Wt Z) c c ∧ Bound (b2 N Z) (Wt Z) c c := by
  intro p a q L F μ R Y H Wt P N c
  obtain ⟨_,hq,hq2,_,_,_,_⟩ := scheduled_row_inputs hB hK hdy hCut
  have ha : 0<a := Precision.a_pos (by omega)
  have ht (z n) := actual_fitted_correction_banks hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode terminal x hu z n
  apply actual_score_from_uniform_raw P (ht Z 0).1 Wt (fun _ _=>Real.sqrt_nonneg _) hq ha hr
    (priceC_small hq hq2 hB hr hr1) _ Z
  intro z n hn
  exact ColdStartV13.ClockScheduledPhysicalSkewMark.bound_grow (fun _=>Real.sqrt_nonneg _) (ht z n).2
    (local_raw_cap hB hK hdy hCut hr hr1 hn) (local_raw_cap hB hK hdy hCut hr hr1 hn)

theorem scheduled_initial_inverse_score {B K s d : ℕ}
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
    let N := score (fderiv ℝ P) 1
    let c := 12*priceC q*a
    Bound (b0 N Z) (Wt Z) c c ∧ Bound (b1 N Z) (Wt Z) c c ∧ Bound (b2 N Z) (Wt Z) c c := by
  intro p a q F μ H Wt P N c
  obtain ⟨_,hq,hq2,_,_,_,_⟩ := scheduled_row_inputs hB hK hdy hCut
  have ha : 0<a := Precision.a_pos (by omega)
  have hqi := (actual_velocity_prefactors hB hK hdy hCut).1
  have hsource (z : VisitInitialMarkedClock.Joint (Fin d)) {n : ℕ} (hn : n≤2) :=
    VisitInitialPhysicalMarks.actual_initial_marked_jets hB hK hdy hCut hk hU hsc hLip x₀ hmode ht z true (n:=n+1) (by omega) (by omega)
  have hR := (hsource Z (n:=0) (by decide)).1 false
  have hP := (includeBlock (ι:=Fin d) true).contDiff.comp hR
  apply actual_score_from_uniform_raw P hP Wt (fun _ _=>Real.sqrt_nonneg _) hq ha (r:=1) (by norm_num)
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
end ColdStartV13.VisitScheduledInverseScore
#print axioms ColdStartV13.VisitScheduledInverseScore.scheduled_local_inverse_score
#print axioms ColdStartV13.VisitScheduledInverseScore.scheduled_initial_inverse_score
