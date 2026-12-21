import ColdStartV13.VisitInitialPhysicalPrefix
import ColdStartV13.VisitInitialMomentumTimeThirdJet
import ColdStartV13.VisitInitialSourceQIntegrable

namespace ColdStartV13.VisitInitialActualSignedPrefix
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap Finset
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitInitialSourceQSymmetry
open ColdStartV13.VisitInitialPhysicalPrefix ColdStartV13.VisitInitialOperationalNeumannBound
open ColdStartV13.VisitInitialPhysicalCotangent ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitInitialFibreMarkedEnergy
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitInitialSourceQIntegrable
open ColdStartV13.ImplicitRowMap ColdStartV13.InitialRow
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.GibbsCurvature ColdStartV13.GainActualForwardClock ColdStartV13.ForceMixing
open scoped RealInnerProductSpace BigOperators ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Op" => (X→L[ℝ]X)

def coords : Op→+* Matrix (Fin d) (Fin d) ℝ :=
  (LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin d) ℝ).toBasis).toRingHom.comp ContinuousLinearMap.toLinearMapRingHom

theorem coordinate_prefix (S D : Op) (N : ℕ) :
    coordinate (neumannPrefix S D N)=neumannPrefix (coordinate S) (coordinate D) N := by
  change coords (neumannPrefix S D N)=neumannPrefix (coords S) (coords D) N
  simp only [neumannPrefix,map_sum,map_mul,map_pow,map_neg]

theorem force_rows {m : ℕ} {q L : ℝ} (F : Frame m q L X)
    (hF : ∀ j,ContDiff ℝ 3 (F.force (rootRadius m j))) (j : Clock m) :
    ContDiff ℝ 3 (fun y : X×X=>QF F y.1 y.2 j) := by
  have hR : ContDiff ℝ 3 (fun y : X×X=>rootRight m y.1 y.2) := by
    apply contDiff_pi.mpr
    intro i
    exact contDiff_fst.add (contDiff_snd.const_smul _)
  have hT := solve_contDiff (rootMatrix m) (fun i=>F.force (rootRadius m i))
    F.root_force_lip hF (by norm_num : (3 : WithTop ℕ∞)≠0) F.root_row F.root_contract
  exact (hF j).comp ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Clock m=>X) j).contDiff.comp
    (hT.comp hR))

theorem native_blocks_continuous {m : ℕ} {q L : ℝ} (F : Frame m q L X) (hm : 1≤m)
    (hF : ∀ j,ContDiff ℝ 3 (F.force (rootRadius m j))) :
    Continuous (fun y : ℝ×(X×X)=>fderiv ℝ (B F y.1 y.2.1) y.2.2-1) ∧
    Continuous (fun y : ℝ×(X×X)=>fderiv ℝ (fun x=>B F y.1 x y.2.2) y.2.1) := by
  let B' := fun y : ℝ×(X×X)=>B F y.1 y.2.1 y.2.2
  have hB : ContDiff ℝ 3 B' := by
    have H := (initialMomentumAt_contDiff_three F hm hF).comp
      ((((contDiff_const (c:=(2:ℝ))).mul contDiff_fst).prodMk
        (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd))
    have he : B'=(fun y : ℝ×(X×X)=>initialMomentumAt F hm ((2*y.1,y.2.1),y.2.2)) :=
      funext (fun y=>(initial_is_b F hm y.1 y.2.1 y.2.2).symm)
    rw [he]
    exact H
  let IZ : X→L[ℝ](ℝ×(X×X)) := (0 : X→L[ℝ]ℝ).prod ((0 : X→L[ℝ]X).prod (ContinuousLinearMap.id ℝ X))
  let IX : X→L[ℝ](ℝ×(X×X)) := (0 : X→L[ℝ]ℝ).prod ((ContinuousLinearMap.id ℝ X).prod (0 : X→L[ℝ]X))
  have hZ (a : ℝ×(X×X)) : fderiv ℝ (B F a.1 a.2.1) a.2.2=(fderiv ℝ B' a).comp IZ := by
    have hI : HasFDerivAt (fun w : X=>(a.1,(a.2.1,w))) IZ a.2.2 :=
      (hasFDerivAt_const a.1 a.2.2).prodMk
        ((hasFDerivAt_const a.2.1 a.2.2).prodMk (hasFDerivAt_id a.2.2))
    exact (((hB.differentiable (by norm_num) a).hasFDerivAt).comp a.2.2 hI).fderiv
  have hX (a : ℝ×(X×X)) : fderiv ℝ (fun x=>B F a.1 x a.2.2) a.2.1=(fderiv ℝ B' a).comp IX := by
    have hI : HasFDerivAt (fun x : X=>(a.1,(x,a.2.2))) IX a.2.1 :=
      (hasFDerivAt_const a.1 a.2.1).prodMk
        ((hasFDerivAt_id a.2.1).prodMk (hasFDerivAt_const a.2.2 a.2.1))
    exact (((hB.differentiable (by norm_num) a).hasFDerivAt).comp a.2.1 hI).fderiv
  simp_rw [hZ,hX]
  have hb := hB.continuous_fderiv (by norm_num)
  exact ⟨(((compL ℝ X (ℝ×(X×X)) X).flip IZ).continuous.comp hb).sub continuous_const,
    ((compL ℝ X (ℝ×(X×X)) X).flip IX).continuous.comp hb⟩

/-- The pointwise contraction is literally the exact finite signed
Fejér cancellation, with the physical Euclidean trace and actual
conditional momentum derivative. -/
theorem native_point_cancel {m n : ℕ} {q L : ℝ} (F : Frame m q L X) (hm : 1≤m)
    (hF : ∀ j,ContDiff ℝ 3 (F.force (rootRadius m j))) (N : ℕ)
    (hN : N*2^m<(2^m)^2) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    {p : ℝ} (hp : 0<p) (b : Fin (n+1)→ℝ) (y : State d (n+1)) :
    let z := readBlock (0:Fin (n+1)) y.2
    signedFejer m (fun t=>contraction (sourceQ Λ p (rawRead b y)) (neumannPrefix
      (fderiv ℝ (B F t y.1) z-1) (fderiv ℝ (fun x=>B F t x z) y.1) N))=0 := by
  intro z
  have hRows (j : Clock m) : Differentiable ℝ (fun yz : X×X=>QF F yz.1 yz.2 j) :=
    (force_rows F hF j).differentiable (by norm_num)
  have hZ (j : Clock m) : DifferentiableAt ℝ (fun w=>QF F y.1 w j) z := by
    have hI : Differentiable ℝ (fun w : X=>(y.1,w)) :=
      (differentiable_const _).prodMk differentiable_id
    exact ((hRows j).comp hI).differentiableAt
  have hX (j : Clock m) : DifferentiableAt ℝ (fun x=>QF F x z j) y.1 := by
    have hI : Differentiable ℝ (fun x : X=>(x,z)) :=
      differentiable_id.prodMk (differentiable_const _)
    exact ((hRows j).comp hI).differentiableAt
  have h := actual_finite_trace F hm N hN Λ p b y hZ hX
  change signedFejer m (fun t=>test (coordinate (sourceQ Λ p (rawRead b y))) (neumannPrefix
    (coordinate (fderiv ℝ (B F t y.1) z-1)) (coordinate (fderiv ℝ (fun x=>B F t x z) y.1)) N))=0 at h
  simpa only [contraction,actual_contraction_frob Λ hp,coordinate_prefix] using h

#print axioms coordinate_prefix
#print axioms native_blocks_continuous
#print axioms native_point_cancel
end
end ColdStartV13.VisitInitialActualSignedPrefix
