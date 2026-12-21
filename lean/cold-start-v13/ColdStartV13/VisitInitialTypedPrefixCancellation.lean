import ColdStartV13.VisitInitialActualSignedPrefix

namespace ColdStartV13.VisitInitialTypedPrefixCancellation
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitInitialPhysicalPrefix
open ColdStartV13.VisitInitialActualSignedPrefix ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualNativeMomentumEnergy ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open scoped ContDiff BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Op" => (X→L[ℝ]X)

open ColdStartV13.ComparisonTableBounds

def rawReadRoot {n : ℕ} (y : State d (n+1)) : X :=
  readBlock (0:Fin (n+1)) y.2

def rawS {m n : ℕ} {q L : ℝ} (F : Frame m q L X) (u : ℝ×State d (n+1)) : Op :=
  fderiv ℝ (B F u.1 u.2.1) (rawReadRoot u.2)-1

def rawD {m n : ℕ} {q L : ℝ} (F : Frame m q L X) (u : ℝ×State d (n+1)) : Op :=
  fderiv ℝ (fun x=>B F u.1 x (rawReadRoot u.2)) u.2.1

theorem raw_blocks_continuous {m n : ℕ} {q L : ℝ} (F : Frame m q L X) (hm : 1≤m)
    (hF : ∀ j,ContDiff ℝ 3 (F.force (rootRadius m j))) :
    Continuous (rawS (n:=n) F) ∧ Continuous (rawD (n:=n) F) := by
  let T := fun u : ℝ×State d (n+1)=>(u.1,(u.2.1,rawReadRoot u.2))
  have hz : Continuous (rawReadRoot (d:=d) (n:=n)) :=
    (readBlock (d:=d) (0:Fin (n+1))).continuous.comp continuous_snd
  have hT : Continuous T := continuous_fst.prodMk
    ((continuous_fst.comp continuous_snd).prodMk (hz.comp continuous_snd))
  have h := native_blocks_continuous F hm hF
  have hsEq : rawS (n:=n) F =
      (fun u : ℝ×(X×X)=>fderiv ℝ (B F u.1 u.2.1) u.2.2-1) ∘ T := by
    funext u
    rfl
  have hdEq : rawD (n:=n) F =
      (fun u : ℝ×(X×X)=>fderiv ℝ (fun x=>B F u.1 x u.2.2) u.2.1) ∘ T := by
    funext u
    rfl
  rw [hsEq,hdEq]
  exact ⟨h.1.comp hT,h.2.comp hT⟩

theorem raw_prefix_pointwise {m n : ℕ} {q L : ℝ} (F : Frame m q L X) (hm : 1≤m)
    (hF : ∀ j,ContDiff ℝ 3 (F.force (rootRadius m j))) (N : ℕ)
    (hN : N*2^m<(2^m)^2) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    {p : ℝ} (hp : 0<p) (b : Fin (n+1)→ℝ) (y : State d (n+1)) :
    signedFejer m (fun t=>contraction (sourceQ Λ p (rawRead b y))
      (neumannPrefix (rawS F (t,y)) (rawD F (t,y)) N))=0 :=
  native_point_cancel F hm hF N hN Λ hp b y

theorem clock_prefix {m n : ℕ} {q L : ℝ} (F : Frame m q L X) (hm : 1≤m)
    (hF : ∀ j,ContDiff ℝ 3 (F.force (rootRadius m j))) (N : ℕ)
    (hN : N*2^m<(2^m)^2) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    {p : ℝ} (hp : 0<p) (b : Fin (n+1)→ℝ) (μ : Measure (State d (n+1))) [SFinite μ]
    (Q : State d (n+1)→Op) (hQ : Continuous Q) (hQi : Integrable (fun y=>‖Q y‖) μ)
    (hQQ : ∀ᵐ y ∂μ,Q y=sourceQ Λ p (rawRead b y))
    (hcap : ∀ u : ℝ×State d (n+1),u.1∈Icc (0:ℝ) (1/2) → ‖rawS F u‖≤1 ∧ ‖rawD F u‖≤1) :
    signedFejer m (fun t=>∫ y,
      contraction (sourceQ Λ p (rawRead b y)) (neumannPrefix (rawS F (t,y)) (rawD F (t,y)) N) ∂μ)=0 := by
  obtain ⟨hS,hD⟩ := raw_blocks_continuous (n:=n) F hm hF
  have hzero : ∀ᵐ y ∂μ,signedFejer m (fun t=>
      contraction (Q y) (neumannPrefix (rawS F (t,y)) (rawD F (t,y)) N))=0 := by
    filter_upwards [hQQ] with y hy
    rw [hy]
    exact raw_prefix_pointwise F hm hF N hN Λ hp b y
  have h := compact_signed_cancel μ m N Q (rawS F) (rawD F) hQ hQi hS hD hcap hzero
  have he (t : ℝ) :
      (∫ y,contraction (Q y) (neumannPrefix (rawS F (t,y)) (rawD F (t,y)) N) ∂μ) =
      (∫ y,contraction (sourceQ Λ p (rawRead b y)) (neumannPrefix (rawS F (t,y)) (rawD F (t,y)) N) ∂μ) :=
    integral_congr_ae (hQQ.mono fun y hy=>by
      change contraction (Q y) _=contraction (sourceQ Λ p (rawRead b y)) _
      rw [hy])
  simp_rw [he] at h
  exact h

#print axioms raw_blocks_continuous
#print axioms raw_prefix_pointwise
#print axioms clock_prefix
end
end ColdStartV13.VisitInitialTypedPrefixCancellation
