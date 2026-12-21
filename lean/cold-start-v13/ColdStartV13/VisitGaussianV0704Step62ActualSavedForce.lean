import ColdStartV13.VisitGaussianV0704Step46ComparisonStateL2
import ColdStartV13.VisitGaussianPhysicalLeafPrice
import ColdStartV13.VisitGaussianOffTreeStoredForces

open private ColdStartV13.VisitGaussianOffTreeLayout.lookup
  from ColdStartV13.VisitGaussianOffTreeLayout
namespace ColdStartV13.VisitGaussianV0704Step62ActualSavedForce
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianOffTreeStoredForces (Consistent)
open ColdStartV13.VisitGaussianOffTreeHistoryState (Family)
open ColdStartV13.VisitGaussianV0704Step46ComparisonStateL2 (Moments stored)
open ColdStartV13.VisitStorageBridge
open ColdStartV13.VisitRMS (rms)
open ColdStartV13.VisitArrayConditioning MeasureTheory
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

/-- A missing address does not carry a force. Every address in an
actual coefficient row is present in its own scope, where this is
exactly the force of the saved numerical table. -/
def used {p : ℕ} (s : State p d) (a : Addr p) : E :=
  if (s.cfg.scope.getRow a).isSome then s.forces a else 0

theorem using_real_row {p : ℕ} {s : State p d} {a : Addr p} {row : Stored p d}
    (h : s.cfg.scope.getRow a=some row) : used s a=s.forces a := by
  simp only [used,h,Option.isSome_some,ite_true]

theorem label_lookup {p : ℕ} {s cfg : Config p d} (h : layout s=layout cfg) (a : Addr p) :
    (s.scope.getRow a).map label=(cfg.scope.getRow a).map label := by
  rw [ColdStartV13.VisitGaussianOffTreeLayout.lookup s.scope a,
    ColdStartV13.VisitGaussianOffTreeLayout.lookup cfg.scope a]
  exact congrArg (fun l : List (Key p→Option (Label p))=>(l[a.1]?).bind (fun f=>f a.2))
    (congrArg Layout.scope h)

private theorem zero_missing {p : ℕ} {s cfg : Config p d} (h : layout s=layout cfg)
    (a : Addr p) (e : cfg.scope.getRow a=none) : s.scope.getRow a=none := by
  cases A : s.scope.getRow a with
  | none => rfl
  | some row =>
    have q := label_lookup h a
    rw [A,e,Option.map_none,Option.map_some] at q
    cases q

/-- Qualitative and quantitative force growth at each actually
stored creator, before closing any stochastic maximum. The radius
is a deterministic property of its exact saved native address. -/
theorem actual {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Data d) (hmode₀ : ∀ x,C.U 0≤C.U x) {cfg : Config C.p d} {b k : ℕ}
    {s : Ω→State C.p d} (F : Family C b k cfg s) (M : Moments μ s)
    (hC : ∀w,Consistent C (s w)) (a : Addr C.p) :
    MemLp (fun w=>used (s w) a) 2 μ ∧
      rms μ (fun w=>used (s w) a)≤2*C.a*(rms μ (fun w=>stored (s w) a)+Real.sqrt (d:ℝ)) := by
  cases A : cfg.scope.getRow a with
  | none =>
    have e : (fun w=>used (s w) a)=(0 : Ω→E) := by
      funext w
      simp [used,zero_missing (F.layout w) a A]
    rw [e]
    refine ⟨MemLp.zero',?_⟩
    change lpNorm (0 : Ω→E) 2 μ≤2*C.a*(lpNorm (fun w=>stored (s w) a) 2 μ+Real.sqrt (d:ℝ))
    rw [lpNorm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) C.pars.1.le) (add_nonneg lpNorm_nonneg (Real.sqrt_nonneg _))
  | some row =>
    have pA : 90≤C.A := by have := C.hA;omega
    let P:=ColdStartV13.VisitCoefficients.fixed_parameters pA C.k16 (rfl : C.k=2^C.s) C.cut
    obtain ⟨hq,hq'⟩:=P.q_range
    have R := ((F.ready.1.ready P (by have := F.ready.2;omega)).stored a row A).shape.bounds hq hq'
    have H := VisitGaussianPhysicalLeafPrice.force_rms μ C hmode₀ R.1 R.2.1
      (fun w=>stored (s w) a) (M.saved a)
    have he : (fun w=>used (s w) a)=fun w=>C.frame.force row.radius (stored (s w) a) := by
      funext w
      have hLabel := label_lookup (F.layout w) a
      cases B : (s w).cfg.scope.getRow a with
      | none => simp only [A,B,Option.map_none,Option.map_some,reduceCtorEq] at hLabel
      | some x =>
        have hr : x.radius=row.radius := by
          simp only [A,B,Option.map_some] at hLabel
          exact congrArg Label.r (Option.some.inj hLabel)
        rw [using_real_row B,hC w a x B,show stored (s w) a=center (VisitGaussianOffTreeCompareCenter.withRow (s w) x) by
          simp only [stored,B,Option.elim_some],hr]
    rw [he]
    exact ⟨H.1,H.2⟩

end
end ColdStartV13.VisitGaussianV0704Step62ActualSavedForce
#print axioms ColdStartV13.VisitGaussianV0704Step62ActualSavedForce.actual
