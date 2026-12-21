import ColdStartV13.VisitGaussianV0704NativeCompareStoreL2
import ColdStartV13.VisitGaussianNativeComparisonStep
import ColdStartV13.VisitGaussianV0704Step43RootMoments
import ColdStartV13.VisitGaussianPhysicalFitMoments
import ColdStartV13.VisitGaussianOffTreeOutputIH

open private ColdStartV13.VisitGaussianOffTreeOutputIH.center_transport
  from ColdStartV13.VisitGaussianOffTreeOutputIH
open private ColdStartV13.VisitGaussianV0704Step46ComparisonStateL2.len_layout
  from ColdStartV13.VisitGaussianV0704NativeCompareStoreL2
namespace ColdStartV13.VisitGaussianV0704Step46ComparisonStateL2
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeCompareCenter
open ColdStartV13.VisitGaussianOffTreeCompareRoot ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianOffTreeHistoryState ColdStartV13.VisitGaussianOffTreeSolve
open ColdStartV13.VisitGaussianOffTreeLive ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitGaussianV0704Step43RootMoments
open MeasureTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => ColdStartV13.VisitArrayConditioning.Space d

set_option maxHeartbeats 440000 in
/-- Qualitative moments after an original numerical comparison
solve. This is *not* a fixed-center Gaussian assumption: W and G
may be jointly random with the entering history. The genuine
cursor law provides their own finite marginals independently of
this argument, which then preserves precisely the old stored solves. -/
theorem output {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Data d) {b k : ℕ} {cfg : Config C.p d} {s : Ω→State C.p d}
    (F : Family C b (k+1) cfg s) (M : Moments μ s) (v : Ω→Step d)
    (hW : MemLp (fun w=>(v w).W) 2 μ) (hG : MemLp (fun w=>(v w).G) 2 μ)
    (vW : ∀w,(v w).W=normalizedW C (s w) (v w).S) (i : Clock C.p) :
    Moments μ (fun w=>advance C (s w) (valid C (F.live w)) (v w) i) := by
  let S := fun w=>(v w).S
  let W := fun w=>(v w).W
  let G := fun w=>(v w).G
  let hv := valid C F.ready
  let hs := fun w=>valid C (F.live w)
  let T := fun w=>gridRows C.q C.L (s w).cfg (ofLp (S w)) (ofLp (G w))
  let Q := fun w=>forceFit C (hs w) (center (s w)) (W w,G w)
  let out := fun w=>VisitGaussianOffTreeCompareVisit.output (s w) (T w) (Q w) i
  have hOut : (fun w=>advance C (s w) (valid C (F.live w)) (v w) i)=out := by
    funext w
    simp only [advance,T,Q,out,S,W,G,vW w]
    rfl
  have hl w := ColdStartV13.VisitGaussianV0704Step46ComparisonStateL2.len_layout (F.layout w)
  have hGood (w : Ω) : Good (s w).cfg := (shapes C (F.live w).1).1
  have hr (w : Ω) : (s w).cfg.row.radius=cfg.row.radius :=
    congrArg (Label.r ∘ Layout.row) (F.layout w)
  have hd (w : Ω) : (s w).cfg.row.speed=cfg.row.speed :=
    congrArg (Label.δ ∘ Layout.row) (F.layout w)
  have hR (w : Ω) : radiusRatio C (s w)=VisitScales.R C.q (cfg.row.radius*cfg.row.speed) := by
    simp only [radiusRatio,hr w,hd w]
  have hF := VisitGaussianPhysicalFitMoments.finite μ C hv (fun w=>center (s w)) W G M.center hW hG
  have fit_eq (w : Ω) :
      fit C (hs w) (center (s w)) (W w,G w)=fit C hv (center (s w)) (W w,G w) :=
    ColdStartV13.VisitGaussianOffTreeOutputIH.center_transport C _ _ (hr w) (hR w) (hd w) _ _
  have hGrid (w : Ω) (j : Cube C.p) :
      center (withRow (out w) (T w j))=fit C hv (center (s w)) (W w,G w) j := by
    have h := grid_eq C (s w) (hGood w) (hs w) (S w) (G w) i j
    change center (withRow (VisitGaussianOffTreeCompareVisit.output (s w) (T w)
      (forceFit C (hs w) (center (s w)) (normalizedW C (s w) (S w),G w)) i) (T w j)) =
      fit C (hs w) (center (s w)) (normalizedW C (s w) (S w),G w) j at h
    have hn : normalizedW C (s w) (S w)=W w := (vW w).symm
    rw [hn] at h
    exact h.trans (congrFun (fit_eq w) j)
  rw [hOut]
  refine ⟨?_,?_⟩
  · have e : (fun w=>center (out w))=(fun w=>fit C hv (center (s w)) (W w,G w) (outIndex i)) := by
      funext w
      have h := output_eq C (s w) (hGood w) (hs w) (S w) (G w) i
      change center (VisitGaussianOffTreeCompareVisit.output (s w) (T w)
        (forceFit C (hs w) (center (s w)) (normalizedW C (s w) (S w),G w)) i) =
        fit C (hs w) (center (s w)) (normalizedW C (s w) (S w),G w) (outIndex i) at h
      have hn : normalizedW C (s w) (S w)=W w := (vW w).symm
      rw [hn] at h
      exact h.trans (congrFun (fit_eq w) (outIndex i))
    rw [e]
    exact (hF (outIndex i)).1
  · rintro ⟨n,key⟩
    by_cases h:n<cfg.scope.length
    · have e (w : Ω) : stored (out w) (n,key)=stored (s w) (n,key) :=
        stored_old (s w) (T w) (Q w) i (hGood w) (n,key) ((hl w).symm ▸ h)
      rw [show (fun w=>stored (out w) (n,key))=(fun w=>stored (s w) (n,key)) from funext e]
      exact M.saved (n,key)
    · by_cases he:n=cfg.scope.length
      · cases key with
        | inl j =>
          have e : (fun w=>stored (out w) (n,Sum.inl j))=fun _=>0 := by
            funext w
            unfold stored
            change (((s w).cfg.scope++[_] : Scope C.p d).getRow (n,Sum.inl j)).elim _ _=_
            rw [show n=(s w).cfg.scope.length by rwa [hl w],Scope.getRow_append_index]
            rfl
          rw [e]
          exact MemLp.zero'
        | inr j =>
          have e : (fun w=>stored (out w) (n,Sum.inr j))=
              fun w=>fit C hv (center (s w)) (W w,G w) j := by
            funext w
            unfold stored
            change (((s w).cfg.scope++[_] : Scope C.p d).getRow (n,Sum.inr j)).elim _ _=_
            rw [show n=(s w).cfg.scope.length by rwa [hl w],Scope.getRow_append_index]
            exact hGrid w j
          rw [e]
          exact (hF j).1
      · have e : (fun w=>stored (out w) (n,key))=fun _=>0 := by
          funext w
          unfold stored
          rw [Scope.getRow_of_outside]
          · rfl
          · change ((s w).cfg.scope++[_] : Scope C.p d).length≤n
            simp only [List.length_append,List.length_singleton,hl w]
            omega
        rw [e]
        exact MemLp.zero'

end
end ColdStartV13.VisitGaussianV0704Step46ComparisonStateL2
#print axioms ColdStartV13.VisitGaussianV0704Step46ComparisonStateL2.root
#print axioms ColdStartV13.VisitGaussianV0704Step46ComparisonStateL2.output
