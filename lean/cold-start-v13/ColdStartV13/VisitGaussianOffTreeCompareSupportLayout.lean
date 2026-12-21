import ColdStartV13.VisitGaussianOffTreeCompareVisit
import ColdStartV13.VisitGaussianOffTreeRequestLayout

namespace ColdStartV13.VisitGaussianOffTreeCompareSupport
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeRequestLayout
open ColdStartV13.VisitGaussianOffTreeSolve
open WithLp
noncomputable section
variable {d : ℕ}

private def blank {p : ℕ} : Noise p d := fun _ _=>0
private def g0 : Vec d→Vec d := fun _=>0

private theorem child_request {p : ℕ} (q L : ℝ) (k : ℕ) (cfg cfg' : Config p d)
    (e : Edge p) (h : (e,some cfg')∈childEntries q L g0 blank k cfg)
    (a : List (Edge p) × NoiseRole)
    (ha : a∈requests (internalConfigs q L g0 blank k cfg')) :
    a∈requests (internalConfigs q L g0 blank (k+1) cfg) := by
  obtain ⟨c,hc,he⟩:=List.mem_flatMap.mp ha
  apply List.mem_flatMap.mpr
  refine ⟨c,?_,he⟩
  rw [internalConfigs,List.mem_cons]
  right
  apply List.mem_flatMap.mpr
  exact ⟨(e,some cfg'),h,hc⟩

-- Evaluate layouts with the actual q,L; they must not be replaced by
-- zero when deriving the fixed coefficient/reference addresses.
def nativeSupport (C : Data d) (k : ℕ) (cfg : Config C.p d) :=
  requests (internalConfigs C.q C.L g0 blank k cfg)

theorem root_native (C : Data d) (k : ℕ) (cfg : Config C.p d)
    (role : NoiseRole) (h : role ∈ requestRoles cfg.task) :
    (cfg.path,role) ∈ nativeSupport C (k+1) cfg := by
  unfold nativeSupport requests
  rw [internalConfigs,List.flatMap_cons]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨role,h,rfl⟩)

theorem reference_subset (C : Data d) (k : ℕ) (s s' : State C.p d)
    (r : Addr C.p × ℝ) (hr : r∈activeRefs s.cfg.row)
    (hs : reference s r.1=some s') :
    ∀ a∈nativeSupport C k s'.cfg,a∈nativeSupport C (k+1) s.cfg := by
  have hc : referCfg s.cfg r.1=some s'.cfg := by
    change Option.map (fun c=>{s with cfg:=c}) (referCfg s.cfg r.1)=some s' at hs
    cases he:referCfg s.cfg r.1 with
    | none => simp [he] at hs
    | some c =>
      have H : ({s with cfg:=c}:State C.p d)=s' := Option.some.inj (by simpa only [he,Option.map_some] using hs)
      rw [←H]
  apply child_request C.q C.L k s.cfg s'.cfg (.reference r.1)
  unfold childEntries referenceEntries
  exact List.mem_append_left _ (List.mem_map.mpr ⟨r,hr,by rw [hc]⟩)

/-- The actual comparison child has the same fixed requests as the
nominal native child at the same label, without assuming the shift or
formal center is the same. -/
theorem output_subset (C : Data d) (k : ℕ) (s : State C.p d)
    (S G : Vec d) (i : Clock C.p) (hi : i∈outputClocks C.p s.cfg.task)
    (a : List (Edge C.p) × NoiseRole)
    (ha : a∈nativeSupport C k (outputCfg s.cfg (gridRows C.q C.L s.cfg S G) i)) :
    a∈nativeSupport C (k+1) s.cfg := by
  let T := generatedTable C.q C.L g0 blank k s.cfg
  have hgen : ∃ S' G',T=gridRows C.q C.L s.cfg S' G':=by
    unfold T generatedTable
    exact ⟨_,_,rfl⟩
  have hl : layout (outputCfg s.cfg (gridRows C.q C.L s.cfg S G) i)=
      layout (outputCfg s.cfg T i) := by
    obtain ⟨S',G',e⟩:=hgen
    rw [e]
    exact VisitGaussianOffTreeLayout.output C.q C.L rfl S G S' G' i
  have he : nativeSupport C k (outputCfg s.cfg (gridRows C.q C.L s.cfg S G) i)=
      nativeSupport C k (outputCfg s.cfg T i) :=
    requests_eq C.q C.L g0 g0 blank blank k hl
  rw [he] at ha
  apply child_request C.q C.L k s.cfg (outputCfg s.cfg T i) (.output i.val) _ a ha
  unfold childEntries
  exact List.mem_append_right _ (List.mem_map.mpr ⟨i,hi,rfl⟩)

end
end ColdStartV13.VisitGaussianOffTreeCompareSupport
#print axioms ColdStartV13.VisitGaussianOffTreeCompareSupport.root_native
#print axioms ColdStartV13.VisitGaussianOffTreeCompareSupport.reference_subset
#print axioms ColdStartV13.VisitGaussianOffTreeCompareSupport.output_subset
