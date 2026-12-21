import ColdStartV13.VisitGaussianV0704Step116DecoderCommonReader
import ColdStartV13.VisitGaussianV0704Step107DecoderVirtualTags
import ColdStartV13.VisitGaussianV0704Step87DecoderRestrictedTape
import ColdStartV13.VisitGaussianV0704Step86DecoderCenterRMS

open private ColdStartV13.VisitGaussianV0704Step107DecoderVirtualTags.rootGain
  ColdStartV13.VisitGaussianV0704Step107DecoderVirtualTags.pack
  from ColdStartV13.VisitGaussianV0704Step107DecoderVirtualTags
namespace ColdStartV13.VisitGaussianV0704Step118DecoderVirtualRead
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitGaussianPhysicalBranch ColdStartV13.VisitDecoderArithmeticCore
open ColdStartV13.VisitProjectionCache ColdStartV13.VisitFiniteGaussianLaw ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse (CArray CNoise CRoot)
open ColdStartV13.VisitGaussianV0704Step86DecoderCenterRMS (exactExec)
open ColdStartV13.VisitGaussianV0704Step70LiteralLeafPrice (grad)
open ColdStartV13.VisitGaussianV0704Step08CacheRead
open ColdStartV13.VisitGaussianV0704Step99DecoderCacheGeometry (seedSlot pathAt get_actual published)
open ColdStartV13.VisitGaussianV0704Step107DecoderVirtualTags (levels Private reorder virtualTag coordinates)
open ColdStartV13.VisitGaussianV0704Step116DecoderCommonReader (input terminal smoothed terminal_eq)
open MeasureTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "Ω" => E×Realization d

def smoothSeed (C : Data d) (w : Ω) : E := toLp 2 ((source w.2).finish C.p).smooth

private theorem rootGain_at (C : Data d) (t : ℕ) (g₁ g₂ : ℝ) (w : Ω) :
    ColdStartV13.VisitGaussianV0704Step107DecoderVirtualTags.rootGain C (CArray C w.1 t g₁ g₂ w.2) none=CRoot C w.1 t g₁ g₂ w.2 ∧
    ∀ i : Fin (levels C),ColdStartV13.VisitGaussianV0704Step107DecoderVirtualTags.rootGain C (CArray C w.1 t g₁ g₂ w.2) (some i)=
      toLp 2 (CNoise C w.1 t g₁ g₂ w.2 (pathAt C.p i.val) .physical) := by
  have h : levels C+1=C.k/2 := by have := C.k16;unfold levels;omega
  refine ⟨?_,?_⟩
  · unfold ColdStartV13.VisitGaussianV0704Step107DecoderVirtualTags.rootGain CRoot VisitGaussianV0704Step09Chronology.rootDraw
    congr 1
  · intro i
    let a := CArray C w.1 t g₁ g₂ w.2
    let p := pathAt C.p i.val
    have e : Fin.cast (congrArg (actualCount C.p) h) (seedSlot C.p (levels C) (some i))=
        pickSlot (C.k/2) p := by
      apply Fin.ext
      change (pickSlot (levels C+1) p).val=(pickSlot (C.k/2) p).val
      rw [h]
    have he : ∃ q,(p,q)∈physicalWeights C.p (C.k/2) := by
      rw [←h]
      exact published C.p1 i.isLt
    change readBlock (Fin.cast (congrArg (actualCount C.p) h) (seedSlot C.p (levels C) (some i))) a = cachedGain p a
    rw [e]
    simp only [cachedGain,gain a p he,Option.getD_some,WithLp.toLp_ofLp]

private theorem packed (C : Data d) (z : (Option (Fin (levels C))→E)×(Private C→E))
    (i : Option (Fin (levels C)) ⊕ Private C) :
    ColdStartV13.VisitGaussianV0704Step107DecoderVirtualTags.pack C z (reorder C i)=i.elim z.1 z.2 := by
  refine (MeasurableEquiv.piCongrLeft_apply_apply (reorder C)
    (β:=fun _ : DecSlot C.p d C.q C.L (levels C)=>E) _ i).trans ?_
  cases i <;> rfl

/-- The transported virtual coordinates are pointwise exactly the
scalar root, decoder's zero-path gains, native role-tagged private
requests, and terminal decoder smoothing. -/
theorem coordinates_eq (C : Data d) (t : ℕ) (g₁ g₂ : ℝ) (w : Ω) :
    coordinates C t g₁ g₂ w=input C (CRoot C w.1 t g₁ g₂ w.2)
      (fun i=>toLp 2 (CNoise C w.1 t g₁ g₂ w.2 (pathAt C.p i.val) .physical))
      ((source w.2).step C.p t).fresh (smoothSeed C w) := by
  funext i
  obtain ⟨hRoot,hGain⟩:=rootGain_at C t g₁ g₂ w
  rcases i with i|i|⟨⟩|⟨⟩
  · change ColdStartV13.VisitGaussianV0704Step107DecoderVirtualTags.pack C _ (reorder C (.inl (some i)))=_
    exact (packed C _ (.inl (some i))).trans (hGain i)
  · change ColdStartV13.VisitGaussianV0704Step107DecoderVirtualTags.pack C _ (reorder C (.inr (.inl i)))=_
    exact packed C _ (.inr (.inl i))
  · change ColdStartV13.VisitGaussianV0704Step107DecoderVirtualTags.pack C _ (reorder C (.inl none))=_
    exact (packed C _ (.inl none)).trans hRoot
  · change ColdStartV13.VisitGaussianV0704Step107DecoderVirtualTags.pack C _ (reorder C (.inr (.inr ())))=_
    exact packed C _ (.inr (.inr ()))

/-- Same underlying virtual tape: evaluation by the common decoder
reader gives its actual first-leaf point output and unchanged smooth
Gaussian, not the corrected comparison leaf. -/
theorem actual (C : Data d) (X : E) (t : ℕ) (g₁ g₂ : ℝ) (w : Ω) :
    smoothed C (grad C) X (coordinates C t g₁ g₂ w)=
      exactExec C X t g₁ g₂ w+(Precision.ε₀ C.A C.k) • smoothSeed C w := by
  let n₀ := ((source w.2).step C.p t).fresh
  let n := CNoise C w.1 t g₁ g₂ w.2
  let z := CRoot C w.1 t g₁ g₂ w.2
  let l := initialDecoderPaths C.p (levels C)
  have hL : l.length=levels C := decoderPaths_length _ _
  have hB : (List.ofFn fun i : Fin (levels C)=>ofLp (toLp 2 (n (pathAt C.p i.val) .physical) : E))=
      l.map (fun p=>n p .physical) := by
    apply List.ext_getElem
    · simp only [List.length_ofFn,List.length_map,hL]
    · intro i h₁ h₂
      simp only [List.getElem_ofFn,List.getElem_map]
      rw [get_actual C.p (levels C) ⟨i,by simpa only [List.length_ofFn] using h₁⟩]
  have hN : cacheNoise (l.zip (l.map fun p=>n p .physical)) n₀=
      cacheNoise (l.zip (l.map fun p=>n p .physical)) n := by
    funext p r
    cases r <;> rfl
  rw [coordinates_eq,smoothed,terminal_eq]
  change toLp 2 ((decodeTraverse C.q C.L (levels C) (ofLp X) (ofLp z) (grad C)
    (cacheNoise (l.zip (List.ofFn fun i : Fin (levels C)=>ofLp (toLp 2 (n (pathAt C.p i.val) .physical) : E))) n₀)).output.getD 0)+
    (Precision.ε₀ C.A C.k) • smoothSeed C w=_
  rw [hB,hN,VisitGaussianV0704Step87DecoderRestrictedTape.from_cache C.q C.L (grad C) n (levels C),
    VisitGaussianV0704Step77DecoderZeroPath.actual C n X z]
  rfl

end
end ColdStartV13.VisitGaussianV0704Step118DecoderVirtualRead
#print axioms ColdStartV13.VisitGaussianV0704Step118DecoderVirtualRead.coordinates_eq
#print axioms ColdStartV13.VisitGaussianV0704Step118DecoderVirtualRead.actual
