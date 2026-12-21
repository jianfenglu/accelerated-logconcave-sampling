import ColdStartV13.VisitGaussianV0704Step101DecoderExecutableSupport
import ColdStartV13.VisitDecoderArithmeticCore
import ColdStartV13.VisitGaussianV0704Step98DecoderNativeTags

namespace ColdStartV13.VisitGaussianV0704Step116DecoderCommonReader
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareSupport (nativeSupport)
open ColdStartV13.VisitGaussianOffTreeRequestLayout (requests_eq)
open ColdStartV13.VisitGaussianOffTreeLayout (layout)
open ColdStartV13.VisitDecoderArithmeticCore ColdStartV13.VisitProjectionCache
open ColdStartV13.VisitFiniteGaussianLaw ColdStartV13.VisitGaussianSupply ColdStartV13.VisitArrayConditioning
open WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
abbrev N (C : Data d) := C.k/2-1
abbrev A (C : Data d) := DecSlot C.p d C.q C.L (N C)

/-- Finite runtime view of the real decoder source. The state of the
auxiliary renderer and its address requests are unchanged. -/
def input (C : Data d) (z : E) (g : Fin (N C)→E) (n : Noise C.p d) (last : E) : A C→E
  | .inl i=>g i
  | .inr (.inl i)=>let a := (decRequests C.p d C.q C.L (N C)).get i
    toLp 2 (n a.1 a.2)
  | .inr (.inr (.inl ()))=>z
  | .inr (.inr (.inr ()))=>last

open Classical in
def fresh (C : Data d) (a : A C→E) : Noise C.p d := fun path role=>
  if h : (path,role)∈decRequests C.p d C.q C.L (N C) then
    ofLp (a (.inr (.inl (Classical.choose (List.mem_iff_get.mp h)))))
  else 0

def entries (C : Data d) (a : A C→E) : Cache C.p d :=
  (initialDecoderPaths C.p (N C)).zip (List.ofFn fun i=>ofLp (a (.inl i)))

def terminal (C : Data d) (g : Vec d→Vec d) (X : E) (a : A C→E) : E :=
  toLp 2 ((decodeTraverse C.q C.L (N C) (ofLp X) (ofLp (a (.inr (.inr (.inl ())))))
    g (cacheNoise (entries C a) (fresh C a))).output.getD 0)

def smoothed (C : Data d) (g : Vec d→Vec d) (X : E) (a : A C→E) : E :=
  terminal C g X a+(Precision.ε₀ C.A C.k) • a (.inr (.inr (.inr ())))

private theorem fresh_eq (C : Data d) (z : E) (g : Fin (N C)→E) (n : Noise C.p d) (last : E)
    (a : List (Edge C.p)×NoiseRole) (h : a∈decRequests C.p d C.q C.L (N C)) :
    fresh C (input C z g n last) a.1 a.2=n a.1 a.2 := by
  rcases a with ⟨path,role⟩
  simp only [fresh,dite_eq_left h,input,Classical.choose_spec (List.mem_iff_get.mp h),WithLp.ofLp_toLp]

/-- The common finite executable decoder has exactly the original
output on any actual source, including original private reference
calls. This is pointwise, before any source-law substitution. -/
theorem terminal_eq (C : Data d) (g : Vec d→Vec d) (X z : E)
    (base : Fin (N C)→E) (n : Noise C.p d) (last : E) :
    terminal C g X (input C z base n last)=
      toLp 2 ((decodeTraverse C.q C.L (N C) (ofLp X) (ofLp z) g
        (cacheNoise ((initialDecoderPaths C.p (N C)).zip (List.ofFn fun i=>ofLp (base i))) n)).output.getD 0) := by
  let a := input C z base n last
  let l := entries C a
  let s := initialCfg .decode (ofLp X) (ofLp z) (firstRoot C.p)
  have hReq : nativeSupport C (N C) s=decRequests C.p d C.q C.L (N C) := by
    exact decRequests_actual (p:=C.p) C.q C.L (N C) _ _ (ofLp X) (ofLp z)
  have he := VisitGaussianV0704Step101DecoderExecutableSupport.actual C g
    (cacheNoise l (fresh C a)) (cacheNoise l n) (fun _=>rfl) (N C) s
    (fun p hp=>by
      rw [hReq] at hp
      have hf := fresh_eq C z base n last p hp
      rcases p with ⟨v,r⟩
      cases r <;> first | rfl | exact hf)
  exact congrArg (fun r : Result d=>(toLp 2 (r.output.getD 0) : E)) he

/-- Real execution is a pointwise specialization of the same finite
reader as the virtual tape used for Gaussian analysis. -/
theorem native (C : Data d) (g : Vec d→Vec d) (X : E) (w : Realization d) :
    smoothed C g X (VisitGaussianV0704Step98DecoderNativeTags.coordinates C.p d C.q C.L (N C) w)=
      toLp 2 ((decodeTraverse C.q C.L (N C) (ofLp X) ((source w).finish C.p).root g
        (cacheNoise ((initialDecoderPaths C.p (N C)).zip (List.ofFn fun (i : Fin (N C))=>((source w).finish C.p).base i.val))
          ((source w).finish C.p).fresh)).output.getD 0)+
        (Precision.ε₀ C.A C.k) • toLp 2 ((source w).finish C.p).smooth := by
  let f := (source w).finish C.p
  have he : VisitGaussianV0704Step98DecoderNativeTags.coordinates C.p d C.q C.L (N C) w =
      input C (toLp 2 f.root) (fun i=>toLp 2 (f.base i.val)) f.fresh (toLp 2 f.smooth) := by
    funext i
    rcases i with i|j|(_|_) <;> rfl
  rw [he,smoothed,terminal_eq]
  rfl

end
end ColdStartV13.VisitGaussianV0704Step116DecoderCommonReader
#print axioms ColdStartV13.VisitGaussianV0704Step116DecoderCommonReader.terminal_eq
#print axioms ColdStartV13.VisitGaussianV0704Step116DecoderCommonReader.native
