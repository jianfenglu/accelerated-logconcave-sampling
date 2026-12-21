import ColdStartV13.VisitGaussianV0704Step115DecoderMeasuredExecutable
import ColdStartV13.VisitGaussianV0704Step116DecoderCommonReader

namespace ColdStartV13.VisitGaussianV0704Step117DecoderCommonMeasurable
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit (State)
open ColdStartV13.VisitGaussianOffTreeHistoryState ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeLayout (layout label scopeLabels Label Layout)
open ColdStartV13.VisitGaussianV0704Step116DecoderCommonReader
open ColdStartV13.VisitDecoderArithmeticCore ColdStartV13.VisitProjectionCache
open ColdStartV13.VisitArrayConditioning MeasureTheory WithLp
noncomputable section
variable {d p : ℕ}
local notation "E" => Space d

private theorem cache_measurable {H : Type*} [MeasurableSpace H]
    (p₀ : List (Edge p)) (l : List (List (Edge p))) (v : List (H→Vec d))
    (hv : ∀ f∈v,Measurable (fun h=>toLp 2 (f h) : H→E)) :
    Measurable (fun h=>toLp 2 ((cacheRead p₀ (l.zip (v.map fun f=>f h))).getD 0) : H→E) := by
  classical
  induction l generalizing v with
  | nil => simp [cacheRead]
  | cons a l ih =>
    cases v with
    | nil => simp [cacheRead]
    | cons f v =>
      by_cases e : p₀=a
      · simpa [cacheRead,e] using
          hv f (List.mem_cons_self)
      · simpa [cacheRead,List.find?_cons,e] using
          ih v (fun g hg=>hv g (List.mem_cons_of_mem _ hg))

private theorem fresh_measurable (C : Data d) (p₀ : List (Edge C.p)) (r : NoiseRole) :
    Measurable (fun a : A C→E=>toLp 2 (fresh C a p₀ r) : (A C→E)→E) := by
  classical
  unfold fresh
  by_cases hm : (p₀,r)∈VisitFiniteGaussianLaw.decRequests C.p d C.q C.L (N C)
  · simp only [dite_eq_left hm,WithLp.toLp_ofLp]
    exact measurable_pi_apply (.inr (.inl (Classical.choose (List.mem_iff_get.mp hm))) : A C)
  · simp only [dite_eq_right hm,WithLp.toLp_zero]
    exact measurable_const

private theorem noise_measurable (C : Data d) (p₀ : List (Edge C.p)) (r : NoiseRole) :
    Measurable (fun a : A C→E=>toLp 2 (cacheNoise (entries C a) (fresh C a) p₀ r) : (A C→E)→E) := by
  classical
  cases r with
  | physical =>
    let l := initialDecoderPaths C.p (N C)
    let v := List.ofFn (fun i : Fin (N C)=>fun a : A C→E=>ofLp (a (.inl i)))
    have hv (f : (A C→E)→Vec d) (hf : f∈v) : Measurable (fun a=>toLp 2 (f a) : (A C→E)→E) := by
      obtain ⟨i,hi⟩:=List.mem_ofFn.mp hf
      have he : (fun a=>toLp 2 (f a) : (A C→E)→E)=(fun a=>a (.inl i)) := by simp only [←hi,WithLp.toLp_ofLp]
      exact he.symm ▸ measurable_pi_apply _
    have H := cache_measurable p₀ l v hv
    simp only [v,List.map_ofFn,l] at H
    exact H
  | auxiliary => exact fresh_measurable C p₀ .auxiliary
  | shift => exact fresh_measurable C p₀ .shift

private theorem root_center (C : Data d) (X : E) (i : Clock C.p) :
    Measurable (fun a : A C→E=>toLp 2 (initialStored (ofLp X)
      (ofLp (a (.inr (.inr (.inl ()))))) i).center : (A C→E)→E) := by
  let c : ℝ := Quadrature.node ((2^C.p)^2) i/2
  change Measurable (fun a : A C→E=>X+c • a (.inr (.inr (.inl ()))))
  exact (measurable_const : Measurable (fun _ : A C→E=>X)).add
    ((measurable_pi_apply _).const_smul c)

private def initialState (C : Data d) (X : E) (a : A C→E) : State C.p d :=
  ⟨initialCfg .decode (ofLp X) (ofLp (a (.inr (.inr (.inl ()))))) (firstRoot C.p),fun _=>0⟩

private theorem root_state (C : Data d) (X : E) :
    Family C 0 (N C) (initialCfg .decode (ofLp X) 0 (firstRoot C.p)) (initialState C X) := by
  refine ⟨VisitGaussianOffTreeLive.root C .decode _ _ _,
    fun _=>VisitGaussianOffTreeLive.root C .decode _ _ _,?_,root_center C X _,?_,fun _=>measurable_const⟩
  · intro a
    let u : Vec d := ofLp X
    let v : Vec d := ofLp (a (.inr (.inr (.inl ()))))
    let i := firstRoot C.p
    have hl : label (initialStored u v i)=label (initialStored u 0 i) := rfl
    have hs : scopeLabels (initialScope (p:=C.p) u v)=
        scopeLabels (initialScope (p:=C.p) u 0) := by
      simp only [scopeLabels,initialScope,List.map_cons,List.map_nil]
      apply congrArg (fun f : Key C.p→Option (Label C.p)=>[f])
      funext a
      cases a <;> rfl
    exact congrArg₂ (fun row scope=>(⟨row,scope,[.root i.val],.decode⟩ : Layout C.p)) hl hs
  · rintro ⟨n,key⟩
    cases n with
    | zero =>
      cases key with
      | inl i => exact root_center C X i
      | inr i => exact measurable_const
    | succ n => exact measurable_const

/-- A single Borel native executable reader consumes exactly the finite
labeled joint draw, for both actual and virtual decoder source laws. -/
theorem terminal (C : Data d) (g : Vec d→Vec d)
    (hg : Measurable (fun x : E=>(toLp 2 (g (ofLp x)) : E))) (X : E) :
    Measurable (VisitGaussianV0704Step116DecoderCommonReader.terminal C g X) := by
  exact (VisitGaussianV0704Step115DecoderMeasuredExecutable.actual C g hg (N C) (s:=initialState C X)
    (root_state C X) (fun a=>cacheNoise (entries C a) (fresh C a)) (noise_measurable C)).2

theorem smoothed (C : Data d) (g : Vec d→Vec d)
    (hg : Measurable (fun x : E=>(toLp 2 (g (ofLp x)) : E))) (X : E) :
    Measurable (VisitGaussianV0704Step116DecoderCommonReader.smoothed C g X) := by
  have h : Measurable (fun a : A C→E=>a (.inr (.inr (.inr ())))) := measurable_pi_apply _
  exact (terminal C g hg X).add (h.const_smul (Precision.ε₀ C.A C.k))

end
end ColdStartV13.VisitGaussianV0704Step117DecoderCommonMeasurable
#print axioms ColdStartV13.VisitGaussianV0704Step117DecoderCommonMeasurable.terminal
#print axioms ColdStartV13.VisitGaussianV0704Step117DecoderCommonMeasurable.smoothed
