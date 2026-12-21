import ColdStartV13.VisitGaussianV0704Step82DecoderJointInputs
import ColdStartV13.VisitGaussianV0704Step42ExecutedMoments

namespace ColdStartV13.VisitGaussianV0704Step85DecoderExecutedMoments
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianPhysicalBranch ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianOffTreeHistoryState (loadCenter)
open ColdStartV13.VisitProjectionWeights
open ColdStartV13.ComparisonPhysicalDraws (readBlock pickSlot)
open ColdStartV13.VisitGaussianV0704Step08CacheRead (gain absent cachedGain)
open ColdStartV13.VisitGaussianV0704Step09Chronology (A decorate)
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step41ExecutedFormalL2 (Family)
open ColdStartV13.VisitGaussianV0704Step13NativeError (execOut)
open ColdStartV13.VisitGaussianV0704Step82DecoderJointInputs (joint_cache root_standard)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open MeasureTheory ProbabilityTheory WithLp
open scoped NNReal
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "Ω" => E×Realization d
local notation "γ" => stdGaussian E
local notation "μ" => Measure.prod γ (baseMeasure d)

theorem used_noise (C : Data d) (t : ℕ) (g₁ g₂ : ℝ) (path : List (Edge C.p)) (role : NoiseRole) :
    MemLp (fun w : Ω=>(toLp 2 (CNoise C w.1 t g₁ g₂ w.2 path role) : E)) 2 μ := by
  have hSnd : MeasurePreserving (Prod.snd : Ω→Realization d) μ (baseMeasure d) :=
    measurePreserving_snd
  cases role with
  | shift =>
    have H := vector_standard_withLp (d:=d) (p:=C.p) (.physicalVisit t path .shift)
    exact (H.comp hSnd.hasLaw).memLp IsGaussian.memLp_two_id
  | auxiliary =>
    have H := vector_standard_withLp (d:=d) (p:=C.p) (.physicalVisit t path .auxiliary)
    exact (H.comp hSnd.hasLaw).memLp IsGaussian.memLp_two_id
  | physical =>
    classical
    by_cases h : ∃ k,(path,k)∈physicalWeights C.p (C.k/2)
    · let i:=pickSlot (C.k/2) path
      have p : MeasurePreserving (readBlock i : A C→E) (stdGaussian (A C)) γ :=
        ⟨(readBlock i).continuous.measurable,VisitGaussianV0704Step25PhysicalRowEnergy.raw_law i⟩
      have H := (p.hasLaw.comp (joint_cache C t g₁ g₂)).memLp IsGaussian.memLp_two_id
      have e : (fun w : Ω=>(toLp 2 (CNoise C w.1 t g₁ g₂ w.2 path .physical) : E))=
          fun w=>readBlock i (CArray C w.1 t g₁ g₂ w.2) := by
        funext w
        change cachedGain path (CArray C w.1 t g₁ g₂ w.2)=_
        simp only [cachedGain,gain _ path h,Option.getD_some,WithLp.toLp_ofLp,i]
      rwa [e]
    · have e : (fun w : Ω=>(toLp 2 (CNoise C w.1 t g₁ g₂ w.2 path .physical) : E))=0 := by
        funext w
        change cachedGain path (CArray C w.1 t g₁ g₂ w.2)=0
        simp only [cachedGain,absent _ path h,Option.getD_none,WithLp.toLp_zero]
      rw [e]
      exact MemLp.zero'

private theorem rootFamily (C : Data d) (X : E) (Z : Ω→E) (hZ : MemLp Z 2 μ)
    (i : Clock C.p) :
    Family μ (initialCfg .physical (ofLp X) 0 i)
      (fun w=>initialCfg .physical (ofLp X) (ofLp (Z w)) i) := by
  have e (j : Clock C.p) : MemLp (fun w : Ω=>
      (toLp 2 (initialStored (ofLp X) (ofLp (Z w)) j).center : E)) 2 μ := by
    let c : ℝ := Quadrature.node ((2^C.p)^2) j/2
    change MemLp (fun w=>X+c • Z w) 2 μ
    exact (memLp_const X).add (hZ.const_smul c)
  refine ⟨?_,e i,?_⟩
  · intro w
    let u : Vec d := ofLp X
    let v : Vec d := ofLp (Z w)
    have hL : label (initialStored u v i)=label (initialStored u 0 i) := rfl
    have hS : scopeLabels (initialScope (p:=C.p) u v)=
        scopeLabels (initialScope (p:=C.p) u 0) := by
      simp only [scopeLabels,initialScope,List.map_cons,List.map_nil]
      apply congrArg (fun f : Key C.p→Option (Label C.p)=>[f])
      funext a
      cases a <;> rfl
    exact congrArg₂ (fun row scope=>(⟨row,scope,[.root i.val],.physical⟩ : Layout C.p)) hL hS
  · rintro ⟨j,r⟩
    cases j with
    | zero =>
      cases r with
      | inl a => exact e a
      | inr _ => exact MemLp.zero'
    | succ _ => exact MemLp.zero'

set_option maxHeartbeats 420000 in
/-- Executed decoder leaf has a joint second moment and a joint
a.e. measurable formal center on the true unconditioned native
tape. This uses only the original finite arithmetic, not any
terminal accuracy estimate. -/
theorem leaf (C : Data d) (g : Vec d→Vec d) {a : ℝ≥0}
    (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    (X : E) (t : ℕ) (g₁ g₂ : ℝ) (i : Clock C.p) (l : List (Clock C.p))
    (hl : l.length<C.k/2) :
    MemLp (fun w : Ω=>(toLp 2 (execAt C g (CNoise C w.1 t g₁ g₂ w.2)
      X (CRoot C w.1 t g₁ g₂ w.2) i l).row.center : E)) 2 μ := by
  let n:=fun w : Ω=>CNoise C w.1 t g₁ g₂ w.2
  let Z:=fun w : Ω=>CRoot C w.1 t g₁ g₂ w.2
  let state := fun l (w : Ω)=>execAt C g (n w) X (Z w) i l
  have hN := used_noise C t g₁ g₂
  have hZ := (root_standard C t g₁ g₂).memLp IsGaussian.memLp_two_id
  have hFam : ∃ cfg,Family μ cfg (state l) := by
    induction l with
    | nil => exact ⟨_,rootFamily C X Z hZ i⟩
    | cons j l ih =>
      have h₀ : l.length<C.k/2 := by simp only [List.length_cons] at hl;omega
      obtain ⟨cfg,H⟩:=ih h₀
      let k:=C.k/2-(l.length+2)
      have h := VisitGaussianV0704Step42ExecutedMoments.finite μ C g n hg hN (k+1) H
      refine ⟨outputCfg cfg (gridRows C.q C.L cfg 0 0) j,?_⟩
      change Family μ _ (fun w=>execOut C g (n w) k (state l w) j)
      exact h.2 j
  obtain ⟨_,H⟩:=hFam
  exact H.center

end
end ColdStartV13.VisitGaussianV0704Step85DecoderExecutedMoments
#print axioms ColdStartV13.VisitGaussianV0704Step85DecoderExecutedMoments.used_noise
#print axioms ColdStartV13.VisitGaussianV0704Step85DecoderExecutedMoments.leaf
