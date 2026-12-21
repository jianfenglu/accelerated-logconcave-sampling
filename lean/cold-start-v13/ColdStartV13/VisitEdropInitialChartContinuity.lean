import ColdStartV13.VisitEdropInitialRootGeometry

namespace ColdStartV13.VisitEdropInitialRootGeometry
open Set ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitInitialCanonicalTail
noncomputable section
variable {d m : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "A₀" => ℝ×(X×X)
local notation "Op" => (X→L[ℝ]X)
local notation "I" => Icc (0:ℝ) (1/2)

theorem clamped_arg_continuous : Continuous (fun a : A₀=>(clamp a.1,a.2)) :=
  (clamp_continuous.comp continuous_fst).prodMk continuous_snd

/-- All input functions are explicitly typed: no unfolding of the
original implicit root optimizer is used by this continuity step. -/
theorem force_cont (F : Frame m q L X)
    (hB : Continuous (fun a : A₀=>B F a.1 a.2.1 a.2.2))
    (hF : ContinuousOn (Function.uncurry F.force) (Ioi (0:ℝ) ×ˢ (univ : Set X))) :
    Continuous (physicalForce F) := by
  let C₀ : A₀→A₀ := fun a=>(clamp a.1,a.2)
  have hC : Continuous C₀ := clamped_arg_continuous
  let z : A₀→X := fun a=>a.2.1+clamp a.1 • B F (clamp a.1) a.2.1 a.2.2
  have hz : Continuous z := by
    have hB' : Continuous (fun a : A₀=>B F (clamp a.1) a.2.1 a.2.2) := hB.comp hC
    exact (continuous_fst.comp continuous_snd).add
      ((clamp_continuous.comp continuous_fst).smul hB')
  let r : A₀→ℝ := fun a=>Real.sqrt (1-(clamp a.1)^2)
  have hr : Continuous r := by
    exact (continuous_const.sub ((clamp_continuous.comp continuous_fst).pow 2)).sqrt
  have hrpos (a : A₀) : 0<r a := by
    change 0<Real.sqrt (1-(clamp a.1)^2)
    apply Real.sqrt_pos.2
    have ht := clamp_mem a.1
    exact sub_pos.mpr (lt_of_le_of_lt (pow_le_pow_left₀ ht.1 ht.2 2) (by norm_num))
  change Continuous ((Function.uncurry F.force) ∘ (fun a : A₀=>(r a,z a)))
  exact hF.comp_continuous (hr.prodMk hz) (fun a=>⟨hrpos a,mem_univ _⟩)

/-- Inversion is continuous along the exact small physical block, even
when the global ring inverse has been assigned a default off its unit
locus. This auxiliary works entirely with a typed endomorphism. -/
theorem inverse_cont {E : Type*} [TopologicalSpace E]
    (S D : E→Op) (hS : Continuous S) (hD : Continuous D) (hCap : ∀a,‖S a‖≤(1/256:ℝ)) :
    Continuous (fun a=>canonicalRootK (S a) (D a)) := by
  let J : E→Op := fun a=>(1:Op)+S a
  have hJ : Continuous J := continuous_const.add hS
  have hI : Continuous (Ring.inverse ∘ J) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    have hU : ContinuousAt (Ring.inverse : Op→Op) (J a) := inverse_cont_here (S a) (hCap a)
    exact hU.comp hJ.continuousAt
  change Continuous (fun a=>(Ring.inverse ∘ J) a*D a)
  exact hI.mul hD

private def clampedInput (a : A₀) : A₀ := (clamp a.1,a.2)

theorem clamped_inverse_cont (S D : A₀→Op) (hS : Continuous S) (hD : Continuous D)
    (hCap : ∀ a : A₀,a.1∈I→‖S a‖≤(1/256:ℝ)) :
    Continuous (fun a : A₀=>canonicalRootK ((S ∘ clampedInput) a) ((D ∘ clampedInput) a)) := by
  have hC : Continuous (clampedInput (d:=d)) := clamped_arg_continuous
  have hS' : Continuous (S ∘ clampedInput) := hS.comp hC
  have hD' : Continuous (D ∘ clampedInput) := hD.comp hC
  have hCap' (a : A₀) : ‖(S ∘ clampedInput) a‖≤(1/256:ℝ) :=
    hCap (clampedInput a) (clamp_mem a.1)
  exact inverse_cont (S ∘ clampedInput) (D ∘ clampedInput) hS' hD' hCap'

theorem rootK_cont (F : Frame m q L X)
    (hS : Continuous (fun a : A₀=>fderiv ℝ (B F a.1 a.2.1) a.2.2-1))
    (hD : Continuous (fun a : A₀=>fderiv ℝ (fun x=>B F a.1 x a.2.2) a.2.1))
    (hCap : ∀t∈I,∀ x z : X,‖fderiv ℝ (B F t x) z-1‖≤(1/256:ℝ)) :
    Continuous (physicalRootK F) := by
  let S : A₀→Op := fun a=>fderiv ℝ (B F a.1 a.2.1) a.2.2-1
  let D : A₀→Op := fun a=>fderiv ℝ (fun x=>B F a.1 x a.2.2) a.2.1
  have hs : Continuous S := hS
  have hd : Continuous D := hD
  have hc : ∀ a : A₀,a.1∈I→‖S a‖≤(1/256:ℝ) :=
    fun a ha=>hCap a.1 ha a.2.1 a.2.2
  have hRt : Continuous (fun a : A₀=>canonicalRootK ((S ∘ clampedInput) a) ((D ∘ clampedInput) a)) :=
    clamped_inverse_cont S D hs hd hc
  have hEq : (fun a : A₀=>canonicalRootK ((S ∘ clampedInput) a) ((D ∘ clampedInput) a)) =
      physicalRootK F := rfl
  exact hEq ▸ hRt

end
end ColdStartV13.VisitEdropInitialRootGeometry
#print axioms ColdStartV13.VisitEdropInitialRootGeometry.force_cont
#print axioms ColdStartV13.VisitEdropInitialRootGeometry.inverse_cont
#print axioms ColdStartV13.VisitEdropInitialRootGeometry.clamped_inverse_cont
#print axioms ColdStartV13.VisitEdropInitialRootGeometry.rootK_cont
