import ColdStartV13.VisitCoefficientBareOutputs
import ColdStartV13.VisitCoefficientBareOutputMotion
import ColdStartV13.VisitCoefficientLocalBareFrozenPrice
import ColdStartV13.VisitCoefficientActiveBudget

namespace ColdStartV13.VisitCoefficientLocalBarePoint
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientNativeChartData ColdStartV13.VisitCoefficientQuietDirections
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientLocalBareDirection
open ColdStartV13.VisitCoefficientLocalBareFrozenPrice ColdStartV13.VisitCoefficientBareOutputs
open ColdStartV13.VisitCoefficientBareOutputMotion ColdStartV13.VisitCoefficientLocalBareSmooth
open ColdStartV13.VisitCoefficientMaterialLaw ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitLocalMomentumTableEnergy ColdStartV13.VisitLocalOutputTableEnergy
open ColdStartV13.VisitLocalLagTableEnergy ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.LocalResidualNodes
open ColdStartV13.ImplicitRowBlockHessian
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Option Bool×Fin d)

inductive Field where | lag | vel | residual

def bareField (C : Data d) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H)
    (terminal : Bool) (kind : Field) (x' : X) (A : Marks X) : W :=
  let l := List.ofFn a.2
  let _r := radius C.q i.val l
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  match kind with
  | .lag => lagPack d (lagB terminal C.frame hr.1 hr.2 x' (u i a) A)
  | .vel => marksPack d (deriv (fun v=>localClock terminal C.frame hr.1 hr.2 x' v A) (u i a))
  | .residual => includeBlock (some true) (localResidual C.frame hr.1 hr.2 (u i a) (x',WithLp.ofLp A))

def nativeBare (C : Data d) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H)
    (terminal : Bool) (kind : Field) (x : X) (k : Option Bool×Fin d)
    (y : ArraySpace (Total C.p C.H+1) d) : ℝ :=
  let l := List.ofFn a.2
  let r := radius C.q i.val l
  let j := nodeSlot C i a
  let T := chart C.frame r x i.val l j
  bareField C u i a terminal kind (center C.frame x i.val l y) (marksCLM d (T y)) k

/-- All three concrete manuscript non-adjoint marks on the original
local fibre have the same actual pointwise motion charge. No
derivative, covariance or auxiliary density is assumed. -/
theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (μ : Measure X) (x : X) (i : Root C.p) (a : Prefix C.p C.H)
    (ζ : Reduction C.p C.H) (θ : Icc (0:ℝ) 1)
    {s p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16)) (hp : 10≤p) (terminal : Bool) (kind : Field) :
    let j := nodeSlot C i a
    let β := gain p
    let e := full β (localRetained ζ j s θ)
    let h := tangent β (localRetained ζ j s θ) (localDirection ζ j s)
    let c := 10000*C.q⁻¹^8
    let B := nativeBare C u i a terminal kind x
    (∀ k,ContDiff ℝ 1 (B k)) ∧
      ∀ y,(∑ k,(VisitCoefficientScheduledMaterial.motion μ β e h B k y)^2) ≤
        c^2*C.a*(2*s)^2*localCharge C t u i a x y (z μ β (normalizedRead β e y)) := by
  intro j β e h c B
  let l := List.ofFn a.2
  let r := radius C.q i.val l
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  have hA : 90≤C.A := by have := C.hA; omega
  obtain ⟨_,hβ,_⟩ := physical_gain hp
  obtain ⟨hlag,hvel,hres⟩ := actual_three hA C.k16 (s:=C.s) rfl C.cut C.hk hr.1 hr.2
    C.hU C.hsc C.hlip C.x₀ C.hmode terminal (u i a)
  have transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : X→Marks X→E) (hf : ContDiff ℝ 1 (fun z : X×Marks X=>f z.1 z.2))
      (Q : E→L[ℝ]W) (hQ : ∀ w,‖Q w‖≤‖w‖)
      (hfrozen : ∀ y (v : Marks X),
        let T := chart C.frame r x i.val l j
        let A := marksCLM d (T y)
        let x' := center C.frame x i.val l y
        let G := localCharge C t u i a x y
        ‖fderiv ℝ (f x') A v‖≤c*Real.sqrt (C.a*(G v.fst+G v.snd))) :
      let B₀ := fun (k : Option Bool×Fin d) y=>Q (f (center C.frame x i.val l y)
        (marksCLM d (chart C.frame r x i.val l j y))) k
      (∀ k,ContDiff ℝ 1 (B₀ k)) ∧
      ∀ y,(∑ k,(VisitCoefficientScheduledMaterial.motion μ β e h B₀ k y)^2)≤
        c^2*C.a*(2*s)^2*localCharge C t u i a x y (z μ β (normalizedRead β e y)) := by
    have hp' : 1≤p := by linarith
    obtain ⟨h1,h2⟩ := output_bound C x r i.val l j (slot_at C i a) ζ hs θ.property μ hp' hβ f hf Q hQ
    exact ⟨h1,fun y=>h2 y (localCharge C t u i a x y) C.a c (localCharge_nonneg C ht u i a x y)
      (localCharge_smul C t u i a x y) (hfrozen y) C.pars.1.le⟩
  cases kind with
  | lag =>
    apply transfer (fun x' A=>lagB terminal C.frame hr.1 hr.2 x' (u i a) A) hlag (lagPack d)
    · intro w
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [EuclideanSpace.real_norm_sq_eq,lagPack_energy]
    · intro y v
      exact (frozen_three C ht u i a x y terminal v).1
  | vel =>
    apply transfer (fun x' A=>deriv (fun v=>localClock terminal C.frame hr.1 hr.2 x' v A) (u i a))
      hvel (marksPack d)
    · intro w
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [EuclideanSpace.real_norm_sq_eq,marksPack_energy]
    · intro y v
      exact (frozen_three C ht u i a x y terminal v).2.1
  | residual =>
    apply transfer (fun x' A=>localResidual C.frame hr.1 hr.2 (u i a) (x',WithLp.ofLp A)) hres
      (includeBlock (some true))
    · intro w
      rw [includeBlock_norm]
    · intro y v
      exact (frozen_three C ht u i a x y terminal v).2.2

#print axioms actual
end
end ColdStartV13.VisitCoefficientLocalBarePoint
