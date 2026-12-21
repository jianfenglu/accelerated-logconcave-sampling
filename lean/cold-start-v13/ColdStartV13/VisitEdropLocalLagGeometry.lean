import ColdStartV13.VisitImpulseNativeClockJointMeas
import Mathlib.Analysis.Calculus.FDeriv.Measurable

namespace ColdStartV13.VisitEdropLocalLagGeometry
open Set MeasureTheory ContinuousLinearMap Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitImpulsePhi0Frozen ColdStartV13.VisitImpulsePhysicalFibreDefect
open ColdStartV13.VisitImpulseJointLagContinuity ColdStartV13.VisitImpulseCompactLagMeas
open ColdStartV13.VisitImpulseNativeLagBill ColdStartV13.LocalZeroGainBlock
open ColdStartV13.VisitImpulseFibreInverse ColdStartV13.LocalZeroGainLag
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "P" => ℝ×X
local notation "J" => B→L[ℝ]B
local notation "Cov" => B→L[ℝ]ℝ

def clock (t : ℝ) : Icc (0:ℝ) 1 :=
  ⟨max 0 (min 1 t),le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

def phi (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (p : P) (b : B) : B :=
  phi0 C.frame hr hr₁ (clock p.1) (p.2,b)

def jacobian (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (p : P×B) : J :=
  fderiv ℝ (phi C hr hr₁ p.1) p.2

def nearInv (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (p : P) (b : B) : J :=
  Ring.inverse (jacobian C hr hr₁ (p,b))-1

/-- Continuity in the scalar clock and both unchanged physical chart inputs.
The derivative remains the frozen actual paired fibre derivative. -/
theorem joint (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) :
    Continuous (Function.uncurry (phi C hr hr₁)) ∧
      Continuous (jacobian C hr hr₁) := by
  let A := fun i (z : X×B)=>injections C.frame hr hr₁ i z.1 z.2
  let A' := fun i z=>(fderiv ℝ (A i) z).comp (ContinuousLinearMap.inr ℝ X B)
  let w := fun i (t : ℝ)=>weights C.p C.q C.L r (clock t) i
  let base := fun z : P×B=>(z.1.2,z.2)
  have hBase : Continuous base := (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have hF (t : ℝ) (ht : 0<t) (_ : t≤1) : ContDiff ℝ 1 (C.frame.force t) :=
    (scheduled_force_two C t ht).of_le (by norm_num)
  have hA (i : Bool×Cube C.p) : ContDiff ℝ 1 (A i) := by
    obtain ⟨b,k⟩ := i
    have h := actualForce_contDiff C.frame hr hr₁ hF one_ne_zero k
    cases b
    · exact h.prodMk contDiff_const
    · exact contDiff_const.prodMk h
  have ht : Continuous (fun t : ℝ=>(clock t : ℝ)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hw (i : Bool×Cube C.p) : Continuous (w i) :=
    (show Differentiable ℝ (fun t=>weights C.p C.q C.L r t i)
      from fun t=>(weight_deriv t i).differentiableAt).continuous.comp ht
  have hA' (i : Bool×Cube C.p) : Continuous (A' i) :=
    ((hA i).continuous_fderiv (by norm_num)).clm_comp continuous_const
  have hΦ : Function.uncurry (phi C hr hr₁)=
      fun z : P×B=>z.2+∑ i,w i z.1.1 • A i (base z) := by
    funext z
    exact (literal C.frame hr hr₁ (clock z.1.1) z.1.2 z.2).symm
  have hJ : jacobian C hr hr₁=
      fun z : P×B=>(1 : J)+∑ i,w i z.1.1 • A' i (base z) := by
    funext z
    obtain ⟨⟨t,x⟩,b⟩:=z
    have he : phi C hr hr₁ (t,x)=fun y=>y+∑ i,w i t • A i (x,y) :=
      funext (fun y=>(literal C.frame hr hr₁ (clock t) x y).symm)
    change fderiv ℝ (phi C hr hr₁ (t,x)) b=(1 : J)+∑i,w i t • A' i (x,b)
    rw [he]
    have hd (i : Bool×Cube C.p) : HasFDerivAt (fun y=>A i (x,y)) (A' i (x,b)) b :=
      (((hA i).differentiable one_ne_zero (x,b)).hasFDerivAt.comp b
        ((hasFDerivAt_const (x:=b) x).prodMk (hasFDerivAt_id b)))
    exact ((hasFDerivAt_id b).add
      (HasFDerivAt.fun_sum fun i _=>(hd i).const_smul (w i t))).fderiv
  exact ⟨hΦ.symm ▸ (continuous_snd.add (continuous_finsetSum _ fun i _=>
      ((hw i).comp continuous_fst.fst).smul ((hA i).continuous.comp hBase))),
    hJ.symm ▸ (continuous_const.add (continuous_finsetSum _ fun i _=>
      ((hw i).comp continuous_fst.fst).smul ((hA' i).comp hBase)))⟩

theorem inverse_continuous (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) :
    Continuous (Function.uncurry (nearInv C hr hr₁)) := by
  have hJ := (joint C hr hr₁).2
  apply continuous_iff_continuousAt.mpr
  intro v
  let u := clock v.1.1
  obtain ⟨k,hk,hLip⟩ := scheduled_correction C hr hr₁ u
  obtain ⟨_,A,hA,_,_⟩ := native_local C.frame hr hr₁ (u:ℝ) hLip hk
    (fun t ht _=>scheduled_force_two C t ht) v.1.2 v.2
  have ha : A.toContinuousLinearMap=jacobian C hr hr₁ v := hA
  have hu : IsUnit (jacobian C hr hr₁ v) := ha ▸ unit_fibre A
  obtain ⟨U,hU⟩ := hu
  have hI := (contDiffAt_ringInverse (R:=J) (n:=1) ℝ U).continuousAt
  rw [hU] at hI
  change ContinuousAt (fun z : P×B=>Ring.inverse (jacobian C hr hr₁ z)-1) v
  exact (hI.comp hJ.continuousAt).sub continuousAt_const

/-- The Borel covector is precisely the original hhat of the moving
native zero-gain chart; this estimates nothing and changes no fibre. -/
theorem measurable_adjoint (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) :
    Measurable (fun z : (P×B)×Cov=>hhatCLM (phi C hr hr₁ z.1.1) z.2 z.1.2) := by
  let Φ := phi C hr hr₁
  let N := nearInv C hr hr₁
  let F := fun z : P×B=>(fderiv ℝ (N z.1) z.2).flip
  have hΦ : Measurable (Function.uncurry Φ) := (joint C hr hr₁).1.measurable
  have hN : Measurable (Function.uncurry N) := (inverse_continuous C hr hr₁).measurable
  have hD : Measurable (fun z : P×B=>fderiv ℝ (N z.1) z.2) :=
    measurable_fderiv_with_param ℝ (inverse_continuous C hr hr₁)
  have hF : Measurable F := (ContinuousLinearMap.flipₗᵢ ℝ B B B).continuous.measurable.comp hD
  have hRef := (ref_continuous (d:=d)).measurable
  let A₁ := fun z : (P×B)×Cov=>referenceCovector (Function.uncurry Φ z.1)-referenceCovector z.1.2
  let A₂ := fun z : (P×B)×Cov=>referenceCovector z.1.2-z.2
  have h₁ : Measurable A₁ :=
    (hRef.comp (hΦ.comp measurable_fst)).sub (hRef.comp measurable_fst.snd)
  have h₂ : Measurable A₂ := (hRef.comp measurable_fst.snd).sub measurable_snd
  have hC : Continuous (fun z : Cov×J=>z.1.comp z.2) :=
    continuous_fst.clm_comp continuous_snd
  have h₂' : Measurable (fun z : (P×B)×Cov=>(A₂ z).comp (Function.uncurry N z.1)) :=
    hC.measurable.comp (h₂.prodMk (hN.comp measurable_fst))
  have hT : Continuous (fun f : B→L[ℝ]J=>(VisitImpulseNativeClockEnvelope.traceCLM (E:=B)).comp f) :=
    continuous_const.clm_comp continuous_id
  have h₃ : Measurable (fun z : (P×B)×Cov=>(VisitImpulseNativeClockEnvelope.traceCLM (E:=B)).comp (F z.1)) :=
    hT.measurable.comp (hF.comp measurable_fst)
  change Measurable (fun z : (P×B)×Cov=>A₁ z-(A₂ z).comp (Function.uncurry N z.1)+
    (VisitImpulseNativeClockEnvelope.traceCLM (E:=B)).comp (F z.1))
  exact (h₁.sub h₂').add h₃

end
end ColdStartV13.VisitEdropLocalLagGeometry
#print axioms ColdStartV13.VisitEdropLocalLagGeometry.joint
#print axioms ColdStartV13.VisitEdropLocalLagGeometry.inverse_continuous
#print axioms ColdStartV13.VisitEdropLocalLagGeometry.measurable_adjoint
