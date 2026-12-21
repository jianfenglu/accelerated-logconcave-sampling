import ColdStartV13.VisitStackBoundedRealized
import ColdStartV13.V0808InitialSideRectangle

/-! Finite positive-order jet envelopes on the actual initial full
array chart in BOTH directions, for all positions and all spare
values. The constants may depend on the order, but not on precision. -/
namespace ColdStartV13.V0808InitialSideChartJets
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.VisitFullArrayChart (rowEquiv replaceRow)
open ColdStartV13.VisitLiteralTimeVelocity (chartT)
open ColdStartV13.VisitStackNativeLeaves (Realized)
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackFiniteJetEnvelope (Bounded)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.VisitInitialPhysicalCotangent (initial_is_b)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d

theorem root (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (D : X→X≃X) (hD : ∀x z,D x z=B C.frame t x z) (k : ℕ) :
    ContDiff ℝ ω (fun z:X×X=>D z.1 z.2) ∧ ContDiff ℝ ω (fun z:X×X=>(D z.1).symm z.2) ∧
      Bounded (fun z:X×X=>D z.1 z.2) k ∧ Bounded (fun z:X×X=>(D z.1).symm z.2) k := by
  let f := fun z:X×X=>initialMomentumAt C.frame C.p1 ((2*t,z.1),z.2)
  have hu : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hA : 90≤C.A := by have := C.hA; omega
  have hReal : Realized C.frame C.p1 .root (Program.root ((2*t)/2) f) :=
    .root (2*t) hu f (fun _=>rfl)
  have H := VisitStackBoundedRealized.realized_bounded hA C.k16 (show C.k=2^C.s from rfl)
    C.cut C.hk C.hU C.hsc C.hlip C.x₀ C.hmode hReal k
  cases H with
  | root _ _ e he hE hI hEB hIB =>
    have eq : D=e := by
      funext x
      apply Equiv.ext
      intro z
      exact (hD x z).trans ((initial_is_b C.frame C.p1 t x z).symm.trans (he (x,z)).symm)
    rw [eq]
    exact ⟨hE,hI,hEB,hIB⟩

private theorem insert (R : X→L[ℝ]A) (g : X→X→X) (k : ℕ)
    (hG : ContDiff ℝ ω (Function.uncurry g)) (hB : Bounded (Function.uncurry g) k) :
    ContDiff ℝ ω (replaceRow R g) ∧ Bounded (replaceRow R g) k := by
  let P := fst ℝ X A
  let Q := snd ℝ X A
  let M := R.adjoint.comp Q
  let T := P.prod M
  let Neg := (-1:ℝ) • M
  let G := Function.uncurry g ∘ T
  have mg : ContDiff ℝ ω G := hG.comp T.contDiff
  have bg : Bounded G k :=
    VisitStackFiniteJetEnvelope.comp _ T hG T.contDiff hB (VisitStackBoundedJetLinear.linear T k)
  let F : X × A → A := R ∘ (G + (Neg : X × A → X))
  have mf : ContDiff ℝ ω F := R.contDiff.comp (mg.add Neg.contDiff)
  have bf : Bounded F k := VisitStackFiniteJetEnvelope.comp _ _ R.contDiff (mg.add Neg.contDiff)
    (VisitStackBoundedJetLinear.linear R k)
    (VisitStackBoundedJetLinear.add mg Neg.contDiff bg (VisitStackBoundedJetLinear.linear Neg k))
  have eq : replaceRow R g=(fun z=>(P z,Q z+F z)) := by
    funext z
    simp [F,Neg,M,Q,P,G,T,replaceRow,Function.uncurry,sub_eq_add_neg]
  rw [eq]
  exact ⟨P.contDiff.prodMk (Q.contDiff.add mf),VisitStackBoundedJetLinear.pair P.contDiff (Q.contDiff.add mf)
    (VisitStackBoundedJetLinear.linear P k)
    (VisitStackBoundedJetLinear.add Q.contDiff mf (VisitStackBoundedJetLinear.linear Q k) bf)⟩

theorem full (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (R : X→L[ℝ]A) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (e : State d n ≃State d n) (he : ∀z,e z=chartT C.frame C.p1 R (t,z)) (k : ℕ) :
    ContDiff ℝ ω e ∧ ContDiff ℝ ω e.symm ∧ Bounded e k ∧ Bounded e.symm k := by
  obtain ⟨D,hD,_⟩ := VisitGainTimeInitialSideMultiplier.actual C ht
  obtain ⟨hE,hI,hB,hIB⟩ := root C ht D hD k
  have eq : e=rowEquiv R hR D := by
    apply Equiv.ext
    intro y
    rw [he]
    exact congrArg (fun g:X→X→X=>replaceRow R g y) (funext (fun x=>funext (fun a=>
      (initial_is_b C.frame C.p1 t x a).trans (hD x a).symm)))
  rw [eq]
  obtain ⟨s₀,b₀⟩ := insert R (fun x=>D x) k hE hB
  obtain ⟨s₁,b₁⟩ := insert R (fun x=>(D x).symm) k hI hIB
  exact ⟨s₀,s₁,b₀,b₁⟩

#print axioms full
end
end ColdStartV13.V0808InitialSideChartJets
