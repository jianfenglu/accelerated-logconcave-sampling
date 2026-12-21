import ColdStartV13.V0806InitialDensityEnvelope
import ColdStartV13.V0806FiniteInputLogJets
import ColdStartV13.V0806RetainedGaussianTails
import ColdStartV13.VisitTerminalNativeAllDensityJets
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Every derivative order on the unique Haar density of the already
chosen physical initial chart, for both original observation laws.
The genuine retained marginals and discarded conditional tails are
computed from the identical density, not a new version in each fibre. -/
namespace ColdStartV13.V0806InitialAllDensityJets
open Set MeasureTheory ContinuousLinearMap Real
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitTerminalUnitTaggedDensity (inputLaw)
open ColdStartV13.VisitTerminalAllLabels (size paths paths_inj)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.VisitActualMixedGainTape (paddedRows_length)
open ColdStartV13.VisitReducedInitialRow (paddedRows)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitTerminalAllNodeFiniteJets (FiniteJet clm chain plus)
open ColdStartV13.VisitStackPolynomialLogTransport (PolyJets)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackNativeLeaves (Realized)
open scoped ContDiff
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "S" => State d m

/-- Uniqueness before taking any derivative or marginal: continuity
upgrades equality of the original Haar densities to literal equality. -/
theorem unique_density {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [SigmaFinite μ] [μ.IsOpenPosMeasure]
    (f g : Y→ℝ) (hf : Continuous f) (hg : Continuous g) (pf : ∀x,0≤f x) (pg : ∀x,0≤g x)
    (h : densityLaw μ f=densityLaw μ g) : f=g := by
  have hAE := (withDensity_eq_iff_of_sigmaFinite
    (μ:=μ) hf.measurable.ennreal_ofReal.aemeasurable hg.measurable.ennreal_ofReal.aemeasurable).1 h
  apply Measure.eq_of_ae_eq (μ:=μ) _ hf hg
  filter_upwards [hAE] with x hx
  simpa only [Function.comp_apply,ENNReal.toReal_ofReal (pf x),ENNReal.toReal_ofReal (pg x)] using
    congrArg ENNReal.toReal hx

theorem chart_jets (D : Data d) (k : Fin m) {t : ℝ} (ht : t∈Icc 0 (1/2))
    (e : Tape X 0≃Tape X 0)
    (hRead : ∀ x z,e (x,z)=(x,initialMomentumAt D.frame D.p1 ((2*t,x),z))) :
    let r : Slots m 0 := .root k
    let hr : r.rows.Nodup := List.nodup_singleton _
    let E := chart r hr e
    ∀ n,FiniteJet n E ∧ FiniteJet n E.symm := by
  intro r hr E n
  have hA : 90≤D.A := by have := D.hA; omega
  have ht2 : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  let f := fun y : X×X=>initialMomentumAt D.frame D.p1 ((2*t,y.1),y.2)
  let P : Program X 0 := .root ((2*t)/2) f
  have hR : Realized D.frame D.p1 Radii.root P :=
    .root (2*t) ht2 f (fun _=>rfl)
  obtain ⟨e',hf,_,he,hi,hb,hbi⟩ := VisitStackBoundedTriangular.chart_bounded P
    (VisitStackBoundedRealized.realized_bounded hA D.k16 rfl D.cut D.hk D.hU D.hsc D.hlip
      D.x₀ D.hmode hR n)
  have heq : e'=e := by
    apply Equiv.ext
    intro y
    obtain ⟨x,z⟩ := y
    exact (hf (x,z)).trans (hRead x z).symm
  subst e'
  let Q := r.pack (d:=d)
  let I := r.fill (d:=d)
  let N := -(ContinuousLinearMap.id ℝ (Tape X 0))
  let D₀ := ContinuousLinearMap.id ℝ S
  have nQ : FiniteJet n (fun w=> -(Q w)) := chain (f:=Q) (g:=N) (clm n Q) (clm n N)
  have body (g : Tape X 0→Tape X 0) (hg : FiniteJet n g) :
      FiniteJet n (VisitTraceExtension.replace Q I g) := by
    let u := g ∘ Q
    let v := fun w=> -(Q w)
    have h := plus (f:=u) (g:=v) (chain (f:=Q) (g:=g) (clm n Q) hg) nQ
    have h' := plus (f:=D₀) (g:=I ∘ (u+v)) (clm n D₀)
      (chain (f:=u+v) (g:=I) h (clm n I))
    change FiniteJet n (fun w=>w+I (g (Q w)+ -(Q w))) at h'
    change FiniteJet n (fun w=>w+I (g (Q w)-Q w))
    simpa only [sub_eq_add_neg] using h'
  exact ⟨body e ⟨he,hb⟩,body e.symm ⟨hi,hbi⟩⟩

def DensityJets (μ : Measure S) (E : S≃S) : Prop :=
  ∃ f, μ.map E=densityLaw (vol d m) f ∧ (∀x,0<f x) ∧
    ContDiff ℝ ω f ∧ TameRatio f 1 ∧
    (∀ n,∃ C≥1,∀x,‖iteratedFDeriv ℝ n f x‖≤C*(1+‖x‖)^((n+1)*n)*f x) ∧
    V0806RetainedGaussianTails.Retained (μ.map E) volume f (fun n=>(n+1)*n)

theorem upgrade (μ : Measure S) (E : S≃S)
    (hJ : ∀ n,FiniteJet n E ∧ FiniteJet n E.symm)
    (h : V0806InitialDensityEnvelope.Pushed μ E)
    (hG : ∃ g : S→ℝ, μ=densityLaw (vol d m) (fun x=>exp (g x)) ∧ ContDiff ℝ ω g ∧
      ∀ n,PolyJets g n (n+1)) :
    DensityJets μ E := by
  obtain ⟨f,hf,hC,hTf,hObs,_,hT,hPos⟩ := h
  obtain ⟨g,hg,hω,hJets⟩ := hG
  let : (vol d m).IsAddHaarMeasure := by unfold vol; infer_instance
  have hEq := unique_density (vol d m) f (fun x=>exp (g x)) hC.continuous hω.continuous.rexp
    (fun x=>by
      obtain ⟨_,_,L,_,b,_,_,hL,_,_,_,_,hLow,_⟩ := hTf
      exact (mul_nonneg hL.le (exp_nonneg _)).trans (hLow x))
    (fun _=>exp_nonneg _) (hf.symm.trans hg)
  rw [hEq] at hObs hT hPos
  let F := fun y : S=>|(fderiv ℝ E.symm y).det| * exp (g (E.symm y))
  have H (n : ℕ) :=
    VisitStackNativeDensityRatios.actual_density (vol d m) g hω E (hJ 0).1.1 (hJ 0).2.1
      (hJets n) (hJ (n+1)).1.2 (hJ (n+1)).2.2
  refine ⟨F,hObs,hPos,(H 0).2.1,hT,fun n=>(H n).2.2,?_⟩
  apply V0806RetainedGaussianTails.actual _ volume F hObs hT ((H 0).2.1.of_le (by simp))
  intro n
  obtain ⟨K,hK,hF⟩ := (H n).2.2
  exact ⟨K,zero_le_one.trans hK,hF⟩

theorem actual (D : Data d) (h : ℕ) {t : ℝ} (ht : t∈Icc 0 (1/2))
    (e : Tape X 0≃Tape X 0)
    (hRead : ∀ x z,e (x,z)=(x,initialMomentumAt D.frame D.p1 ((2*t,x),z))) :
    let r : Slots (M D.p h) 0 := .root (slot none)
    let hr : r.rows.Nodup := List.nodup_singleton _
    let E := chart r hr e
    ∀ {ξ : ℝ},0<ξ → ∀ (history : ℕ→ℝ×ℝ) (j time : ℕ) (a b : ℝ)
      (ζ : Fin (paddedRows D.p (h+1) (size D.p h) a b).length→ℝ),
      (∀i,0≤ζ i) → (∀i,ζ i≤1) →
      let hh := congrArg (·+1) (paddedRows_length D.p (h+1) (size D.p h) a b)
      DensityJets (reindex hh (inputLaw D.frame h ξ history j (h+1) (size D.p h) time a b (paths D.p h) ζ)) E ∧
      ∀ {p : ℝ},10≤p →
        DensityJets (reindex hh (rawLaw D.frame h ξ history j (h+1) (size D.p h) time a b (paths D.p h) ζ p)) E := by
  intro r hr E ξ hξ history j time a b ζ hζ hζ' hh
  have hJ (n : ℕ) := chart_jets D (slot (p:=D.p) (h:=h) none) ht e hRead n
  obtain ⟨e',he,hi,_,_,_,_,_,hRead',_,_,_⟩ :=
    V0806InitialAmbientJets.actual (h:=h) D (slot (p:=D.p) (h:=h) none) ht
  have hEq : e'=e := by
    apply Equiv.ext
    rintro ⟨x,z⟩
    exact (hRead' x z).trans (hRead x z).symm
  subst e'
  have hEt := V0806InitialDensityEnvelope.actual D h ht e he hi hRead hξ history j time a b ζ hζ hζ'
  constructor
  · apply upgrade _ E hJ hEt.1
    exact VisitTerminalNativeAllDensityJets.idx hh _
      (VisitTerminalTaggedInputLogJets.actual D.frame h hξ history j (h+1) (size D.p h) time
        D.p1 a b (paths D.p h) (paths_inj D.p h) ζ hζ hζ')
  · intro p hp
    apply upgrade _ E hJ (hEt.2 hp)
    exact VisitTerminalNativeAllDensityJets.idx hh _
      (V0806FiniteInputLogJets.actual D.frame h hξ history j (h+1) (size D.p h) time
        D.p1 a b (paths D.p h) (paths_inj D.p h) ζ hζ hζ' hp)

#print axioms actual
end
end ColdStartV13.V0806InitialAllDensityJets

#assert_standard_axioms ColdStartV13.V0806InitialAllDensityJets.actual
