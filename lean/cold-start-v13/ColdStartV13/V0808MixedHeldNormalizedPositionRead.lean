import ColdStartV13.V0808MixedHeldNormalizedSideLaw

/-! The value and the x derivative of the genuine normalized lower Haar
slice are the physical OU integral and its derivative. The erased array
and the high/low laws are unchanged; the local envelope is earned. -/
namespace ColdStartV13.V0808MixedHeldNormalizedPositionRead
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped MeasureTheory Topology BigOperators
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitSparePhysical (basis)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw)
open ColdStartV13.VisitNativeTraceRead (atom peek peek_atom)
open ColdStartV13.VisitFullArrayChart (replaceRow)
open ColdStartV13.VisitRootMomentumInverse (initialMomentumAt)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff paddedCoeff_mass)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced reduced_mass)
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock clock_image_positive)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808InitialUnitInputEnvelope (unitInput)
open ColdStartV13.V0808InitialHeldSideHaar (face restore rootLift)
open ColdStartV13.V0808InitialHeldScheduledUpper (NativeFactor)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized sideMass carrier)
open ColdStartV13.V0808MixedHeldNormalizedSideLaw (sideLaw)
open ColdStartV13.V0808MixedHeldNativeOUTriple (triple dropHigh)
open ColdStartV13.V0808MixedHeldNativeOULowerAEMass (w lowerDensity)
open ColdStartV13.V0808MixedHeldNativeOUPositionDerivative (positionJet)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => X×X
local notation "Y" => State d n
local notation "V" => (volume : Measure X)

theorem normalized_smooth (j : Fin n) (f : Y→ℝ) (hf : ContDiff ℝ 1 f) (a : A) :
    ContDiff ℝ 1 (normalized j f a) := by
  have h : ContDiff ℝ 1 (fun z : S=>restore j (a,z)) := by
    change ContDiff ℝ 1 (fun z : S=>(z.1,a+rootLift j z.2))
    exact contDiff_fst.prodMk (contDiff_const.add ((rootLift j).contDiff.comp contDiff_snd))
  exact (hf.comp h).div_const _

theorem normalized_value_bound (j : Fin n) (f : Y→ℝ) (a : A)
    (ha : peek j ((0:X),a)=0) {C b : ℝ} (hC : 0<C) (hb : 0<b)
    (hEnv : ∀q,f q≤C*Real.exp (-b*‖q‖^2)) (hB : 0<sideMass j f a) :
    ∃ R : X→ℝ,Integrable R V ∧ ∀z : S,normalized j f a z≤R z.2 := by
  let K := 1+‖peek (d:=d) j‖
  let e := b/K^2
  let M := C/sideMass j f a
  have hK : 0<K := by dsimp [K];positivity
  have he : 0<e := by dsimp [e]; positivity
  have hM : 0≤M := by dsimp [M];positivity
  refine ⟨fun o=>M*(1+‖o‖)*Real.exp (-e*‖o‖^2),
    V0808MixedHeldScheduledJetEnvelope.envelope_integrable he M,?_⟩
  intro z
  let y := restore j (a,z)
  have hRestore : y=(z.1,a)+atom j z.2 := by
    symm
    change V0808MixedHeldNativeScheduledJetRead.insertSpare j a z.1 z.2=restore j (a,z)
    exact Prod.ext (add_zero _) rfl
  have hPeek : peek j y=z.2 := by
    rw [hRestore,map_add,peek_atom,ite_eq_left rfl]
    have h0 : peek j (z.1,a)=0 := ha
    rw [h0,zero_add]
  have hNorm : ‖z.2‖≤K*‖y‖ := by
    rw [←hPeek]
    exact ((peek j).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  have hSq : ‖z.2‖^2/K^2≤‖y‖^2 := by
    rw [←div_pow]
    exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hK.le)
      ((div_le_iff₀ hK).2 (by simpa only [mul_comm] using hNorm)) _
  have hExp : Real.exp (-b*‖y‖^2)≤Real.exp (-e*‖z.2‖^2) := by
    apply Real.exp_le_exp.mpr
    calc
      _≤ -b*(‖z.2‖^2/K^2) := mul_le_mul_of_nonpos_left hSq (neg_nonpos.mpr hb.le)
      _=_ := by unfold e;ring
  calc
    normalized j f a z ≤ (C*Real.exp (-b*‖y‖^2))/sideMass j f a :=
      div_le_div_of_nonneg_right (hEnv y) hB.le
    _ = M*Real.exp (-b*‖y‖^2) := by dsimp [M];ring
    _ ≤ M*Real.exp (-e*‖z.2‖^2) := mul_le_mul_of_nonneg_left hExp hM
    _ ≤ M*(1+‖z.2‖)*Real.exp (-e*‖z.2‖^2) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM
        (le_add_of_nonneg_right (norm_nonneg _))) (Real.exp_nonneg _)

def Reads (s : ℝ) (F G : S→ℝ) : Prop :=
  ∀ᵐ y ∂V,∀ x : X,G (x,y)=lowerDensity s F (x,y) ∧
    HasFDerivAt (fun u : X=>G (u,y)) (∫ o,w s y o • positionJet F x o ∂V) x

theorem of_side {s : ℝ} (hs : 0<s) (j : Fin n) (a : A) (ha : peek j ((0:X),a)=0)
    (f g : Y→ℝ) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfP : ∀q,0<f q) (hgP : ∀q,0<g q)
    (hB : 0<sideMass j f a) (hD : 0<sideMass j g a)
    {C b : ℝ} (hC : 0<C) (hb : 0<b) (hEnv : ∀q,f q≤C*Real.exp (-b*‖q‖^2))
    (hLaw : ((((sideLaw j f a).prod (stdGaussian X)).map (triple s)).map dropHigh)=sideLaw j g a)
    (hJet : ∀x₀ : X,∃ B : X→ℝ,Integrable B V ∧ ∀ x∈Metric.closedBall x₀ 1,∀ o : X,
      ‖positionJet (normalized j f a) x o‖≤B o) :
    Reads s (normalized j f a) (normalized j g a) := by
  let F := normalized j f a
  let G := normalized j g a
  have hF := normalized_smooth j f hf a
  have hG := normalized_smooth j g hg a
  have hFP (z : S) : 0<F z := div_pos (hfP _) hB
  have hGP (z : S) : 0<G z := div_pos (hgP _) hD
  obtain ⟨R,hR,hT⟩ := normalized_value_bound j f a ha hC hb hEnv hB
  have hSec (x : X) : Integrable (fun o : X=>F (x,o)) V := by
    have hPair : Continuous (fun o : X=>(x,o)) := continuous_const.prodMk continuous_id
    have H := hF.continuous.comp hPair
    exact hR.mono' H.aestronglyMeasurable (ae_of_all _ (fun o=>by
      rw [Real.norm_of_nonneg (hFP (x,o)).le]
      exact hT (x,o)))
  have hAE := V0808MixedHeldNativeOULowerAEMass.actual hs F G hF.continuous hG.continuous
    hFP (fun z=>(hGP z).le) hSec hLaw
  have hValue := V0808MixedHeldNativeOUPositionValues.actual hs F G hF.continuous hG.continuous
    (fun z=>(hFP z).le) R hR hT hAE
  have hDeriv := V0808MixedHeldNativeOUPositionDerivative.actual hs F G hF hG.continuous
    hFP R hR hT hAE hJet
  exact (hValue.and hDeriv).mono (fun _ h x=>⟨h.1 x,h.2 x⟩)

theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge C.p)) (hpaths : Function.Injective paths)
    {t p v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p) (hpv : p<v) :
    let n := (paddedRows C.p H nw g₁ g₂).length
    ∀ ζ : Fin n→ℝ, (∀i,0≤ζ i) → (∀i,ζ i≤1) →
    let M := State d (n+1)
    let i : Fin (n+1) := 0
    let j := Fin.last n
    let η := reduced (paddedCoeff C.p H nw g₁ g₂) ζ
    let c := ∑k,(η k)^2
    ∀ E : M≃M, (∀y,E y=replaceRow (lift (basis i))
      (fun x z=>initialMomentumAt C.frame C.p1 ((2*t,x),z)) y) →
    let Γ := fun q=>(rawLaw C.frame depth ξ hist step H nw time g₁ g₂ paths ζ q).map E
    let Γ₁ := (unitInput C.frame depth ξ hist step H nw time g₁ g₂ paths ζ).map E
    ∀ (rp : NativeFactor j (absoluteGain c p) Γ₁ (Γ p))
      (rv : NativeFactor j (absoluteGain c v) Γ₁ (Γ v)),
      ∀ᵐ a ∂(Γ v).map (fun y=>(face j y).1),
        Reads (ouPrecisionClock c v p) (normalized j rv.fullDensity a)
          (normalized j rp.fullDensity a) := by
  intro n ζ hζ₀ hζ₁ M i j η c E he Γ Γ₁ rp rv
  have hC₀ : 0≤c := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hC₁ : c≤1/128 :=
    (reduced_mass _ ζ hζ₀ hζ₁).trans (paddedCoeff_mass C.p H nw C.p1 g₁ g₂)
  have hs : 0<ouPrecisionClock c v p := clock_image_positive hC₀ hC₁ hp le_rfl hpv
    ⟨p,⟨le_rfl,le_rfl⟩,rfl⟩
  have hS := V0808MixedHeldNormalizedSideLaw.actual j Γ₁ (Γ p) (Γ v)
    hC₀ hC₁ hp hpv.le hs rp rv
  have hT := V0808MixedHeldNormalizedScheduledJet.actual C depth hξ hist step H nw time g₁ g₂
    paths hpaths ht (hp.trans hpv.le) ζ hζ₀ hζ₁ E he rv
  obtain ⟨U,b,hU,hb,hEnv⟩ := rv.fullUpper
  filter_upwards [carrier j (Γ v),hS,hT] with a ha hl hJet
  exact of_side hs j a ha rv.fullDensity rp.fullDensity (rv.fullSmooth.of_le (by norm_num))
    (rp.fullSmooth.of_le (by norm_num)) rv.fullPos rp.fullPos (rv.sideMassPos a)
    (rp.sideMassPos a) hU hb hEnv hl.2.2 hJet

end
end ColdStartV13.V0808MixedHeldNormalizedPositionRead
#assert_standard_axioms ColdStartV13.V0808MixedHeldNormalizedPositionRead.actual
#print axioms ColdStartV13.V0808MixedHeldNormalizedPositionRead.actual
