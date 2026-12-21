import ColdStartV13.V0808MixedT4SignedActualRead
import ColdStartV13.VisitClockPayoffFubini
import ColdStartV13.V0808MixedT4SignedPrecision

/-! Use only the original high/low chart and the independent Gaussian
noise. The exact lower face proof and the high adjoint commutation are
joined by integrals of the actual payoffs, with the two joint L¹ receipts
kept separate from the already verified signed score correction. -/
namespace ColdStartV13.V0808MixedT4SignedGlobalFubini
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitClockPayoffFubini (exchange exchange_preserving)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.WeightedRowBochner (adjoint)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808MixedT4PhysicalLower (K retained)
open ColdStartV13.V0808MixedT4RawScalarTape (High originalHigh originalTape lowerWindow scaled)
open ColdStartV13.V0808MixedT4FixedNativeLaws (Face facePerm sideMeasure side lower_split face_map)
open ColdStartV13.V0808MixedT4FixedNativeCE (lowerPayoff)
open ColdStartV13.V0808MixedT4SignedNativeRows (φ row)
open ColdStartV13.V0808MixedT4SignedNativeIPP (dir)
open ColdStartV13.V0808MixedT4RawRetainedDelta (coeff)
open ColdStartV13.V0808MixedT4RawNativeMultiplier (chosen)
open ColdStartV13.V0808MixedT4NativeQ (f)
open ColdStartV13.V0808MixedT4SignedActualRead (tapeRead preservation face_fibres)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def lowerDerivative (D : Inputs d) (E : D.Ambient≃D.Ambient) (t p : ℝ) (z : High D) : ℝ :=
  ∑ j : Fin d,∑ i : Fin d,fderiv ℝ (φ D E t z.1.2 j) (z.1.1,z.2) (dir i)*
    row D E t p z.1.2 i j (z.1.1,z.2)

def lowerReference (D : Inputs d) (E : D.Ambient≃D.Ambient) (t p : ℝ) (z : High D) : ℝ :=
  ∑ j : Fin d,∑ i : Fin d,φ D E t z.1.2 j (z.1.1,z.2)*
    adjoint (D.heatField t z.1.2) i (fun x=>row D E t p z.1.2 i j (x,z.2)) z.1.1

/-- Glue the genuine normalized side identities before applying the
quantitative window. The norm-integrability parameters are the exact
three scalar payoffs on the literal lower measure. -/
theorem precision (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {E : D.Ambient≃D.Ambient} {t p v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p)
    (he : D.Chart t E) (rp : D.Factor E p) (rv : D.Factor E v) (hf : rp.fullDensity=f D E p) :
    let μp := (D.fullLaw E p).map (split D.spare)
    let A := coeff D E t (chosen D E)
    Integrable (lowerDerivative D E t p) μp →
    Integrable (lowerReference D E t p) μp →
    Integrable (lowerPayoff D E t p A) μp →
    (∫ z,lowerDerivative D E t p z ∂μp)=(∫ z,lowerReference D E t p z ∂μp)-
      ∫ z,lowerPayoff D E t p A z ∂μp := by
  intro μp A hDer hRef hCorr
  let ν := retained D E
  let : IsProbabilityMeasure ν := rv.retainedProb
  let κ := K D rv
  let : IsMarkovKernel κ := rv.unitSpareMarkov
  let c := D.retainedMass
  let τ := sideMeasure D ν
  let lo := side D ν κ (absoluteGain c p)
  let B := lowerDerivative D E t p ∘ (facePerm D).symm
  let V := lowerReference D E t p ∘ (facePerm D).symm
  let U := lowerPayoff D E t p A ∘ (facePerm D).symm
  let σ := τ ⊗ₘ lo
  let I := fun g : Face D→ℝ=>∫ b,∫ z,g (b,z) ∂lo b ∂τ
  have hLo : MeasurePreserving (facePerm D) μp σ :=
    (face_map D (D.fullLaw E p) ν κ (absoluteGain c p) (lower_split D rp rv)).2
  have hInv := hLo.symm (facePerm D)
  have hEmb := (facePerm D).symm.measurableEmbedding
  have hB : Integrable B σ := (hInv.integrable_comp_emb hEmb).2 hDer
  have hV : Integrable V σ := (hInv.integrable_comp_emb hEmb).2 hRef
  have hU : Integrable U σ := (hInv.integrable_comp_emb hEmb).2 hCorr
  have hBI : Integrable (fun b=>∫ z,B (b,z) ∂lo b) τ := hB.integral_compProd
  have hVI : Integrable (fun b=>∫ z,V (b,z) ∂lo b) τ := hV.integral_compProd
  have hUI : Integrable (fun b=>∫ z,U (b,z) ∂lo b) τ := hU.integral_compProd
  have hEq : (fun b=>∫ z,B (b,z) ∂lo b)=ᵐ[τ]
      fun b=>(∫ z,V (b,z) ∂lo b)-∫ z,U (b,z) ∂lo b := by
    obtain ⟨hCarrier,hSide⟩ := face_fibres D rp rv
    filter_upwards [hCarrier,hSide] with b hb hs
    rw [hs]
    exact V0808MixedT4SignedLocalIntegrable.on_side D hξ hpaths ht he hp rp hf b hb
  have hF (g : Face D→ℝ) (hg : Integrable g σ) : ∫ z,g z ∂σ=I g := Measure.integral_compProd hg
  have hBoth : I B=I V-I U := by
    unfold I
    rw [integral_congr_ae hEq,integral_sub hVI hUI]
  calc
    _ = ∫ z,B z ∂σ := (hInv.integral_comp' (lowerDerivative D E t p)).symm
    _ = I B := hF B hB
    _ = I V-I U := hBoth
    _ = (∫ z,V z ∂σ)-∫ z,U z ∂σ := by rw [hF V hV,hF U hU]
    _ = _ := congrArg₂ (· - ·) (hInv.integral_comp' (lowerReference D E t p))
      (hInv.integral_comp' (lowerPayoff D E t p A))

/-- The exact high read of the native reference term before commuting the
OU derivative. The parameterised pullback uses the same reference row. -/
def referenceTape (D : Inputs d) (E : D.Ambient≃D.Ambient) (t v : ℝ) (ψ : ℝ→ℝ)
    (q : ℝ×(High D×X)) : ℝ :=
  ψ q.1*lowerReference D E t q.1 (tapeRead D q.1 v q.2)

/-- This equation is a signed equality, not an absolute or positivity
replacement. Its hypothesis is the genuine joint raw reference L¹;
pointwise integrability is not treated as equivalent to that condition. -/
theorem reference_fubini (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {E : D.Ambient≃D.Ambient} {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) (he : D.Chart t E)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm) (rv : D.Factor E v)
    (ψ : ℝ→ℝ)
    (hLo : ∀ᵐ p ∂lowerWindow a,Integrable (lowerReference D E t p)
      ((D.fullLaw E p).map (split D.spare)))
    (hRaw : Integrable (referenceTape D E t v ψ) (originalTape D a rv)) :
    (∫ p,ψ p*(∫ z,lowerReference D E t p z ∂(D.fullLaw E p).map (split D.spare)) ∂lowerWindow a)=
      ∫ z : High D,∫ q : ℝ×X,ψ q.1*lowerReference D E t q.1
        (tapeRead D q.1 v (z,q.2)) ∂(lowerWindow a).prod (stdGaussian X) ∂originalHigh D rv := by
  let ρ := lowerWindow a
  let μ := originalHigh D rv
  let γ := stdGaussian X
  let F := referenceTape D E t v ψ
  let : IsFiniteMeasure ρ := by unfold ρ lowerWindow; infer_instance
  let : IsProbabilityMeasure (retained D E) := rv.retainedProb
  let : IsMarkovKernel (K D rv) := rv.unitSpareMarkov
  let : IsProbabilityMeasure μ := by unfold μ originalHigh; infer_instance
  have hWin : ∀ᵐ p ∂ρ,p∈Icc a (a+1) := ae_restrict_mem measurableSet_Icc
  have h1 : (∫ p,ψ p*(∫ z,lowerReference D E t p z ∂(D.fullLaw E p).map (split D.spare)) ∂ρ)=
      ∫ q,F q ∂ρ.prod (μ.prod γ) := by
    rw [integral_prod F hRaw]
    apply integral_congr_ae
    filter_upwards [hWin,hLo] with p hp hi
    have hp₀ : 10≤p := ha.trans hp.1
    have hpv : p<v := by linarith only [hp.2,hv.1]
    obtain ⟨rp,_⟩ := V0808MixedT4NativeLowerSections.pinned_factor D hξ hpaths ht hp₀ E he hE hEi
    have hP := preservation D hξ hpaths ht hp₀ hpv he rp rv
    rw [←integral_const_mul]
    have hm := (hi.const_mul (ψ p)).aestronglyMeasurable
    rw [←hP.map_eq] at hm
    have hMap := integral_map hP.measurable.aemeasurable hm
    rw [hP.map_eq] at hMap
    exact hMap
  have hSwap := exchange_preserving ρ μ γ
  rw [h1,←hSwap.integral_comp' F]
  have hFs := (hSwap.integrable_comp_emb exchange.measurableEmbedding).2 hRaw
  exact integral_prod _ hFs

end
end ColdStartV13.V0808MixedT4SignedGlobalFubini
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedGlobalFubini.precision
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedGlobalFubini.reference_fubini
