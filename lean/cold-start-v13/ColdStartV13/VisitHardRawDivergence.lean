import ColdStartV13.VisitHardAdjointCommute
import ColdStartV13.VisitHardPolynomialInputs
import ColdStartV13.VisitHardAdjointPairInt
import ColdStartV13.VisitHardFibreGrowth

namespace ColdStartV13.VisitHardRawDivergence
open MeasureTheory ProbabilityTheory Set Real InnerProductSpace Finset ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitHardAdjointCommute ColdStartV13.VisitHardPolynomialInputs
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitProjectedHardWindow (lowerDiv)
open ColdStartV13.ExponentialSquareMoment
open private starL from ColdStartV13.VisitActualGramField
open scoped RealInnerProductSpace MeasureTheory ProbabilityTheory Gradient
noncomputable section
set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 270000

section FiniteSum
variable {Z D : Type*} [NormedAddCommGroup Z] [NormedAddCommGroup D]
theorem poly_neg {f : D→Z} (h : Poly f) : Poly (fun x => -f x) := by
  obtain ⟨C,hC,n,h⟩ := h
  exact ⟨C,hC,n,fun x => (norm_neg (f x)).le.trans (h x)⟩

theorem poly_finsum {ι : Type*} [Fintype ι] (f : ι→D→Z) (h : ∀i, Poly (f i)) :
    Poly (fun x => ∑ i, f i x) := by
  classical
  have hs (s : Finset ι) : Poly (fun x => ∑i∈s, f i x) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by norm_num,0,by simp⟩
    | insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using poly_add (h i) ih
  exact hs univ
end FiniteSum

variable {I K : Type*} [Fintype I] [Fintype K]
local notation "X" => V I
local notation "Y" => V K
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X
local notation "Op" => (X→L[ℝ]X)
local notation "DOp" => (X→L[ℝ]Op)
local notation "Bim" => ((Op×DOp)→L[ℝ]Y)

/-- The operator multiplying the actual lower momentum Hessian and its
position jet has polynomial growth in x, by the original J,N derivatives.
The constants here are used for Fubini only, not the mixed-price estimate. -/
theorem true_adjoint_coeff_poly (J : X→ℝ) (N : X→Y→L[ℝ]X) (hJ : C1Poly J) (hN : C1Poly N) :
    Poly (jetPayoff J N) := by
  let adj := (starL : (Y→L[ℝ]X)→L[ℝ](X→L[ℝ]Y))
  have hG : Poly (gradient J) := poly_linear (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap hJ.2.2
  have hNm : Poly (fun x => (N x).adjoint) := poly_linear adj hN.2.1
  unfold jetPayoff
  apply poly_finsum
  intro i
  let e := std i
  let B := (ContinuousLinearMap.apply ℝ X e).comp (fst ℝ Op DOp)
  let D := (ContinuousLinearMap.apply ℝ X e).comp ((ContinuousLinearMap.apply ℝ Op e).comp (snd ℝ Op DOp))
  let rB := (compL ℝ (Op×DOp) X Y).flip B
  let rD := (compL ℝ (Op×DOp) X Y).flip D
  have hJ₁ : Poly (fun x => ⟪gradient J x,e⟫_ℝ) := by
    have hw : Poly (fun x => ⟪e,gradient J x⟫_ℝ) := poly_linear (innerSL ℝ e) hG
    exact (show (fun x => ⟪gradient J x,e⟫_ℝ) = (fun x => ⟪e,gradient J x⟫_ℝ) from funext fun x => real_inner_comm _ _) ▸ hw
  have hB : Poly (fun x => (N x).adjoint.comp B) := poly_linear rB hNm
  have hD : Poly (fun x => (N x).adjoint.comp D) := poly_linear rD hNm
  have hDN : Poly (fun x => (fderiv ℝ N x e).adjoint.comp B) :=
    poly_linear rB (poly_linear adj (poly_linear (ContinuousLinearMap.apply ℝ (Y→L[ℝ]X) e) hN.2.2))
  change Poly (fun x => ⟪gradient J x,e⟫_ℝ • ((N x).adjoint.comp B) - (((N x).adjoint.comp D) + ((fderiv ℝ N x e).adjoint.comp B)))
  simp only [sub_eq_add_neg]
  exact poly_add (poly_bilinear (lsmul ℝ ℝ : ℝ→L[ℝ] Bim →L[ℝ]Bim) hJ₁ hB) (poly_neg (poly_add hD hDN))

open ColdStartV13.VisitDerivativeBump
open ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitClockPositionEnvelope
open ColdStartV13.VisitShiftedDerivativeBudget
open ColdStartV13.VisitOUPositionPolynomial (observedPair_norm_le)
open ColdStartV13.ComparisonMomentStep (prod_hasMoment std_hasMoment)

theorem coeff_continuous (J : X→ℝ) (N : X→Y→L[ℝ]X) (hJ : ContDiff ℝ 1 J) (hN : ContDiff ℝ 1 N) :
    Continuous (jetPayoff J N) := by
  let adj := (starL : (Y→L[ℝ]X)→L[ℝ](X→L[ℝ]Y))
  have hG : Continuous (gradient J) := (toDual ℝ X).symm.continuous.comp (hJ.continuous_fderiv one_ne_zero)
  have hmN : Continuous (fun x => (N x).adjoint) := adj.continuous.comp hN.continuous
  have hdN := hN.continuous_fderiv one_ne_zero
  unfold jetPayoff
  apply continuous_finsetSum
  intro i _
  dsimp only
  have hn : Continuous (fun x => (fderiv ℝ N x (std i)).adjoint) :=
    adj.continuous.comp (hdN.clm_apply continuous_const)
  exact ((hG.inner (𝕜:=ℝ) continuous_const).smul (hmN.clm_comp continuous_const)).sub
    ((hmN.clm_comp continuous_const).add (hn.clm_comp continuous_const))

/-- A polynomially growing field of the *actual lower read* is L² on
the unnormalized selected window times the true upper law and fresh noise. -/
theorem raw_L2 {Z : Type*} [NormedAddCommGroup Z]
    (μ : Measure S) [IsProbabilityMeasure μ] (hMom : HasMoment μ)
    {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (χ : ℝ→ℝ) (hχ : ∀p, χ p≤1) (T : ℝ→S→Z) (n : ℕ) {C : ℝ} (hC : 0≤C)
    (hG : ∀p∈Icc a (a+1), ∀z, ‖T p z‖≤C*(1+‖z‖)^n) :
    let read := fun p (q : S×X) => (q.1.1,lowerMomentum c v p q.1.2 q.2)
    let ρ := bumpLaw a χ
    AEStronglyMeasurable (fun s : ℝ×(S×X) => T s.1 (read s.1 s.2)) (ρ.prod (μ.prod Γ)) →
    MemLp (fun s : ℝ×(S×X) => T s.1 (read s.1 s.2)) 2 (ρ.prod (μ.prod Γ)) := by
  intro read ρ hM
  let _ : IsFiniteMeasure ρ := (bumpLaw_subprobability a χ hχ).1
  let H := fun q : S×X => (C*2^n)*(1+‖q‖)^n
  have hMom' : HasMoment (μ.prod Γ) := prod_hasMoment hMom std_hasMoment
  have hL : MemLp H 2 (μ.prod Γ) := PolynomialMoment.memLp_two_of_growth hMom' (by fun_prop) n (C:=C*2^n)
    (ae_of_all _ fun q => by dsimp only [H]; rw [Real.norm_of_nonneg (by positivity)])
  have hi : ∀ᵐ s : ℝ×(S×X) ∂ρ.prod (μ.prod Γ), s.1∈Icc a (a+1) :=
    (Measure.quasiMeasurePreserving_fst (μ:=ρ) (ν:=μ.prod Γ)).ae (bumpLaw_supported a χ)
  apply (memLp_two_iff_integrable_sq_norm hM).2
  have hh := ((hL.integrable_norm_pow (p:=2) (by norm_num)).comp_snd ρ)
  apply hh.mono' (hM.norm.pow 2)
  filter_upwards [hi] with s hs
  let z := s.2
  have ht := (shifted_ou_time_and_noise hc hc' ha hs hv).1.le
  have ho := observedPair_norm_le ht z.1.2 z.2
  have hx : ‖z.1.1‖≤‖z‖ := (norm_fst_le z.1).trans (norm_fst_le z)
  have hy : ‖z.1.2‖≤‖z‖ := (norm_snd_le z.1).trans (norm_fst_le z)
  have hz : ‖z.2‖≤‖z‖ := norm_snd_le z
  have hr : ‖read s.1 z‖≤2*‖z‖ := by
    change max ‖z.1.1‖ ‖OUGradientBudget.observedPair (ouPrecisionClock c v s.1) (z.1.2,z.2)‖ ≤ _
    exact max_le (by linarith [norm_nonneg z]) (by linarith)
  have hBase : 1+‖read s.1 z‖≤2*(1+‖z‖) := by linarith
  have hB := (hG s.1 hs (read s.1 z)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBase n) hC)
  rw [mul_pow,←mul_assoc] at hB
  change ‖(‖T s.1 (read s.1 z)‖^2 : ℝ)‖≤‖H z‖^2
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (by dsimp [H]; positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) hB 2

local notation "D₁" => (S→L[ℝ]X)
local notation "D₂" => (S→L[ℝ]D₁)

/-- Fixed linear map extracting the two spatial Hessian/position blocks. -/
def extractJet : (D₁×D₂) →L[ℝ](Op×DOp) :=
  let Q := momentumSlot (I:=I)
  let B := Q.comp (fst ℝ D₁ D₂)
  let slice := (compL ℝ X S D₁).flip (inl ℝ X X)
  let post := (compL ℝ X D₁ Op) Q
  B.prod (post.comp (slice.comp (snd ℝ D₁ D₂)))

def observedJet (J : X→ℝ) (N : X→Y→L[ℝ]X) (w : ℝ→S→X) (p : ℝ) (z : S) : Y :=
  jetPayoff J N z.1 (extractJet (fderiv ℝ (w p) z, fderiv ℝ (fderiv ℝ (w p)) z))

theorem observedJet_eq (J : X→ℝ) (N : X→Y→L[ℝ]X) (hN : Differentiable ℝ N)
    (w : ℝ→S→X) (p : ℝ) (hw : ContDiff ℝ 2 (w p)) (z : S) :
    lowerDiv J N w p z = observedJet J N w p z := by
  let T := fun y : X => momentumBlock (w p) (y,z.2)
  let s := inl ℝ X X
  have hs : HasFDerivAt (fun y : X => (y,z.2)) s z.1 := (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have h2 := ((hw.fderiv_right (m:=1) (by norm_num)).differentiable_one z).hasFDerivAt
  have hT : HasFDerivAt T (momentumSlot.comp ((fderiv ℝ (fderiv ℝ (w p)) z).comp s)) z.1 :=
    (momentumSlot (I:=I)).hasFDerivAt.comp _ (h2.comp _ hs)
  change _root_.ColdStartV13.VisitMatrixPositionCutoff.localDiv (std (I:=I)) (gradient J) (VisitRectangularPositionAdjoint.sourceR N T) z.1 = _
  rw [localDiv_jetPayoff _ _ _ _ (hN _) hT.differentiableAt,hT.fderiv]
  rfl

theorem observedJet_meas (J : X→ℝ) (N : X→Y→L[ℝ]X) (hJ : C1Poly J) (hN : C1Poly N)
    (w : ℝ→S→X) (h₁ : Measurable (fun s : ℝ×S => fderiv ℝ (w s.1) s.2))
    (h₂ : Measurable (fun s : ℝ×S => fderiv ℝ (fderiv ℝ (w s.1)) s.2)) :
    Measurable (Function.uncurry (observedJet J N w)) := by
  have hm := (coeff_continuous J N hJ.1 hN.1).measurable.comp
    (measurable_fst.comp (measurable_snd : Measurable (Prod.snd : ℝ×S→S)))
  have hE := (extractJet (I:=I)).continuous.measurable.comp (h₁.prodMk h₂)
  exact (continuous_fst.clm_apply continuous_snd).measurable.comp (hm.prodMk hE)

theorem observedJet_poly (J : X→ℝ) (N : X→Y→L[ℝ]X) (hJ : C1Poly J) (hN : C1Poly N)
    (w : ℝ→S→X) (a : ℝ) (n : ℕ) {D : ℝ} (hD : 0≤D)
    (h : ∀ p∈Icc a (a+1), ∀z, ‖fderiv ℝ (w p) z‖≤D*(1+‖z‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (w p)) z‖≤D*(1+‖z‖)^n) :
    ∃ C : ℝ, 0≤C ∧ ∃ m : ℕ, ∀p∈Icc a (a+1), ∀z, ‖observedJet J N w p z‖≤C*(1+‖z‖)^m := by
  obtain ⟨B,hB,m,hK⟩ := true_adjoint_coeff_poly J N hJ hN
  let E := extractJet (I:=I)
  refine ⟨B*(‖E‖*D),by positivity,m+n,fun p hp z => ?_⟩
  let Z := (fderiv ℝ (w p) z,fderiv ℝ (fderiv ℝ (w p)) z)
  have hz : ‖Z‖ ≤ D*(1+‖z‖)^n := max_le (h p hp z).1 (h p hp z).2
  have hy : ‖E Z‖ ≤ (‖E‖*D)*(1+‖z‖)^n :=
    (E.le_opNorm Z).trans ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  have hx := (hK z.1).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_fst_le z) 1) m) hB)
  exact ((jetPayoff J N z.1).le_opNorm _).trans ((mul_le_mul hx hy (norm_nonneg _) (by positivity)).trans_eq
    (by rw [pow_add]; ring))

theorem raw_adjoint_pair (μ : Measure S) [IsProbabilityMeasure μ] (hMom : HasMoment μ)
    (J : X→ℝ) (N : X→Y→L[ℝ]X) (hJ : C1Poly J) (hN : C1Poly N)
    (w : ℝ→S→X) {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a)
    (hv : v∈Icc (a+2) (a+3)) (χ : ℝ→ℝ) (hχ : ∀p, χ p≤1) (F : S→Y) (hf : MemLp F 2 μ)
    (hW : ∀ p∈Icc a (a+1), ContDiff ℝ 2 (w p))
    (h₁ : Measurable (fun s : ℝ×S => fderiv ℝ (w s.1) s.2))
    (h₂ : Measurable (fun s : ℝ×S => fderiv ℝ (fderiv ℝ (w s.1)) s.2))
    (n : ℕ) {D : ℝ} (hD : 0≤D)
    (h : ∀ p∈Icc a (a+1), ∀z, ‖fderiv ℝ (w p) z‖≤D*(1+‖z‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (w p)) z‖≤D*(1+‖z‖)^n) :
    let ρ := bumpLaw a χ
    let read := fun p (q : S×X) => (q.1.1,lowerMomentum c v p q.1.2 q.2)
    Integrable (fun s : ℝ×(S×X) => ⟪lowerDiv J N w s.1 (read s.1 s.2),F s.2.1⟫_ℝ) (ρ.prod (μ.prod Γ)) := by
  intro ρ read
  let _ : IsFiniteMeasure ρ := (bumpLaw_subprobability a χ hχ).1
  let z := fun s : ℝ×(S×X) => (s.1,read s.1 s.2)
  have hz : Measurable z := by
    dsimp only [z,read,lowerMomentum,OUGradientBudget.observedPair,OUIntegratedMark.clock,
      ouPrecisionClock,VisitSparePrecisionSpeed.spareLogGain,VisitSparePrecisionSpeed.spareVariance]
    fun_prop
  obtain ⟨C,hC,m,hP⟩ := observedJet_poly J N hJ hN w a n hD h
  have hi := raw_L2 μ hMom hc hc' ha hv χ hχ (observedJet J N w) m hC hP
    (((observedJet_meas J N hJ hN w h₁ h₂).comp hz).aestronglyMeasurable)
  have hF : MemLp (fun s : ℝ×(S×X) => F s.2.1) 2 (ρ.prod (μ.prod Γ)) :=
    (hf.comp_fst Γ).comp_snd ρ
  have hin := (Measure.quasiMeasurePreserving_fst (μ:=ρ) (ν:=μ.prod Γ)).ae (bumpLaw_supported a χ)
  apply (VisitAdjointHilbertPair.inner_pair_energy _ _ _ hi hF).1.congr
  filter_upwards [hin] with s hs
  rw [observedJet_eq _ _ hN.1.differentiable_one _ _ (hW _ hs)]

end
end ColdStartV13.VisitHardRawDivergence
#print axioms ColdStartV13.VisitHardRawDivergence.true_adjoint_coeff_poly
#print axioms ColdStartV13.VisitHardRawDivergence.raw_L2
#print axioms ColdStartV13.VisitHardRawDivergence.raw_adjoint_pair
