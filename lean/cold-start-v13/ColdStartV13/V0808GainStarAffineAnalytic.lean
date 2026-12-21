import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarRegularFrames
import ColdStartV13.VisitTerminalWindowTotalize
import ColdStartV13.VisitTerminalWindowAnalyticPredecessors
import ColdStartV13.VisitSparePrecisionSpeed

/-! Analytic lower mark fields derived from the common window log-jet
rather than checked separately at each p. Off the literal window we
only totalize the Borel representative; its in-window value is exact. -/
namespace ColdStartV13.V0808GainStarAffineAnalytic
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap Real
open GaussianSobolev (V)
open VisitHardPolynomialInputs (C1Poly Poly c1poly_fst c1poly_bilinear poly_add)
open VisitPositionMixedScore (momScore)
open VisitTerminalWindowTotalize (clip clip_mem clip_eq)
open VisitSparePrecisionSpeed (spareVariance spare_variance_bounds)
open V0808GainStarRegularFrames (AffineMark affine LogJets)
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => V (Fin d)
local notation "Y" => X×X

/-- The actual denominator is the physically normalized spare,
not the canonical observation gain. -/
def clampedScore (c a v : ℝ) (U : ℝ→Y→ℝ) : ℝ→Y→X :=
  fun p y=>(√(spareVariance c (clip a v p)))⁻¹ • momScore (U (clip a v p)) y

theorem score_fields {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hav : a≤v)
    (J : X→ℝ) (U : ℝ→Y→ℝ) (hU : Measurable (Function.uncurry U))
    (hJets : LogJets J U a v) :
    let Z := clampedScore c a v U
    Measurable (Function.uncurry Z) ∧ (∀p,ContDiff ℝ 2 (Z p)) ∧
    ∃k : ℕ,∃D≥0,∀p z,‖Z p z‖≤D*(1+‖z‖)^k ∧ ‖fderiv ℝ (Z p) z‖≤D*(1+‖z‖)^k := by
  intro Z
  let T := fun p=>clip a v p
  have hm : Measurable T := by
    unfold T clip
    fun_prop
  let U' := U ∘ T
  have hUC : Measurable (Function.uncurry U') :=
    hU.comp ((hm.comp measurable_fst).prodMk measurable_snd)
  have hU4 (p : ℝ) : ContDiff ℝ 4 (U' p) :=
    (hJets.fixed _ (ha.trans (clip_mem hav p).1)).1
  obtain ⟨hM,_,_,_,_,_⟩ := VisitTerminalWindowJetMeasurable.actual U' hUC hU4
  let weight := fun p=>(√(spareVariance c (T p)))⁻¹
  have hWeightM : Measurable weight :=
    (((hm.div (measurable_const.add hm)).sub_const c).sqrt).inv
  have hZm : Measurable (Function.uncurry Z) := (hWeightM.comp measurable_fst).smul hM
  obtain ⟨k,D,hD,hP⟩ := hJets.uniform
  have hD₀ : 0≤D := zero_le_one.trans hD
  have hZC (p : ℝ) : ContDiff ℝ 2 (Z p) :=
    ((hP (T p) (clip_mem hav p)).1.of_le (by norm_num)).const_smul (weight p)
  have hWeight (p : ℝ) : 0≤weight p ∧ weight p≤2 := by
    have h := (spare_variance_bounds hc hc' (ha.trans (clip_mem hav p).1)).1
    have hP : 0<spareVariance c (T p) := by linarith
    refine ⟨inv_nonneg.mpr (sqrt_nonneg _),?_⟩
    change (√(spareVariance c (T p)))⁻¹≤2
    rw [inv_le_iff_one_le_mul₀ (sqrt_pos.mpr hP)]
    have hHalf : (1/2:ℝ)≤√(spareVariance c (T p)) := calc
      _=√((1/2:ℝ)^2) := (sqrt_sq (by norm_num : 0≤(1/2:ℝ))).symm
      _≤_ := sqrt_le_sqrt (by linarith only [h])
    linarith only [hHalf]
  refine ⟨hZm,hZC,k,2*D,by positivity,?_⟩
  intro p z
  have w := hP (T p) (clip_mem hav p)
  let G := momScore (U (T p))
  have hG : Differentiable ℝ G := w.1.differentiable (by norm_num)
  have hF : fderiv ℝ (Z p) z=weight p • (fderiv ℝ G z) :=
    ((hG z).hasFDerivAt.const_smul (weight p)).fderiv
  have hG₀ : ‖G z‖≤D*(1+‖z‖)^k := by simpa only [G,norm_iteratedFDeriv_zero] using w.2 0 (by decide) z
  have hG₁ : ‖fderiv ℝ G z‖≤D*(1+‖z‖)^k := by simpa only [G,norm_iteratedFDeriv_one] using w.2 1 (by decide) z
  constructor
  · change ‖weight p • G z‖≤_
    rw [norm_smul,Real.norm_of_nonneg (hWeight p).1]
    exact (mul_le_mul (hWeight p).2 hG₀ (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  · rw [hF,norm_smul,Real.norm_of_nonneg (hWeight p).1]
    exact (mul_le_mul (hWeight p).2 hG₁ (norm_nonneg _) (by norm_num)).trans_eq (by ring)

/-- Use the true affine held coefficients and the common normalized
momentum jets to discharge the mark derivative requirements. Only
the upper actual mark L2 budget enters; this theorem supplies the
whole lower analytic family. -/
theorem mark {K : Type*} [Fintype K]
    (ν : Measure X) (κ : Kernel X X) (a : ℝ) (zHi : Y→X) (Z : ℝ→Y→X)
    (A : X→X→L[ℝ]V K) (b : X→V K)
    (hA : ContDiff ℝ 2 A) (hb : ContDiff ℝ 2 b)
    (hAP : C1Poly A) (hbP : C1Poly b) (hAb : ∃B : ℝ,∀x,‖A x‖≤B)
    (mZ : Measurable (Function.uncurry Z)) (hZ : ∀p,ContDiff ℝ 2 (Z p))
    (pZ : ∃k : ℕ,∃C≥0,∀p z,‖Z p z‖≤C*(1+‖z‖)^k ∧ ‖fderiv ℝ (Z p) z‖≤C*(1+‖z‖)^k)
    (hPaid : MemLp (affine A b zHi) 2 (ν ⊗ₘ κ)) :
    AffineMark ν κ a zHi Z A b := by
  let Af := fun y : Y=>A y.1
  let bf := fun y : Y=>b y.1
  let B := (ContinuousLinearMap.apply ℝ (V K) : X→L[ℝ](X→L[ℝ]V K)→L[ℝ]V K).flip
  have bC : ContDiff ℝ 2 bf := hb.comp contDiff_fst
  have aC : ContDiff ℝ 2 Af := hA.comp contDiff_fst
  have aP : C1Poly Af := c1poly_fst hAP
  have bP : C1Poly bf := c1poly_fst hbP
  have hMf : Measurable (fun q : ℝ×Y=>affine A b (Z q.1) q.2) :=
    (bC.continuous.measurable.comp measurable_snd).add
      (B.continuous₂.measurable.comp ((aC.continuous.measurable.comp measurable_snd).prodMk mZ))
  obtain ⟨k,C,hC,hC'⟩ := pZ
  have zP(p : ℝ) : C1Poly (Z p) :=
    ⟨(hZ p).of_le (by norm_num),⟨C,hC,k,fun y=>(hC' p y).1⟩,⟨C,hC,k,fun y=>(hC' p y).2⟩⟩
  have fP (p : ℝ) : C1Poly (affine A b (Z p)) := by
    have hh := c1poly_bilinear B aP (zP p)
    refine ⟨bP.1.add hh.1,poly_add bP.2.1 hh.2.1,?_⟩
    have e : fderiv ℝ (affine A b (Z p))=fun y=>fderiv ℝ bf y+
        fderiv ℝ (fun y=>B (Af y) (Z p y)) y := by
      funext y
      exact (((bP.1.differentiable_one y).hasFDerivAt).add
        (hh.1.differentiable_one y).hasFDerivAt).fderiv
    rw [e]
    exact poly_add bP.2.2 hh.2.2
  refine ⟨hA.continuous,hb.continuous,hAb,hPaid,hMf,
    fun p=>bC.add (aC.clm_apply (hZ p)),fP,?_⟩
  obtain ⟨DA,hDA,kA,hA'⟩ := aP.2.1
  obtain ⟨DA',hDA',kA',hAd⟩ := aP.2.2
  obtain ⟨DB,hDB,kB,hBd⟩ := bP.2.2
  let N := k+kA+kA'+kB
  let P := DB+DA*C+DA'*C
  have hP : 0≤P := by dsimp [P]; positivity
  refine ⟨N,P,hP,fun p _ y=>?_⟩
  let u := 1+‖y‖
  have hu : 1≤u := le_add_of_nonneg_right (norm_nonneg _)
  have ha (m : ℕ) (hm : m≤N) : u^m≤u^N := pow_le_pow_right₀ hu hm
  have hD := ((bC.differentiable (by norm_num) y).hasFDerivAt.add
    ((aC.differentiable (by norm_num) y).hasFDerivAt.clm_apply
      ((hZ p).differentiable (by norm_num) y).hasFDerivAt)).fderiv
  change fderiv ℝ (affine A b (Z p)) y=_ at hD
  rw [hD]
  let d₁ := (Af y).comp (fderiv ℝ (Z p) y)
  let d₂ := (fderiv ℝ Af y).flip (Z p y)
  change ‖fderiv ℝ bf y+(d₁+d₂)‖≤P*u^N
  have hd₁ : ‖d₁‖≤(DA*u^kA)*(C*u^k) :=
    (opNorm_comp_le _ _).trans
      (mul_le_mul (hA' y) (hC' p y).2 (norm_nonneg _) (by dsimp [u];positivity))
  have hd₂ : ‖d₂‖≤(DA'*u^kA')*(C*u^k) := by
    have h := (fderiv ℝ Af y).flip.le_opNorm (Z p y)
    rw [opNorm_flip] at h
    exact h.trans (mul_le_mul (hAd y) (hC' p y).1 (norm_nonneg _) (by dsimp [u];positivity))
  calc
    _≤‖fderiv ℝ bf y‖+(‖d₁‖+‖d₂‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le d₁ d₂))
    _≤DB*u^kB+((DA*u^kA)*(C*u^k)+(DA'*u^kA')*(C*u^k)) :=
      add_le_add (hBd y) (add_le_add hd₁ hd₂)
    _≤P*u^N := by
      rw [show (DA*u^kA)*(C*u^k)=DA*C*u^(kA+k) by rw [pow_add];ring,
        show (DA'*u^kA')*(C*u^k)=DA'*C*u^(kA'+k) by rw [pow_add];ring]
      have hB₀ := mul_le_mul_of_nonneg_left (ha kB (by dsimp [N];omega)) hDB
      have hA₀ := mul_le_mul_of_nonneg_left (ha (kA+k) (by dsimp [N];omega)) (mul_nonneg hDA hC)
      have hA₁ := mul_le_mul_of_nonneg_left (ha (kA'+k) (by dsimp [N];omega)) (mul_nonneg hDA' hC)
      exact (add_le_add hB₀ (add_le_add hA₀ hA₁)).trans_eq (by dsimp only [P];ring)

end
end ColdStartV13.V0808GainStarAffineAnalytic
#assert_standard_axioms ColdStartV13.V0808GainStarAffineAnalytic.score_fields
#assert_standard_axioms ColdStartV13.V0808GainStarAffineAnalytic.mark
#print axioms ColdStartV13.V0808GainStarAffineAnalytic.mark
