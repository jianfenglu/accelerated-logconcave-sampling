import ColdStartV13.VisitCoefficientActualInitialOrigin
import ColdStartV13.VisitInitialEntropyActualAverage

/-! Same-fibre absolute lag/velocity product on the actual retained law.
The surviving physical table term is left explicit. -/
namespace ColdStartV13.VisitInitialEntropyLagPrice
open Set Finset MeasureTheory InformationTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledHstarPrice.Data
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientPhysicalDyadic
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTerminalCharts
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientInitialNativePrice ColdStartV13.VisitCoefficientInitialEndpoint
open ColdStartV13.VisitCoefficientInitialOmega ColdStartV13.VisitCoefficientOmegaResidual
open ColdStartV13.VisitCoefficientOmegaPrice ColdStartV13.VisitCoefficientArrayCurvature
open ColdStartV13.VisitCoefficientInitialBareMotion ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.OuterTableColumns ColdStartV13.VisitLengthDensity ColdStartV13.VisitPrecisionAverage
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientScheduledMaterial
open ColdStartV13.VisitInitialEntropyActualAverage ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientWeightedTable
open scoped ENNReal ContDiff

noncomputable section
variable {d : ℕ}
local notation "X" => V (Fin d)

def absProduct (C : Data d) (t : ℝ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (s : ℝ) (x : X) (p : ℝ) : ℝ≥0∞ :=
  let μ := Λ.condKernel x
  let β := gain p
  let e := full β (retained C.p C.H ζ s)
  ∫⁻ y,ENNReal.ofReal |∑ i : Fin d,
    residual μ β e (bareScore C t x (true,i)) (scoreN C t x (true,i)) y *
      residual μ β e (bareDelta C t x i) (fun _=>0) y| ∂(sourceRetainedJoint μ (VisitCoefficientSourceBochner.axis β e) β).fst

private theorem half_add : ENNReal.ofReal (1/2:ℝ)+ENNReal.ofReal (1/2:ℝ)=1 := by
  rw [←ENNReal.ofReal_add (by norm_num : 0≤(1/2:ℝ)) (by norm_num : 0≤(1/2:ℝ))]
  norm_num

theorem pointwise (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (s : ℝ) (x : X) {p : ℝ} (_hp : 10≤p) :
    absProduct C t Λ ζ s x p ≤ ENNReal.ofReal (1/2:ℝ)*
        scoreEnergy C t Λ ζ s x p + ENNReal.ofReal (1/2:ℝ)*deltaEnergy C t Λ ζ s x p := by
  let μ := Λ.condKernel x
  let β := gain p
  let e := full β (retained C.p C.H ζ s)
  let ρ := (sourceRetainedJoint μ (VisitCoefficientSourceBochner.axis β e) β).fst
  let A := fun (k : Bool×Fin d) y=>residual μ β e (bareScore C t x k) (scoreN C t x k) y
  let B := fun (j : Fin d) y=>residual μ β e (bareDelta C t x j) (fun _=>0) y
  let S := fun y=>∑ k : Bool×Fin d,(A k y)^2
  let D := fun y=>∑ j : Fin d,(B j y)^2
  let h := ENNReal.ofReal (1/2:ℝ)
  have hB (i : Fin d) : Continuous (B i) := by
    have he : B i=VisitCoefficientInitialBareMotion.elem C t x .delta i := by
      funext y
      simp [B,bareDelta,VisitCoefficientMaterialAdjoint.residual,VisitCoefficientLieDivergence.rowAdjoint,
        ClockWeightedDivergence.divergence]
    rw [he]
    exact (VisitCoefficientInitialBareMotion.elem_reg C ht x .delta i 1).continuous
  have hD : Measurable D := (continuous_finsetSum _ (fun j _=>(hB j).pow 2)).measurable
  have hS₀ (y) : 0≤S y := Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have hD₀ (y) : 0≤D y := Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have hA (y) : (∑ i : Fin d,(A (true,i) y)^2)≤S y := by
    dsimp only [S]
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    have h₀ : 0≤(∑ i : Fin d,(A (false,i) y)^2) := Finset.sum_nonneg (fun i _=>sq_nonneg _)
    linarith only [h₀]
  have hpt (y) : |∑ i : Fin d,A (true,i) y*B i y|≤(1/2:ℝ)*S y+(1/2:ℝ)*D y := by
    calc
      _ ≤ ∑ i : Fin d,|A (true,i) y*B i y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d,((A (true,i) y)^2+(B i y)^2)/2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_le]
        constructor <;> nlinarith only [sq_nonneg (A (true,i) y+B i y),
          sq_nonneg (A (true,i) y-B i y)]
      _ = ((∑ i : Fin d,(A (true,i) y)^2)+D y)/2 := by
        rw [←Finset.sum_div,Finset.sum_add_distrib]
      _ ≤ _ := by linarith only [hA y]
  change (∫⁻ y,ENNReal.ofReal |∑ i : Fin d,A (true,i) y*B i y| ∂ρ)≤
    h*(∫⁻ y,ENNReal.ofReal (S y) ∂ρ)+h*(∫⁻ y,ENNReal.ofReal (D y) ∂ρ)
  calc
    _ ≤ ∫⁻ y,ENNReal.ofReal ((1/2:ℝ)*S y+(1/2:ℝ)*D y) ∂ρ :=
      lintegral_mono (fun y=>ENNReal.ofReal_le_ofReal (hpt y))
    _ = _ := by
      have he (y) : ENNReal.ofReal ((1/2:ℝ)*S y+(1/2:ℝ)*D y)=
          h*ENNReal.ofReal (S y)+h*ENNReal.ofReal (D y) := by
        rw [ENNReal.ofReal_add (mul_nonneg (by norm_num : 0≤(1/2:ℝ)) (hS₀ y))
          (mul_nonneg (by norm_num : 0≤(1/2:ℝ)) (hD₀ y)),
          ENNReal.ofReal_mul (by norm_num : 0≤(1/2:ℝ)),ENNReal.ofReal_mul (by norm_num : 0≤(1/2:ℝ))]
      simp_rw [he]
      have hf : h≠⊤ := ENNReal.ofReal_ne_top
      rw [lintegral_add_right _ (g:=fun y=>h*ENNReal.ofReal (D y))
        (measurable_const.mul hD.ennreal_ofReal),lintegral_const_mul' _ _ hf,lintegral_const_mul' _ _ hf]

theorem actual (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H)
    (K₀ : ℝ≥0∞)
    (hzero : ∀ (x : X) (p : ℝ),10≤p→scoreEnergy C t Λ ζ 0 x p≤K₀ ∧ deltaEnergy C t Λ ζ 0 x p≤K₀) :
    actualAvg C step Λ (absProduct C t Λ ζ) ≤ 2*K₀+
      ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C*C.a)*
        bill C step Λ ν Ipos := by
  let K := ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C*C.a)
  apply actual_majorant C step ht u Λ ν hKL Ipos ζ (absProduct C t Λ ζ) K₀ K
  intro s hs x hx p hp
  let W := K*(∫⁻ r in Ioo (0:ℝ) s,
    billRows C t u (Λ.condKernel x) x ζ (clip (1/16) r) p)
  have ha := VisitCoefficientInitialEndpoint.score C ht u Λ x hx ζ hs hp.1.le
  have hb := VisitCoefficientInitialEndpoint.delta C ht u Λ x hx ζ hs hp.1.le
  have h₀ := hzero x p hp.1.le
  have hP : p≤endPoint C.L+6 := by linarith only [hp.2]
  have hA : scoreEnergy C t Λ ζ s x p ≤ 2*K₀+W :=
    ha.trans (add_le_add (mul_le_mul_right h₀.1 2)
      (absorb C hs _ (VisitCoefficientInitialPricePolynomial.score_le C (p:=p) hP) _))
  have hB : deltaEnergy C t Λ ζ s x p ≤ 2*K₀+W :=
    hb.trans (add_le_add (mul_le_mul_right h₀.2 2)
      (absorb C hs _ (VisitCoefficientInitialPricePolynomial.delta_le C) _))
  exact (pointwise C ht Λ ζ s x hp.1.le).trans
    ((add_le_add (mul_le_mul_right hA _) (mul_le_mul_right hB _)).trans_eq (by
      rw [←add_mul,half_add,one_mul]))

theorem manuscript : ∃Amin:ℕ,∀{d:ℕ} (C : Data d) (_hA : Amin≤C.A)
    (_i : Root C.p) (_a : Prefix C.p C.H) (step : ℕ) {t : ℝ} (_ht : t∈Icc (0:ℝ) (1/2))
    (_u : C.ClockChoice) (Λ : Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ]
    (ν : Measure (V (Fin d))) [IsProbabilityMeasure ν]
    (_hKL : klDiv Λ (ν.prod (stdGaussian (V (Fin d))))≠⊤)
    (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H) (M I ξ K : ℝ≥0∞),
    let T:=M+I+ξ*K+ENNReal.ofReal ((base C)⁻¹^2)
    let Δ:=ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C*C.a)*
      bill C step Λ ν Ipos
    actualAvg C step Λ (absProduct C t Λ ζ)≤ENNReal.ofReal C.a*T+Δ := by
  obtain ⟨J,hJ⟩:=VisitCoefficientInitialFitOrigin.zero_origin
  refine ⟨max 6602 (2*(J+3)+1),?_⟩
  intro d C hA i a step t ht u Λ _ ν _ hKL Ipos ζ M I ξ K T Δ
  have hn := VisitCoefficientActualInitialOrigin.native C i a J
    ((le_max_left _ _).trans hA) ((le_max_right _ _).trans hA)
  let K₀ := ENNReal.ofReal ((base C)⁻¹^4)
  exact (actual C step ht u Λ ν hKL Ipos ζ K₀ (hJ C hn i a ht Λ ζ)).trans
    (add_le_add (VisitCoefficientZeroOriginAbsorption.manuscript C M I ξ K) le_rfl)
/-- The bill is the proven scheduled physical table bound, not an independent
quantity. At its literal selected inputs both terms share the same T. -/
theorem selected : ∃Amin:ℕ,∀{d:ℕ} (C : Data d) (_hA : Amin≤C.A)
    (_i : Root C.p) (_a : Prefix C.p C.H) (step : ℕ) {t : ℝ} (_ht : t∈Icc (0:ℝ) (1/2))
    (_u : C.ClockChoice) (Λ : Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ]
    (ν : Measure (V (Fin d))) [IsProbabilityMeasure ν]
    (_hKL : klDiv Λ (ν.prod (stdGaussian (V (Fin d))))≠⊤)
    (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H),
    let T:=C.maximum step Λ+Ipos+ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*excess Λ ν+
      ENNReal.ofReal (Precision.ε₀ C.A C.k)^2
    actualAvg C step Λ (absProduct C t Λ ζ)≤ENNReal.ofReal C.a*
      (1+ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C)*
        pricePolynomial C.q⁻¹)*T := by
  obtain ⟨Amin,hAmin⟩ := manuscript
  refine ⟨Amin,?_⟩
  intro d C hA i a step t ht u Λ _ ν _ hKL Ipos ζ T
  have h := hAmin C hA i a step ht u Λ ν hKL Ipos ζ (C.maximum step Λ) Ipos
    (ENNReal.ofReal (Precision.ξ C.A C.k C.κ)) (excess Λ ν)
  dsimp only at h
  have he := VisitCoefficientInitialFitOrigin.actual_epsilon C
  have ha : 0≤(base C)⁻¹ := by unfold base; positivity
  rw [ENNReal.ofReal_pow ha,←he] at h
  change actualAvg C step Λ (absProduct C t Λ ζ)≤ENNReal.ofReal C.a*T+
    ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C*C.a)*
      (pricePolynomial C.q⁻¹*T) at h
  exact h.trans_eq (by
    rw [ENNReal.ofReal_mul (VisitCoefficientInitialPricePolynomial.poly_nonneg C)]
    ring)

end
end ColdStartV13.VisitInitialEntropyLagPrice
#print axioms ColdStartV13.VisitInitialEntropyLagPrice.pointwise
#print axioms ColdStartV13.VisitInitialEntropyLagPrice.actual
#print axioms ColdStartV13.VisitInitialEntropyLagPrice.manuscript
#print axioms ColdStartV13.VisitInitialEntropyLagPrice.selected
