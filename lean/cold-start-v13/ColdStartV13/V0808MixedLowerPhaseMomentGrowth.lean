import ColdStartV13.HeatTail
import ColdStartV13.SourceGaussianTails
import ColdStartV13.PosteriorMixedJets
import ColdStartV13.StandardAxiomAudit

/-! Growth of actual whitened phase posterior moments needed in the
lower position IBP. This is qualitative polynomial growth at fixed
parameters. It does not assume a uniform spectral or fourth bound. -/
namespace ColdStartV13.V0808MixedLowerPhaseMomentGrowth
open MeasureTheory Filter
open ColdStartV13.HeatEquation (weight normalizer)
open ColdStartV13.HeatTail (exists_ballMass_pos ballMass normalizer_lower_on_window)
open ColdStartV13.SourceGaussianTails (polynomial_absorbed_in_gaussian)
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- All polynomial absolute moment weights of the true Gaussian posterior.
Inside twice the radius of a positive-mass ball, use the radius
bound; outside, split the original Gaussian weight and cancel one
half against a lower bound on the very same normalizer. -/
theorem unit_ratio_of_ball (n : ℕ) {R m D : ℝ} (hR : 0 ≤ R) (hM : 0 < m)
    (hD : 0 < D) (hTail : ∀ r ≥ 0,
      (1+r)^n*Real.exp (-(1/4:ℝ)*r^2)≤D*Real.exp (-((1/4:ℝ)/2)*r^2))
    (μ : Measure E) [IsProbabilityMeasure μ] (hm : m ≤ ballMass μ R) (y : E) :
    Integrable (fun x : E => weight 1 y x * (1+‖x‖)^n) μ ∧
      (∫ x : E,weight 1 y x * (1+‖x‖)^n ∂μ) / normalizer μ 1 y ≤
        ((3+2*R)^n+D/m)*(1+‖y‖)^n := by
  let B := 3+2*R
  have hB : 0<B := by dsimp [B]; linarith only [hR]
  let r := ‖y‖+R
  let c := Real.exp (-(‖y‖+R)^2/(2*(1:ℝ)))
  let L := (1+‖y‖)^n
  have hr : 0≤r := add_nonneg (norm_nonneg _) hR
  have hL : 0≤L := by dsimp [L]; positivity
  have hc : 0<c := Real.exp_pos _
  have hLow : m*c≤normalizer μ 1 y :=
    (mul_le_mul_of_nonneg_right hm hc.le).trans (normalizer_lower_on_window μ zero_lt_one le_rfl hR y)
  have hZ : 0<normalizer μ 1 y := (mul_pos hM hc).trans_le hLow
  have hW (x : E) : 0≤weight 1 y x := (Real.exp_pos _).le
  have hWi : Integrable (weight 1 y) μ :=
    (integrable_const (1:ℝ)).mono' (by unfold weight; fun_prop)
      (ae_of_all _ (fun x => by
        rw [Real.norm_of_nonneg (hW x)]
        unfold weight
        apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have hPoint (x : E) : weight 1 y x * (1+‖x‖)^n ≤
      L*(weight 1 y x * B^n + D*c) := by
    let d := ‖x-y‖
    have hd : 0≤d := norm_nonneg _
    have hx : ‖x‖≤d+‖y‖ := by
      simpa only [d,sub_add_cancel] using norm_add_le (x-y) y
    by_cases hn : d≤2*r
    · have hb : 1+‖x‖≤B*(1+‖y‖) := by
        dsimp [B,r] at hn ⊢
        nlinarith only [hR,norm_nonneg y,hx,hn,mul_nonneg hR (norm_nonneg y)]
      calc
        _≤weight 1 y x * (B*(1+‖y‖))^n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb n) (hW x)
        _=L*(weight 1 y x * B^n) := by rw [mul_pow]; dsimp [L]; ring
        _≤_ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hD.le hc.le)) hL
    · have hb : 1+‖x‖≤(1+‖y‖)*(1+d) := by nlinarith only [hx,mul_nonneg (norm_nonneg y) hd]
      have hDom : (1+d)^n*Real.exp (-(1/4:ℝ)*d^2)≤D :=
        (hTail d hd).trans (mul_le_of_le_one_right hD.le
          (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg d])))
      have hFar : Real.exp (-(1/4:ℝ)*d^2)≤c := by
        apply Real.exp_le_exp.mpr
        have hh : (2*r)^2 ≤ d^2 := pow_le_pow_left₀ (by positivity) (le_of_not_ge hn) 2
        change -(1/4:ℝ)*d^2 ≤ -r^2/(2*(1:ℝ))
        nlinarith only [hh,sq_nonneg r]
      have hSplit : weight 1 y x = Real.exp (-(1/4:ℝ)*d^2)*Real.exp (-(1/4:ℝ)*d^2) := by
        unfold weight
        rw [← Real.exp_add]
        congr 1
        dsimp [d]
        ring
      calc
        _≤weight 1 y x * ((1+‖y‖)*(1+d))^n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb n) (hW x)
        _=L*((1+d)^n*Real.exp (-(1/4:ℝ)*d^2))*Real.exp (-(1/4:ℝ)*d^2) := by
          rw [hSplit,mul_pow]
          dsimp [L]
          ring
        _≤L*(D*c) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hDom hFar (Real.exp_nonneg _) hD.le) hL
        _≤_ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (mul_nonneg (hW x) (pow_nonneg hB.le _))) hL
  have hDom := ((hWi.mul_const (B^n)).add (integrable_const (D*c))).const_mul L
  have hI : Integrable (fun x : E=>weight 1 y x * (1+‖x‖)^n) μ :=
    hDom.mono' (by unfold weight; fun_prop) (ae_of_all _ (fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (hW x) (by positivity))]
      exact hPoint x))
  refine ⟨hI, (div_le_iff₀ hZ).mpr ?_⟩
  have h := integral_mono hI hDom hPoint
  have hCst : Integrable (fun _ : E=>D*c) μ := integrable_const _
  rw [integral_const_mul,integral_add' (hWi.mul_const (B^n)) hCst,
    integral_mul_const,integral_const,probReal_univ,one_smul] at h
  change (∫ x,weight 1 y x*(1+‖x‖)^n ∂μ) ≤ L*(normalizer μ 1 y*B^n+D*c) at h
  have hDC : D*c≤D/m * normalizer μ 1 y := by
    have h' := mul_le_mul_of_nonneg_left hLow (div_nonneg hD.le hM.le)
    calc
      D*c = D / m * (m * c) := by field_simp [hM.ne']
      _≤_ := h'
  have hAdd : normalizer μ 1 y*B^n+D*c ≤
      normalizer μ 1 y*B^n+D/m*normalizer μ 1 y :=
    add_le_add (le_refl (normalizer μ 1 y*B^n)) hDC
  calc
    _≤L*(normalizer μ 1 y*B^n+D*c) := h
    _≤L*(normalizer μ 1 y*B^n+D/m*normalizer μ 1 y) :=
      mul_le_mul_of_nonneg_left hAdd hL
    _=_ := by dsimp [L]; ring

/-- One constant for an entire family with the same positive-mass
ball. No compactness selection of unrelated conditional constants. -/
theorem unit_ratio_uniform {ι : Type*} (μ : ι→Measure E)
    (hProb : ∀ i,IsProbabilityMeasure (μ i)) (n : ℕ)
    {R m : ℝ} (hR : 0≤R) (hm : 0<m) (hBall : ∀ i,m≤ballMass (μ i) R) :
    ∃ C > (0:ℝ),∀ i y,
      Integrable (fun x : E=>weight 1 y x*(1+‖x‖)^n) (μ i) ∧
      (∫ x : E,weight 1 y x*(1+‖x‖)^n ∂μ i)/normalizer (μ i) 1 y ≤ C*(1+‖y‖)^n := by
  obtain ⟨D,hD,hTail⟩ := polynomial_absorbed_in_gaussian (c:=1/4) (by norm_num) n
  refine ⟨(3+2*R)^n+D/m,by positivity,fun i y=>?_⟩
  let : IsProbabilityMeasure (μ i) := hProb i
  exact unit_ratio_of_ball n hR hm hD hTail (μ i) (hBall i) y

theorem unit_ratio (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    ∃ C > (0:ℝ),∀ y : E,
      Integrable (fun x : E=>weight 1 y x*(1+‖x‖)^n) μ ∧
      (∫ x : E,weight 1 y x*(1+‖x‖)^n ∂μ)/normalizer μ 1 y ≤ C*(1+‖y‖)^n := by
  obtain ⟨R,hR,hm⟩ := exists_ballMass_pos μ
  obtain ⟨C,hC,hU⟩ := unit_ratio_uniform (fun _ : Unit=>μ)
    (fun _=>inferInstance) n hR hm (fun _=>le_rfl)
  exact ⟨C,hC,hU ()⟩

open ColdStartV13.PosteriorMixedJets (Observable expect MomentExpr dirObservable)
open ColdStartV13.HeatEquation (density)
open ColdStartV13.RelativeDeBruijn (directional)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem expect_ratio (μ : Measure E) [IsProbabilityMeasure μ] (B : Observable E) (y : E) :
    expect μ 1 y B = (∫ x : E,weight 1 y x * B x ∂μ)/normalizer μ 1 y := by
  unfold expect GaussianConvolution.posterior
  rw [integral_tilted,← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    simp only [smul_eq_mul,one_pow]
    change weight 1 y x / normalizer μ 1 y * B x =
      weight 1 y x * B x / normalizer μ 1 y
    ring)

def Growth (f : E→ℝ) : Prop :=
  ∃ C : ℝ,0≤C ∧ ∃ n : ℕ,∀ y, |f y|≤C*(1+‖y‖)^n

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem expect_bound_of_ratio (μ : Measure E) [IsProbabilityMeasure μ] (B : Observable E)
    (y : E) {C : ℝ}
    (hi : Integrable (fun x : E=>weight 1 y x*(1+‖x‖)^B.exponent) μ)
    (hb : (∫ x : E,weight 1 y x*(1+‖x‖)^B.exponent ∂μ)/normalizer μ 1 y ≤
      C*(1+‖y‖)^B.exponent) :
    |expect μ 1 y B| ≤ (B.bound*C)*(1+‖y‖)^B.exponent := by
  have hZ : 0<normalizer μ 1 y := by
    obtain ⟨R,hR,hR₀⟩ := exists_ballMass_pos μ
    exact (mul_pos hR₀ (Real.exp_pos _)).trans_le
      (normalizer_lower_on_window μ zero_lt_one le_rfl hR y)
  have hw (x : E) : 0≤weight 1 y x := Real.exp_nonneg _
  have hBound (x : E) : ‖weight 1 y x*B x‖ ≤ B.bound*(weight 1 y x*(1+‖x‖)^B.exponent) := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw x)]
    exact (mul_le_mul_of_nonneg_left (B.growth x) (hw x)).trans_eq (by ring)
  have hWm : Measurable (weight 1 y) := by unfold weight; fun_prop
  have hI : Integrable (fun x : E=>weight 1 y x * B x) μ :=
    (hi.const_mul B.bound).mono' (hWm.mul B.measurable).aestronglyMeasurable (ae_of_all _ hBound)
  have hN := (norm_integral_le_integral_norm (fun x => weight 1 y x * B x) (μ:=μ)).trans
    (integral_mono hI.norm (hi.const_mul B.bound) hBound)
  rw [integral_const_mul] at hN
  rw [expect_ratio,abs_div,abs_of_pos hZ]
  change |∫ x,weight 1 y x * B x ∂μ| / normalizer μ 1 y ≤ _
  rw [← Real.norm_eq_abs]
  refine (div_le_div_of_nonneg_right hN hZ.le).trans ?_
  rw [mul_div_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb B.nonneg

theorem expect_growth (μ : Measure E) [IsProbabilityMeasure μ] (B : Observable E) :
    Growth (fun y=>expect μ 1 y B) := by
  obtain ⟨C,hC,h⟩ := unit_ratio μ B.exponent
  exact ⟨B.bound*C,mul_nonneg B.nonneg hC.le,B.exponent,fun y=>
    expect_bound_of_ratio μ B y (h y).1 (h y).2⟩

theorem expect_growth_uniform {ι : Type*} (μ : ι→Measure E)
    (hProb : ∀ i,IsProbabilityMeasure (μ i)) (B : Observable E)
    {R m : ℝ} (hR : 0≤R) (hm : 0<m) (hBall : ∀ i,m≤ballMass (μ i) R) :
    ∃ C : ℝ,0≤C ∧ ∀ i y, |expect (μ i) 1 y B|≤C*(1+‖y‖)^B.exponent := by
  obtain ⟨C,hC,h⟩ := unit_ratio_uniform μ hProb B.exponent hR hm hBall
  refine ⟨B.bound*C,mul_nonneg B.nonneg hC.le,fun i y=>?_⟩
  let : IsProbabilityMeasure (μ i) := hProb i
  exact expect_bound_of_ratio (μ i) B y (h i y).1 (h i y).2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem growth_add {f g : E→ℝ} (hf : Growth f) (hg : Growth g) :
    Growth (fun y=>f y+g y) := by
  obtain ⟨A,hA,n,hn⟩ := hf
  obtain ⟨B,hB,m,hm⟩ := hg
  refine ⟨A+B,add_nonneg hA hB,max n m,fun y=>?_⟩
  have h₁ : 1≤1+‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hn' : (1+‖y‖)^n≤(1+‖y‖)^max n m := pow_le_pow_right₀ h₁ (le_max_left _ _)
  have hm' : (1+‖y‖)^m≤(1+‖y‖)^max n m := pow_le_pow_right₀ h₁ (le_max_right _ _)
  exact (abs_add_le _ _).trans ((add_le_add
    ((hn y).trans (mul_le_mul_of_nonneg_left hn' hA))
    ((hm y).trans (mul_le_mul_of_nonneg_left hm' hB))).trans_eq (by ring))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem growth_sub {f g : E→ℝ} (hf : Growth f) (hg : Growth g) :
    Growth (fun y=>f y-g y) := by
  obtain ⟨B,hB,n,hn⟩ := hg
  have hN : Growth (fun y=>-g y) := ⟨B,hB,n,(fun y=>by simpa only [abs_neg] using hn y)⟩
  simpa only [sub_eq_add_neg] using growth_add hf hN

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem growth_mul {f g : E→ℝ} (hf : Growth f) (hg : Growth g) :
    Growth (fun y=>f y*g y) := by
  obtain ⟨A,hA,n,hn⟩ := hf
  obtain ⟨B,hB,m,hm⟩ := hg
  refine ⟨A*B,mul_nonneg hA hB,n+m,fun y=>?_⟩
  rw [abs_mul,pow_add]
  exact (mul_le_mul (hn y) (hm y) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem expression_growth (μ : Measure E) [IsProbabilityMeasure μ] (M : MomentExpr E) :
    Growth (fun y=>M.eval μ 1 y) := by
  induction M with
  | moment B => exact expect_growth μ B
  | add A B hA hB => exact growth_add hA hB
  | sub A B hA hB => exact growth_sub hA hB
  | mul A B hA hB => exact growth_mul hA hB

def UniformGrowth {ι : Type*} (f : ι→E→ℝ) : Prop :=
  ∃ C : ℝ,0≤C ∧ ∃ n : ℕ,∀ i y, |f i y|≤C*(1+‖y‖)^n

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem uniform_add {ι : Type*} {f g : ι→E→ℝ} (hf : UniformGrowth f) (hg : UniformGrowth g) :
    UniformGrowth (fun i y=>f i y+g i y) := by
  obtain ⟨A,hA,n,hn⟩ := hf
  obtain ⟨B,hB,m,hm⟩ := hg
  refine ⟨A+B,add_nonneg hA hB,max n m,fun i y=>?_⟩
  have h₁ : 1≤1+‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hn' : (1+‖y‖)^n≤(1+‖y‖)^max n m := pow_le_pow_right₀ h₁ (le_max_left _ _)
  have hm' : (1+‖y‖)^m≤(1+‖y‖)^max n m := pow_le_pow_right₀ h₁ (le_max_right _ _)
  exact (abs_add_le _ _).trans ((add_le_add
    ((hn i y).trans (mul_le_mul_of_nonneg_left hn' hA))
    ((hm i y).trans (mul_le_mul_of_nonneg_left hm' hB))).trans_eq (by ring))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem uniform_sub {ι : Type*} {f g : ι→E→ℝ} (hf : UniformGrowth f) (hg : UniformGrowth g) :
    UniformGrowth (fun i y=>f i y-g i y) := by
  obtain ⟨B,hB,n,hn⟩ := hg
  have hN : UniformGrowth (fun i y=>-g i y) := ⟨B,hB,n,(fun i y=>by simpa only [abs_neg] using hn i y)⟩
  simpa only [sub_eq_add_neg] using uniform_add hf hN

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem uniform_mul {ι : Type*} {f g : ι→E→ℝ} (hf : UniformGrowth f) (hg : UniformGrowth g) :
    UniformGrowth (fun i y=>f i y*g i y) := by
  obtain ⟨A,hA,n,hn⟩ := hf
  obtain ⟨B,hB,m,hm⟩ := hg
  refine ⟨A*B,mul_nonneg hA hB,n+m,fun i y=>?_⟩
  rw [abs_mul,pow_add]
  exact (mul_le_mul (hn i y) (hm i y) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem expression_growth_uniform {ι : Type*} (μ : ι→Measure E)
    (hProb : ∀ i,IsProbabilityMeasure (μ i)) (M : MomentExpr E)
    {R m : ℝ} (hR : 0≤R) (hm : 0<m) (hBall : ∀ i,m≤ballMass (μ i) R) :
    UniformGrowth (fun i y=>M.eval (μ i) 1 y) := by
  induction M with
  | moment B =>
    obtain ⟨C,hC,h⟩ := expect_growth_uniform μ hProb B hR hm hBall
    exact ⟨C,hC,B.exponent,h⟩
  | add A B hA hB => exact uniform_add hA hB
  | sub A B hA hB => exact uniform_sub hA hB
  | mul A B hA hB => exact uniform_mul hA hB

/-- Exact first directional log-density derivative, one true posterior,
used twice more through the existing mixed-moment recursion. -/
theorem score_read (μ : Measure E) [IsProbabilityMeasure μ] (e y : E) :
    directional (fun z=>Real.log (density μ 1 z)) e y =
      expect μ 1 y (dirObservable 1 e)-inner ℝ y e := by
  let B := dirObservable (1:ℝ) e
  have hEq : HeatSpatialJets.spatialMoment μ 1 (Observable.one (E:=E))=normalizer μ 1 := by
    funext z
    simp only [HeatSpatialJets.spatialMoment,Observable.one,normalizer,mul_one]
  have hDer := HeatSpatialJets.spatialMoment_fderiv_apply μ (zero_lt_one : (0:ℝ)<1)
    (Observable.one (E:=E)) y e
  rw [hEq] at hDer
  have hMom : HeatSpatialJets.spatialMoment μ 1 (Observable.one.mul B) y =
      ∫ z : E,weight 1 y z*B z ∂μ := by
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by change weight 1 y z*(1*B z)=_; rw [one_mul])
  change fderiv ℝ (normalizer μ 1) y e =
      (HeatSpatialJets.spatialMoment μ 1 (Observable.one.mul B) y -
        inner ℝ y e * normalizer μ 1 y)/1 at hDer
  rw [hMom,div_one] at hDer
  have hC := HeatSpatialJets.gaussian_density_contDiff_nat μ (zero_lt_one : (0:ℝ)<1) 1
  have hF := (HeatEquation.gaussian_density_contDiff_pos μ (zero_lt_one : (0:ℝ)<1)).2 y
  have hZ : 0<normalizer μ 1 y := by
    obtain ⟨R,hR,hR₀⟩ := exists_ballMass_pos μ
    exact (mul_pos hR₀ (Real.exp_pos _)).trans_le
      (normalizer_lower_on_window μ zero_lt_one le_rfl hR y)
  have hPref : 0<HeatEquation.prefactor E 1 := by unfold HeatEquation.prefactor; positivity
  have hD : Differentiable ℝ (normalizer μ 1) := by
    rw [←hEq]
    exact (HeatSpatialJets.spatialMoment_contDiff_nat μ (zero_lt_one : (0:ℝ)<1)
      1 Observable.one).differentiable_one
  have hDensityEq : density μ 1 =
      fun z : E=>HeatEquation.prefactor E 1 * normalizer μ 1 z := rfl
  have hDensityDeriv : fderiv ℝ (density μ 1) y e =
      HeatEquation.prefactor E 1 * fderiv ℝ (normalizer μ 1) y e := by
    rw [hDensityEq,((hD y).hasFDerivAt.const_mul (HeatEquation.prefactor E 1)).fderiv,
      smul_apply,smul_eq_mul]
  change fderiv ℝ (fun z=>Real.log (density μ 1 z)) y e = expect μ 1 y B-inner ℝ y e
  rw [((hC.differentiable_one y).hasFDerivAt.log hF.ne').fderiv,smul_apply,smul_eq_mul,
    congrFun hDensityEq y,hDensityDeriv]
  calc
    _ = (HeatEquation.prefactor E 1 * fderiv ℝ (normalizer μ 1) y e) /
        (HeatEquation.prefactor E 1 * normalizer μ 1 y) := by
      rw [div_eq_mul_inv,mul_comm]
    _ = fderiv ℝ (normalizer μ 1) y e / normalizer μ 1 y :=
      mul_div_mul_left _ _ hPref.ne'
    _ = _ := by rw [expect_ratio,hDer,sub_div,mul_div_cancel_right₀ _ hZ.ne']

end
end ColdStartV13.V0808MixedLowerPhaseMomentGrowth
#assert_standard_axioms ColdStartV13.V0808MixedLowerPhaseMomentGrowth.unit_ratio
#print axioms ColdStartV13.V0808MixedLowerPhaseMomentGrowth.unit_ratio
#assert_standard_axioms ColdStartV13.V0808MixedLowerPhaseMomentGrowth.expression_growth
#assert_standard_axioms ColdStartV13.V0808MixedLowerPhaseMomentGrowth.score_read
#assert_standard_axioms ColdStartV13.V0808MixedLowerPhaseMomentGrowth.unit_ratio_uniform
#assert_standard_axioms ColdStartV13.V0808MixedLowerPhaseMomentGrowth.expect_growth_uniform
#assert_standard_axioms ColdStartV13.V0808MixedLowerPhaseMomentGrowth.expression_growth_uniform
