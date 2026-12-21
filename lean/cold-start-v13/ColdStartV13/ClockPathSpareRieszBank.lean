
import ColdStartV13.ClockActualSurvivalRows
import ColdStartV13.ClockPhysicalAxisIntegralPrice

/-! The actual spare derivative and its raw output column are the Riesz data
tested by the same path Hessian. There is one mark slot and precisely one
slot for each input direction of Q, not a trace or an operator-norm bound. -/
namespace ColdStartV13.ClockPathSpareRieszBank
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.V13PosteriorForce
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.VisitSourceSpareScoreProjection
open ColdStartV13.VisitActualSpareInterval ColdStartV13.VisitActualSpareHistoryInterval
open ColdStartV13.VisitActualPriceFrame ColdStartV13.VisitActualPathHessianPrice
open ColdStartV13.VisitPositionHessianRoot ColdStartV13.GaussianHilbertSchmidt
open ColdStartV13.ClockPhysicalAxisIntegralPrice ColdStartV13.ClockActualAxisMeanPrice
open scoped ENNReal NNReal ContDiff InnerProduct
noncomputable section
variable {I : Type} {Y T : Type*} [Fintype I] [Fintype T]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "X" => V I
local notation "N" => Fin (Module.finrank ℝ X)

def scoreForm (ν : Measure X) (c p : ℝ) (y : X) : X →L[ℝ] ℝ :=
  (√(spareVariance c p))⁻¹ • fderiv ℝ (ell ν (absoluteGain c p)) y

def columnForm (ν : Measure X) (c p : ℝ) (y v : X) : X →L[ℝ] ℝ :=
  ((√(spareVariance c p))⁻¹)^2 • fderiv ℝ (fderiv ℝ (ell ν (absoluteGain c p))) y v

theorem scoreForm_apply (ν : Measure X) (c p : ℝ) (y u : X) :
    scoreForm ν c p y u=spareCovector ν c p y u := by
  simp only [scoreForm,spareCovector,smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem columnForm_apply (ν : Measure X) [IsProbabilityMeasure ν]
    {c p : ℝ} (hc0 : 0≤c) (hc1 : c≤1/128) (hp : 10≤p) (y w u : X) :
    columnForm ν c p y w u = normalizedSpareDerivative ν c p u y w := by
  let b := absoluteGain c p
  let m := (√(spareVariance c p))⁻¹
  let f := ell ν b
  have hb : b^2<1 := sub_pos.mp ((show 0<(1:ℝ)/(2*p) by have := hp; positivity).trans_le
    (physical_noise_lower hc0 hc1 hp))
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    ((ell_contDiff ν hb).fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num) y
  let ev := ContinuousLinearMap.apply ℝ ℝ u
  have he := ev.hasFDerivAt.comp y hd.hasFDerivAt
  have hEq : (fun z => spareCovector ν c p z u) = fun z => m • ev (fderiv ℝ f z) := by
    funext z
    simp only [spareCovector, m, f, b,ev,ContinuousLinearMap.apply_apply,smul_eq_mul,
      div_eq_mul_inv,mul_comm]
  have hder : fderiv ℝ (fun z => spareCovector ν c p z u) y =
      m • ev.comp (fderiv ℝ (fderiv ℝ f) y) := by
    rw [hEq]
    exact (he.const_smul m).fderiv
  unfold normalizedSpareDerivative
  rw [hder]
  simp only [columnForm,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,ev,
    ContinuousLinearMap.apply_apply,m,f,b,pow_two,mul_assoc]

def slotForm (ν : Measure X) (c p : ℝ) (y : X) (k : Option N) : X→L[ℝ]ℝ :=
  k.elim (scoreForm ν c p y) (fun i => columnForm ν c p y (stdOrthonormalBasis ℝ X i))

def slotVector (ν : Measure X) (c p : ℝ) (y : X) (k : Option N) : X :=
  (toDual ℝ X).symm (slotForm ν c p y k)

omit [Fintype T] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem path_frame_slot_parseval (ν : Measure X) [IsProbabilityMeasure ν]
    {c p : ℝ} (hc0 : 0≤c) (hc1 : c≤1/128) (hp : 10≤p) (y : X)
    (B : Y→X→L[ℝ]X) (A : Y) :
    (∑ k : Option N, ‖B A (slotVector ν c p y k)‖^2)=
      (∑ i : N, ‖spareCovector ν c p y (adjointFrame B i A)‖^2)+
      ∑ i : N, hsSq (normalizedSpareDerivative ν c p (adjointFrame B i A) y) := by
  classical
  have h (k : Option N) := (adjoint_frame_parseval B A (slotForm ν c p y k)).symm
  change (∑ k : Option N, ‖B A ((toDual ℝ X).symm (slotForm ν c p y k))‖^2)=_
  simp_rw [h]
  rw [Fintype.sum_option,add_comm]
  unfold slotForm
  simp only [Option.elim_some,Option.elim_none,scoreForm_apply,columnForm_apply ν hc0 hc1 hp,hsSq]
  rw [Finset.sum_comm]
  exact add_comm _ _

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem actual_path_slot_energy (ν : Measure X) [IsProbabilityMeasure ν]
    {c p : ℝ} (hc0 : 0≤c) (hc1 : c≤1/128) (hp : 10≤p) (y : X)
    {κ a : ℝ} (hκ : 1≤κ) (ha : 0<a) {U : X→ℝ}
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀ x,U x₀≤U x) (d : T→ℝ) (hd : (∑ i,(d i)^2)<1)
    (x : X) (A' : Y→T→X) (A : Y) :
    let μ := gibbs (scaledPotential U a)
    let B := pathFrame U a d (path_potential_regular hκ ha hd hU hsc hLip x₀ hmode).1 x A'
    let Vb := slotVector ν c p y
    (∑ k, ENNReal.ofReal (smoothHessian μ (pathRadius d) (pathRead x d A' A) (Vb k) (Vb k)))=
      (∑ i : N, ENNReal.ofReal (‖spareCovector ν c p y (adjointFrame B i A)‖^2))+
       ∑ i : N, ENNReal.ofReal (hsSq (normalizedSpareDerivative ν c p (adjointFrame B i A) y)) := by
  classical
  intro μ B Vb
  let W := pathPotential U a d
  let hW := (path_potential_regular hκ ha hd hU hsc hLip x₀ hmode).1
  let y0 := pathRead x d A' A
  have hPSD (z v : X) : 0≤fderiv ℝ (fderiv ℝ W) z v v :=
    ((path_potential_regular hκ ha hd hU hsc hLip x₀ hmode).2.1 z v).1
  have hbank (k) : smoothHessian μ (pathRadius d) y0 (Vb k) (Vb k)=‖B A (Vb k)‖^2 := by
    have h := hessianRoot_inner W hW hPSD y0 (Vb k) (Vb k)
    rw [hessianRoot_adjoint,real_inner_self_eq_norm_sq] at h
    exact h.symm
  change (∑ k, ENNReal.ofReal (smoothHessian μ (pathRadius d) y0 (Vb k) (Vb k)))=_
  simp_rw [hbank]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    path_frame_slot_parseval ν hc0 hc1 hp y B A,
    ENNReal.ofReal_add (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (Finset.sum_nonneg (fun _ _ => hsSq_nonneg _)),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => hsSq_nonneg _)]

theorem fixed_axis_dt_columns {D : Type*} [Fintype D] {U : X→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1) (hsmall : a*r^2≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (S : (X×X)→ℝ→X) (hS : ∀ q,S q 0=q.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S q)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (q.1+(r*t) • S q t)) (Icc 0 s) t)
    (x : X) (Vb : D→X) :
    (∫⁻ w, ∑ k, ENNReal.ofReal (∫ t in (0:ℝ)..s, observationHessian (scaledPotential U a)
      (r*Real.sqrt (1-t^2)) (x+(r*t) • S (x,w) t) (Vb k)) ∂stdGaussian X) ≤
    2*(∑ k, ENNReal.ofReal (smoothHessian (gibbs (scaledPotential U a)) r x (Vb k) (Vb k))) := by
  classical
  have hp := actual_axis_history_bank (ι:=I) (J:=D) (Measure.dirac ()) hk ha hr hr1 hU hsc hLip x₀ hmode
    hs hs1 S hS (fun _ => x) (fun _ k => WithLp.ofLp (Vb k))
  simp only [lintegral_dirac,WithLp.toLp_ofLp] at hp
  let H := fun k => smoothHessian (gibbs (scaledPotential U a)) r x (Vb k) (Vb k)
  let b := (1+a*r^2)/a
  have hb : 0≤b := by dsimp [b]; positivity
  have hfac (k) : ENNReal.ofReal ((1+a*r^2)*H k/a)=ENNReal.ofReal b*ENNReal.ofReal (H k) := by
    rw [←ENNReal.ofReal_mul hb]
    congr 1; dsimp [b]; ring
  change _ ≤ ∑ k,ENNReal.ofReal ((1+a*r^2)*H k/a) at hp
  simp only [hfac,←Finset.mul_sum] at hp
  simp_rw [integrated_actual_axis_eq ha,ENNReal.ofReal_mul (mul_nonneg ha.le hs.le),←Finset.mul_sum]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hp _).trans ?_
  rw [←mul_assoc,←ENNReal.ofReal_mul (mul_nonneg ha.le hs.le)]
  apply mul_le_mul_left
  have hcoef : (a*s)*b=s*(1+a*r^2) := by dsimp [b]; field_simp
  rw [hcoef,←ENNReal.ofReal_ofNat 2]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (1:ℝ)*(1+a*r^2) := mul_le_mul_of_nonneg_right hs1.le (by positivity)
    _ ≤ _ := by linarith

/-- Literal raw-W scalar path, tested on the Riesz score and on every actual
Q column, retaining the standardized physical spare y drawn at precision p. -/
def actualAxisBank (U : X→ℝ) (a r v : ℝ) (S : (X×X)→ℝ→X)
    (x : X) (ν : Measure X) (c p : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ∫⁻ w, ∑ k : Option N, ENNReal.ofReal (∫ τ in (0:ℝ)..v,
    observationHessian (scaledPotential U a) (r*Real.sqrt (1-τ^2))
      (x+(r*τ) • S (x,w) τ) (slotVector ν c p y k)) ∂stdGaussian X ∂physicalMomentumLaw ν c p

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] [BorelSpace Y] in
theorem actual_axis_same_path_pair (K : Kernel Y X) [IsMarkovKernel K] (A : Y)
    {c : ℝ} (hc0 : 0≤c) (hc1 : c≤1/128) (p : ℝ)
    {κ a : ℝ} (hk : 1≤κ) (ha : 0<a) {U : X→ℝ}
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀ x,U x₀≤U x) (d : T→ℝ) (hd : (∑ i,(d i)^2)<1)
    (hsmall : a*(pathRadius d)^2≤1) (x : X) (A' : Y→T→X)
    {v : ℝ} (hv : 0<v) (hv1 : v<1) (S : (X×X)→ℝ→X)
    (hS : ∀ q,S q 0=q.2 ∧ ∀ t∈Icc 0 v, HasDerivWithinAt (S q)
      (-(pathRadius d) • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (pathRadius d*Real.sqrt (1-t^2)) (q.1+(pathRadius d*t) • S q t)) (Icc 0 v) t) :
    let B := pathFrame U a d (path_potential_regular hk ha hd hU hsc hLip x₀ hmode).1 x A'
    actualAxisBank U a (pathRadius d) v S (pathRead x d A' A) (K A) c (max 10 p) ≤
      2*((∑ i : N, directionalMarkPrice K c (adjointFrame B i) p A)+
         (∑ i : N, directionalCurvaturePrice K c (adjointFrame B i) p A)) := by
  classical
  intro B
  let r := pathRadius d
  let pp := max 10 p
  let ν := K A
  let Ω := physicalMomentumLaw ν c pp
  let u := fun i : N => adjointFrame B i A
  let Z := fun (i : N) (y : X) => ENNReal.ofReal (‖spareCovector ν c pp y (u i)‖^2)
  let Q := fun (i : N) (y : X) => ENNReal.ofReal (hsSq (normalizedSpareDerivative ν c pp (u i) y))
  have hp : 10≤pp := le_max_left _ _
  have hb : (absoluteGain c pp)^2<1 := sub_pos.mp
    ((show 0<(1:ℝ)/(2*pp) by have := hp; positivity).trans_le (physical_noise_lower hc0 hc1 hp))
  have hsmooth (i : N) : ContDiff ℝ 1 (fun y : X => spareCovector ν c pp y (u i)) :=
    ((((ell_contDiff ν hb).fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const).div_const _)
  have hZ (i : N) : Measurable (Z i) :=
    ENNReal.measurable_ofReal.comp (((hsmooth i).continuous.norm.pow 2).measurable)
  have hQ (i : N) : Measurable (Q i) := by
    apply Measurable.ennreal_ofReal
    unfold hsSq normalizedSpareDerivative
    simp only [smul_apply,smul_eq_mul]
    apply Finset.measurable_sum
    intro j _
    exact ((continuous_const.mul (((hsmooth i).continuous_fderiv (by norm_num)).clm_apply
      continuous_const)).norm.pow 2).measurable
  have hr : 0<r := Real.sqrt_pos.mpr (sub_pos.mpr hd)
  have hr1 : r≤1 := Real.sqrt_le_one.mpr (by
    have h := Finset.sum_nonneg (fun i (_ : i ∈ (Finset.univ : Finset T)) => sq_nonneg (d i))
    linarith)
  have h (y : X) := fixed_axis_dt_columns hk ha hr hr1 hsmall hU hsc hLip x₀ hmode hv hv1 S hS
    (pathRead x d A' A) (slotVector ν c pp y)
  have hB (y : X) := actual_path_slot_energy (Y:=Y) ν hc0 hc1 hp y hk ha hU hsc hLip x₀ hmode d hd x A' A
  unfold actualAxisBank
  calc
    _ ≤ ∫⁻ y, (2:ℝ≥0∞)*((∑ i,Z i y)+(∑ i,Q i y)) ∂Ω := by
      apply lintegral_mono
      intro y
      exact (h y).trans_eq (congrArg (fun z : ℝ≥0∞ => 2*z) (hB y))
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by norm_num),
        lintegral_add_right _ (Finset.measurable_sum _ (fun i _ => hQ i)),
        lintegral_finsetSum _ (fun i _ => hZ i),lintegral_finsetSum _ (fun i _ => hQ i)]
      rfl

end
end ColdStartV13.ClockPathSpareRieszBank
