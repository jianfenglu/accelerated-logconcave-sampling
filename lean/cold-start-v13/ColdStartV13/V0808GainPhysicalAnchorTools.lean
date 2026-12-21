import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainRetainedRawCore
import ColdStartV13.V0808GainStarZeroAnchor
import ColdStartV13.VisitNativeLogJacobianTraceBound
import ColdStartV13.VisitHardPolynomialInputs

/-! Shared retained-mark calculus and coordinate IBP for the literal root
and half-clock star anchors. The endpoint consumers are not imported. -/
namespace ColdStartV13.V0808GainStarTimeAnchor
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (atom peek peek_atom)
open ColdStartV13.VisitSparePhysical (precisionGain basis basis_adjoint)
open ColdStartV13.V0808ClosedNativeChart (slice root)
open ColdStartV13.VisitFullArrayChart (replaceRow)
open ColdStartV13.VisitChartContinuity (obs det_inverse logdet_diff)
open ColdStartV13.VisitChartDivergence (logdet)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_contDiff stdDensity_pos)
open ColdStartV13.VisitAmbientGainPDE (mid)
open ColdStartV13.VisitGainNativeSpare (momentum)
open ColdStartV13.VisitStackAuxiliaryRetainKeep (read_keep)
open ColdStartV13.VisitSubarrayCoordinates (keep)
open ColdStartV13.V0808GainStarPaddedRetained (tuple ports port_support)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size slot not_spare)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.V0808UniformGainColumn (scaledReduction)
open ColdStartV13.V0808GainStarZeroRootRead (zeroScale markFun)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.V0808GainEndpointStarMaterial (StarMaterial)
open ColdStartV13.V0808GainLiteralRootBook (RootMaterial)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length length_pos baseLaw)
open ColdStartV13.ComparisonMomentStep (beforeNoiseLaw beforeNoiseLaw_probability)
open ColdStartV13.ComparisonPhysicalDraws (frozenImpulse frozenImpulse_lipschitz)
open ColdStartV13.GaussianConvolution (smoothedPotential)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitLengthDensity (law lo hi density law_eq_density density_measurable)
open ColdStartV13.VisitHardPolynomialInputs (C1Poly c1poly_linear poly_linear poly_add poly_bilinear)
open ColdStartV13.V0808GainStarZeroAnchor (poly_pre)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitGainNativeSpare (read_atom)
open ColdStartV13.VisitActualAngularMixed (Z)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.V0808ClosedScheduledMean (b alpha)
open ColdStartV13.V0808TimeSampledLiteralRate (coeff)
open ColdStartV13.V0808ClosedNativeProduct (output positionDir spareDir)
open ColdStartV13.V0808ClosedNativeReference (logRef)
open ColdStartV13.V0808OldPositionFisher (prior)
open ColdStartV13.V0808OldBracketL1 (likelihood)
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitNativePairAdjoints (dir Poly)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped RealInnerProductSpace BigOperators
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (n+1) d
local notation "S" => State d (n+1)
local notation "sp" => Fin.last n
local notation "t" => (1/2:ℝ)

def spatial {m : ℕ} (L : State d m→ℝ) (y : State d m) : X :=
  (toDual ℝ X).symm ((fderiv ℝ L y).comp (inl ℝ X (ArraySpace m d)))

theorem spare_scalar (hn : 0<n) {s q : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hq : 10≤q) :
    let β := precisionGain q
    let r := Real.sqrt (β^2-s^2)
    let α := alpha (coeff n s) q
    α*r=1 ∧ α*b (coeff n s) q sp=β⁻¹ := by
  intro β r α
  have hMass : ∑i,(coeff n s i)^2=s^2 := by
    let j : Fin n := ⟨0,hn⟩
    rw [Finset.sum_eq_single j]
    · simp [coeff,j]
    · intro i _ hne
      have hv : i.val≠0 := fun hh=>hne (Fin.ext hh)
      simp [coeff,hv]
    · simp
  have hr : 0<r := by
    apply Real.sqrt_pos.mpr
    have hβ : 10/11≤β^2 := (precisionGain_bounds hq).2.1
    nlinarith only [hs.1,hs.2,hβ,mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  have hα : α=r⁻¹ := by unfold α alpha r; rw [hMass]
  have hb := (V0808GainStarPaddedRetained.padded_coefficients hn (q:=q) hs).2.1
  change b (coeff n s) q sp=r/β at hb
  have h := inv_mul_cancel₀ hr.ne'
  refine ⟨?_,by rw [hα,hb,←mul_div_assoc,h,one_div]⟩
  rw [hα]
  exact h


/-- Cross-ambient same-law IBP. The signed test built by coordinate IBP
is identical on the common retained bank. No cross-ambient density
identity or score identity is assumed. -/
theorem cross_pair {S₁ S₂ K I : Type*} [Fintype I]
    [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    [MeasurableSpace S₁] [BorelSpace S₁]
    [NormedAddCommGroup S₂] [NormedSpace ℝ S₂] [FiniteDimensional ℝ S₂]
    [MeasurableSpace S₂] [BorelSpace S₂]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [MeasurableSpace K] [BorelSpace K]
    (m₁ : Measure S₁) (m₂ : Measure S₂) [m₁.IsAddHaarMeasure] [m₂.IsAddHaarMeasure]
    (p₁ r₁ : S₁→ℝ) (p₂ r₂ : S₂→ℝ) (v₁ : I→S₁) (v₂ : I→S₂)
    (Q₁ : S₁→L[ℝ]K) (Q₂ : S₂→L[ℝ]K) (N R : I→K→ℝ)
    (hp₁ : ContDiff ℝ 2 p₁) (hP₁ : ∀x,0<p₁ x)
    (hp₂ : ContDiff ℝ 2 p₂) (hP₂ : ∀x,0<p₂ x)
    (hr₁ : Differentiable ℝ r₁) (hR₁ : ∀x,0<r₁ x)
    (hr₂ : Differentiable ℝ r₂) (hR₂ : ∀x,0<r₂ x)
    (hN : ∀i,ContDiff ℝ 1 (N i)) (hR : ∀i,Continuous (R i))
    (hRQ₁ : ∀ i x,dir (Real.log ∘ r₁) (v₁ i) x=R i (Q₁ x))
    (hRQ₂ : ∀ i x,dir (Real.log ∘ r₂) (v₂ i) x=R i (Q₂ x))
    (hv : ∀ i,Q₁ (v₁ i)=Q₂ (v₂ i))
    (hM₁ : HasMoment (densityLaw m₁ p₁)) (hM₂ : HasMoment (densityLaw m₂ p₂))
    (hMap : (densityLaw m₁ p₁).map Q₁=(densityLaw m₂ p₂).map Q₂)
    (hLog₁ : ∀i,Poly (dir (Real.log ∘ p₁) (v₁ i)))
    (hLog₂ : ∀i,Poly (dir (Real.log ∘ p₂) (v₂ i)))
    (hNP₁ : ∀i,Poly (N i ∘ Q₁)) (hNP₂ : ∀i,Poly (N i ∘ Q₂))
    (hDN₁ : ∀i,Poly ((dir (N i) (Q₁ (v₁ i))) ∘ Q₁))
    (hDN₂ : ∀i,Poly ((dir (N i) (Q₂ (v₂ i))) ∘ Q₂))
    (hRP₁ : ∀i,Poly (R i ∘ Q₁)) (hRP₂ : ∀i,Poly (R i ∘ Q₂)) :
    let F₁ := fun x=>Real.log (p₁ x/r₁ x)
    let F₂ := fun x=>Real.log (p₂ x/r₂ x)
    (∫ x,∑ i,dir F₁ (v₁ i) x*N i (Q₁ x) ∂densityLaw m₁ p₁)=
      ∫ x,∑ i,dir F₂ (v₂ i) x*N i (Q₂ x) ∂densityLaw m₂ p₂ := by
  intro F₁ F₂
  let : IsFiniteMeasure (densityLaw m₁ p₁) := VisitNativeObservedMoment.finite_of_moment hM₁
  let : IsFiniteMeasure (densityLaw m₂ p₂) := VisitNativeObservedMoment.finite_of_moment hM₂
  let U (i : I) := V0808GainStarAnchorIBP.coordinate m₁ p₁ r₁ (v₁ i) Q₁ (N i) (R i) hp₁ hP₁
    hr₁ hR₁ (hN i) (hR i) (hRQ₁ i) hM₁ (hLog₁ i) (hNP₁ i) (hDN₁ i) (hRP₁ i)
  let V (i : I) := V0808GainStarAnchorIBP.coordinate m₂ p₂ r₂ (v₂ i) Q₂ (N i) (R i) hp₂ hP₂
    hr₂ hR₂ (hN i) (hR i) (hRQ₂ i) hM₂ (hLog₂ i) (hNP₂ i) (hDN₂ i) (hRP₂ i)
  rw [integral_finsetSum _ (fun i _=>(U i).1),integral_finsetSum _ (fun i _=>(V i).1)]
  apply Finset.sum_congr rfl
  intro i _
  rw [(U i).2,(V i).2,hMap,hv i]


/-- Actual padded log-density's first polynomial jet is inherited from
the literal raw score plus the chosen chart's log-Jacobian. -/
theorem log_obs_poly (f : S→ℝ) (hf : ContDiff ℝ 2 f) (hfp : ∀x,0<f x)
    (hF : VisitHardPolynomialInputs.Poly (fderiv ℝ (Real.log ∘ f)))
    (e : S≃S) (hE : ContDiff ℝ 3 e) (hI : ContDiff ℝ 3 e.symm)
    (hEP : Priced e) (hIP : Priced e.symm) :
    VisitHardPolynomialInputs.Poly (fderiv ℝ (Real.log ∘ obs e f)) := by
  obtain ⟨Le,_,hEprice⟩ := hEP
  obtain ⟨Li,Mi,hIprice⟩ := hIP
  let g := Real.log ∘ f
  let J := logdet e.symm
  have hg := (hf.log (fun x=>(hfp x).ne')).differentiable (by norm_num)
  have hJ := logdet_diff (hI.of_le (by norm_num)) (hE.differentiable (by norm_num))
  have hEq : Real.log ∘ obs e f=J+(g ∘ e.symm) := by
    funext x
    have hz := (det_inverse (hI.differentiable (by norm_num)) (hE.differentiable (by norm_num)) x).1
    change Real.log (|(fderiv ℝ e.symm x).det| * f (e.symm x)) = _
    exact Real.log_mul (abs_ne_zero.mpr hz) (hfp (e.symm x)).ne'
  have hD : fderiv ℝ (Real.log ∘ obs e f)=fun x=>
      fderiv ℝ J x+(fderiv ℝ g (e.symm x)).comp (fderiv ℝ e.symm x) := by
    funext x
    rw [hEq]
    exact ((hJ x).hasFDerivAt.add
      ((hg (e.symm x)).hasFDerivAt.comp x (hIprice.diff x).hasFDerivAt)).fderiv
  have hJi : VisitHardPolynomialInputs.Poly (fderiv ℝ J) := by
    let B : ℝ := (Module.finrank ℝ X+Module.finrank ℝ A:ℝ)*(Le:ℝ)*(Mi:ℝ)
    refine ⟨B,by dsimp [B]; positivity,0,fun x=>?_⟩
    have hi : ‖fderiv ℝ (fderiv ℝ e.symm) x‖≤(Mi:ℝ) :=
      norm_fderiv_le_of_lipschitz ℝ hIprice.dlip
    have he : ‖fderiv ℝ e (e.symm x)‖≤(Le:ℝ) := norm_fderiv_le_of_lipschitz ℝ hEprice.lip
    simpa only [pow_zero,mul_one,Equiv.symm_symm] using
      (VisitNativeLogJacobianTraceBound.native_logdet_derivative_bound e.symm
        (hI.of_le (by norm_num)) (hE.differentiable (by norm_num)) x).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) hi
          ((fderiv ℝ (fderiv ℝ e.symm) x).opNorm_nonneg) (by positivity))
  have hIc : VisitHardPolynomialInputs.Poly (fderiv ℝ e.symm) := by
    exact ⟨Li,Li.coe_nonneg,0,fun x=>by
      simpa only [pow_zero,mul_one] using (norm_fderiv_le_of_lipschitz ℝ hIprice.lip (x₀:=x))⟩
  rw [hD]
  exact poly_add hJi (poly_bilinear (compL ℝ S S ℝ) (poly_pre hF hIprice.lip) hIc)

section KeptTest
variable {m : ℕ}
local notation "Y" => State d m
local notation "K" => (X×X)×X

theorem adjoint_two (a z : Fin m) (hne : a≠z) (c : Fin m→ℝ)
    (hc : ∀i,i≠a→i≠z→c i=0) (y : Y) :
    (lift c).adjoint y.2=c a • peek a y+c z • peek z y := by
  let I := ports a z hne
  rw [read_keep I c (port_support a z hne c hc),comp_apply]
  ext i
  simp only [adjoint_apply_coord,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Fin.sum_univ_two]
  rfl

def keptMark (k : Joint X→ℝ) (e : X×X≃X×X) (b₁ b₂ : ℝ) (x : K) : X :=
  gradient (fun u=>mid k ((e.symm x.1).1,u)) (b₁ • (e.symm x.1).2+b₂ • x.2)

theorem mark_eq (a z : Fin m) (hne : a≠z) (c : Fin m→ℝ)
    (hc : ∀i,i≠a→i≠z→c i=0) (k : Joint X→ℝ)
    (e₀ : X×X≃X×X) (e : Y≃Y)
    (hE : ∀x,((e x).1,peek a (e x))=e₀ (x.1,peek a x))
    (hS : ∀x,peek z (e x)=peek z x) (y : Y) :
    Z k c e y=keptMark k e₀ (c a) (c z) (tuple a z y) := by
  have h := congrArg e₀.symm (hE (e.symm y))
  rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply] at h
  have h₁ : (e₀.symm (y.1,peek a y)).1 = (e.symm y).1 := congrArg Prod.fst h
  have h₂ : (e₀.symm (y.1,peek a y)).2 = peek a (e.symm y) := congrArg Prod.snd h
  have h₃ := hS (e.symm y)
  rw [Equiv.apply_symm_apply] at h₃
  change gradient (fun v=>mid k ((e.symm y).1,v)) ((lift c).adjoint (e.symm y).2)=
    gradient (fun v=>mid k ((e₀.symm (y.1,peek a y)).1,v))
      (c a • (e₀.symm (y.1,peek a y)).2+c z • peek z y)
  rw [adjoint_two a z hne c hc,←h₁,←h₂,←h₃]

theorem expand (L : Y→ℝ) (g : Y→X) (y : Y) :
    ⟪spatial L y,g y⟫_ℝ=∑ i : Fin d,dir L ((std (I:=Fin d)) i,(0:ArraySpace m d)) y*
      ⟪(std (I:=Fin d)) i,g y⟫_ℝ := by
  rw [← (std (I:=Fin d)).sum_inner_mul_inner (spatial L y) (g y)]
  apply Finset.sum_congr rfl
  intro i _
  rw [spatial,toDual_symm_apply]
  rfl

end KeptTest
end
end ColdStartV13.V0808GainStarTimeAnchor
#assert_standard_axioms ColdStartV13.V0808GainStarTimeAnchor.spare_scalar
#assert_standard_axioms ColdStartV13.V0808GainStarTimeAnchor.cross_pair
#print axioms ColdStartV13.V0808GainStarTimeAnchor.cross_pair
#assert_standard_axioms ColdStartV13.V0808GainStarTimeAnchor.mark_eq
#assert_standard_axioms ColdStartV13.V0808GainStarTimeAnchor.log_obs_poly
#assert_standard_axioms ColdStartV13.V0808GainStarTimeAnchor.expand
