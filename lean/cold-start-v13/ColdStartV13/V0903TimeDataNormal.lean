import ColdStartV13.V0903TimePrecisionNative
import ColdStartV13.V0903QuantitativePrecisionData
import ColdStartV13.V0903QuantitativeSignedBracket
import ColdStartV13.V0903QuantitativeLengthRealize

namespace ColdStartV13.V0903TimeDataNormal
open MeasureTheory ProbabilityTheory ContinuousLinearMap Real Set
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State vol)
open VisitStackAuxiliaryFullLabels (M)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitOuterArithmetic (sampleLength)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open VisitSubarrayCoordinates (spareCompletion)
open VisitLengthDensity (lo hi)
open VisitTerminalRankLift (gain)
open VisitPrecisionAverage (average endPoint)
open OuterTableColumns (bracketMeasure)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open GibbsCurvature (gibbs scaledPotential)
open HeatEquation (density)
open HeatTail (heatLaw)
open GaussianConvolution (smoothedPotential)
open VisitEdropNativeImpulseMap (chartMap)
open VisitStackAuxiliaryBPNativeShear (shearAmbient)
open VisitJointPhaseWhite (Joint)
open VisitSparePhysical (precisionGain)
open VisitObservedPhaseWhite (momentumObservedLaw)
open V0903TimePhysicalKL (fullRead)
open V0903TimeTwoNoise (shear)
open V0903TimeOriginalFamily (fill)
open VisitComplementDensity (pairDensity)
open V0903TimeScoreCoordinates (Domain mark)
open RelativeDeBruijn (densityLaw logRatio)
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "X" => Space d
local notation "Wn" => VisitStackAuxiliaryFullLabels.size
local notation "A₀" => (X×X)×X
local notation "A₁" => X×X

/-- Charge the lower mark directly to the derivative. The rate need
not have a jointly Borel selection of its upper score likelihoods. -/
theorem lower {L:ℝ}(hL:1≤L)(D F N:ℝ→ℝ)(diff:∀p,10≤p→DifferentiableAt ℝ D p)
    (pos:∀p,10≤p→0≤F p)(rate:∀p,10≤p→F p=2*(1+p)^2*deriv D p)(le:∀p,10≤p→N p≤F p):
    (∫⁻p,ENNReal.ofReal (N p) ∂bracketMeasure L)≤ENNReal.ofReal (average L F) := by
  have fi:=V0903QuantitativeSignedBracket.rate_integrable hL D F diff pos rate
  have supp:∀ᵐp ∂bracketMeasure L,p∈Ioc (10:ℝ) (endPoint L):=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  rw [←VisitTerminalBracketEndpointBudget.bracket_eq hL,
    ofReal_integral_eq_lintegral_ofReal fi (supp.mono (fun p hp=>pos p hp.1.le))]
  exact lintegral_mono_ae (supp.mono (fun p hp=>ENNReal.ofReal_le_ofReal (le p hp.1.le)))

/-- The exact pulled-back physical third-row square. The stable head
avoids unfolding the selected law and the two density witnesses together. -/
@[irreducible] private def pulledSquare {U V W E : Type*} [MeasurableSpace U]
    [NormedAddCommGroup E] (P : Measure U) (T : U→V) (A : V→W) (w : V→E) (v : W→E) : ℝ :=
  ∫z,‖w (T z)-v (A (T z))‖^2 ∂P

private theorem pulledSquare_eq {U V W E : Type*} [MeasurableSpace U]
    [NormedAddCommGroup E] (P : Measure U) (T : U→V) (A : V→W) (w : V→E) (v : W→E) :
    (∫z,‖w (T z)-v (A (T z))‖^2 ∂P)=pulledSquare P T A w v := by
  unfold pulledSquare
  rfl

/-- Identify the literal third-row square on an abstract old source
before specializing its sampled law and fixed-length chart. -/
private theorem native_third {m : ℕ}
    (μ : Measure (State d (m+1))) [IsProbabilityMeasure μ]
    (f : State d (m+1)→ℝ) (lf : μ=densityLaw (vol d (m+1)) f)
    (cf : ContDiff ℝ 2 f) (pf : ∀z,0<f z)
    (im : MemLp (_root_.id : State d (m+1)→_) 2 μ)
    (η : Fin m→ℝ) (i : Fin m) {β : ℝ} (hb : β∈Ioo (0:ℝ) 1)
    (a : A₁→ℝ) (b : X→ℝ) (ca : ContDiff ℝ 2 a) (cb : ContDiff ℝ 2 b)
    (pa : ∀z,0<a z) (pb : ∀z,0<b z) (F : A₀→ℝ) (F' : A₁→ℝ) :
    let γ := stdGaussian X
    let B := μ.prod γ
    let P := B.prod γ
    let T := fullRead (d:=d) η i β
    let A : A₀→L[ℝ]A₁ := (shear (1/2)).prodMap (ContinuousLinearMap.id ℝ X)
    let ν := (volume : Measure X).prod (volume : Measure X)
    let τ := ν.prod (volume : Measure X)
    let g := pairDensity (E:=X) a
    let q := pairDensity (E:=X) b
    let w := mark (logRatio F g) (inr ℝ (X×X) X)
    let v := mark (logRatio F' q) (inr ℝ X X)
    P.map T=densityLaw τ F → Domain («X»:=X) τ F g →
    P.map (A.comp T)=densityLaw ν F' → Domain («X»:=X) ν F' q →
    let n := VisitTerminalFrozenSide.side (d:=d) (VisitTerminalPaddedFrame.ncol η i)
    let e := VisitTerminalFrozenSide.slot (d:=d) (VisitTerminalPaddedFrame.act η)
    pulledSquare P T A w v=∫z,‖V0903ShearDefect.momentum B n e β z-
      V0903ShearDefect.momentum B (shear (1/2) ∘ n) e β z‖^2 ∂P := by
  intro γ B P T A ν τ g q w v l₀ d₀ l₁ d₁ n e
  have ss := V0903TimePrecisionNative.actual μ f lf cf pf im η i hb a b ca cb pa pb F F' l₀ d₀ l₁ d₁
  unfold pulledSquare
  exact integral_congr_ae (ss.mono fun _ hz=>congrArg (fun y : X=>‖y‖^2) hz)

/-- The lower read is one exact native rate summand, enlarged only by
its true inverse gain square and the other nonnegative summand. -/
private theorem native_third_budget {m : ℕ}
    (μ : Measure (State d (m+1))) [IsProbabilityMeasure μ]
    (f : State d (m+1)→ℝ) (lf : μ=densityLaw (vol d (m+1)) f)
    (cf : ContDiff ℝ 2 f) (pf : ∀z,0<f z)
    (im : MemLp (_root_.id : State d (m+1)→_) 2 μ)
    (η : Fin m→ℝ) (i : Fin m) {β : ℝ} (hb : β∈Ioo (0:ℝ) 1)
    (a : A₁→ℝ) (b : X→ℝ) (ca : ContDiff ℝ 2 a) (cb : ContDiff ℝ 2 b)
    (pa : ∀z,0<a z) (pb : ∀z,0<b z) (F : A₀→ℝ) (F' : A₁→ℝ) (u : ℝ) (hu : 0≤u) :
    let γ := stdGaussian X
    let B := μ.prod γ
    let P := B.prod γ
    let T := fullRead (d:=d) η i β
    let A : A₀→L[ℝ]A₁ := (shear (1/2)).prodMap (ContinuousLinearMap.id ℝ X)
    let ν := (volume : Measure X).prod (volume : Measure X)
    let τ := ν.prod (volume : Measure X)
    let g := pairDensity (E:=X) a
    let q := pairDensity (E:=X) b
    let w := mark (logRatio F g) (inr ℝ (X×X) X)
    let v := mark (logRatio F' q) (inr ℝ X X)
    P.map T=densityLaw τ F → Domain («X»:=X) τ F g →
    P.map (A.comp T)=densityLaw ν F' → Domain («X»:=X) ν F' q →
    let n := VisitTerminalFrozenSide.side (d:=d) (VisitTerminalPaddedFrame.ncol η i)
    let e := VisitTerminalFrozenSide.slot (d:=d) (VisitTerminalPaddedFrame.act η)
    pulledSquare P T A w v≤u+β⁻¹^2*(∫z,‖V0903ShearDefect.momentum B n e β z-
      V0903ShearDefect.momentum B (shear (1/2) ∘ n) e β z‖^2 ∂P) := by
  intro γ B P T A ν τ g q w v l₀ d₀ l₁ d₁ n e
  let V := fun z=>V0903ShearDefect.momentum B n e β z-
    V0903ShearDefect.momentum B (shear (1/2) ∘ n) e β z
  let j := ∫z,‖V z‖^2 ∂P
  have hEq : pulledSquare P T A w v=j :=
    native_third μ f lf cf pf im η i hb a b ca cb pa pb F F' l₀ d₀ l₁ d₁
  have hj : 0≤j := integral_nonneg (fun _=>sq_nonneg _)
  have hβ : 1≤β⁻¹^2 := one_le_pow₀ ((one_le_inv₀ hb.1).2 hb.2.le)
  have bound : j≤u+β⁻¹^2*j := le_add_of_nonneg_of_le hu (le_mul_of_one_le_left hj hβ)
  exact (le_of_eq hEq).trans bound

set_option maxHeartbeats 1800000 in
/-- For every actual length in the open support, the third test square
in the physical time equation is paid by the precision derivative of
the same two KL losses, hence by the actual Ω bracket and cutoff. The
fixed-s smooth likelihood selected by the precision proof need not
agree with a density differentiated with respect to s. -/
theorem actual (D:Data d)(hd:0<d)(H:D.H=(D.H-1)+1)
    (C₀ C:State d (M D.p (D.H-1))≃State d (M D.p (D.H-1)))
    (ec:⇑C=chartMap D.frame 0 0)(es:⇑C=shearAmbient (p:=D.p) (h:=D.H-1) (1/2) ∘ ⇑C₀)
    (hist:ℕ→ℝ×ℝ)(step time:ℕ)(ζ:Reduction D.p D.H){s:ℝ}(hs:s∈Ioo lo hi)
    (i:Fin (VisitActualTraceSlots.physicalCount D.p (D.H-1)+Wn D.p (D.H-1)))
    (k:ℝ→Joint X→ℝ)(v:ℝ→Fin (M D.p (D.H-1))→ℝ)(F:ℝ→A₀→ℝ)(F':ℝ→A₁→ℝ)
    (I K:ℝ)(hI:0≤I)(hK:0≤K):
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let Λ:=phaseLaw D.frame h ξ hist (step+1)
    let _ :IsProbabilityMeasure Λ:=(phaseLaw_hasMoment D.frame h ξ hist (step+1)).1
    let η:=physicalCoeffs (H ▸ ζ:Reduction D.p (h+1)) s
    let μ:=(fill Λ (spareCompletion η)).map C
    let prior:=gibbs (scaledPotential D.U D.a)
    let r:=sqrt (1-(1/2:ℝ)^2)
    let a:=pairDensity (E:=X) (density prior (r^2))
    let b:=density prior 1
    let J:=smoothedPotential prior r
    let γ:=stdGaussian X
    let P:=(μ.prod γ).prod γ
    let T:=fun p=>fullRead (d:=d) η i (gain p)
    let A:A₀→L[ℝ]A₁:=(shear (1/2)).prodMap (ContinuousLinearMap.id ℝ X)
    let ν:=(volume:Measure X).prod (volume:Measure X)
    let w:=fun p=>mark (logRatio (F p) (pairDensity (E:=X) a)) (inr ℝ (X×X) X)
    let w':=fun p=>mark (logRatio (F' p) (pairDensity (E:=X) b)) (inr ℝ X X)
    let Ω:=fun p=>V0903QuantitativeOmega.native D H Λ ζ C₀ C J (k p) s p (v p)
    let Mₛ:=∫⁻p,Ω p ∂bracketMeasure D.L
    let e:=ENNReal.ofReal ((2:ℝ)^(-4*(D.L:ℝ))*(1+I+K))
    IsProbabilityMeasure μ→MemLp (_root_.id:State d (M D.p h)→_) 2 μ→
    (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
      (momentumObservedLaw Λ (precisionGain p) (sqrt (1-(precisionGain p)^2))).map (WithLp.toLp 2)=
        densityLaw (stdGaussian (Joint X)) (k p)) →
    (∀p,10≤p→(P.map (T p)=densityLaw (ν.prod (volume:Measure X)) (F p) ∧
      Domain («X»:=X) (ν.prod (volume:Measure X)) (F p) (pairDensity (E:=X) a)) ∧
      (P.map (A.comp (T p))=densityLaw ν (F' p) ∧ Domain («X»:=X) ν (F' p) (pairDensity (E:=X) b))) →
    (∀p∈Icc 10 (endPoint D.L+6),Ω p≤ENNReal.ofReal (4*(D.q⁻¹^577*(1+K)+I))) →
    (∫⁻p,ENNReal.ofReal (∫z,‖w p (T p z)-w' p (A (T p z))‖^2 ∂P) ∂bracketMeasure D.L)≤
      ENNReal.ofReal (2*(1+endPoint D.L)^2)*(ENNReal.ofReal (1/2)*Mₛ+ENNReal.ofReal (exp 2)*(Mₛ+e))+e := by
  intro h ξ Λ _ η μ prior r a b J γ P T A ν w w' Ω Mₛ e pm im hk reads cap
  let :IsProbabilityMeasure μ:=pm
  obtain ⟨g,hg⟩:=V0903QuantitativeLengthRealize.realize hs
  have stock:=V0903QuantitativePrecisionData.actual D hd H C₀ C ec es hist step time g 0 ζ i k v
  dsimp only at stock
  simp only [V0903TimeOriginalFamily.sampled D hist step time g 0 (H ▸ ζ),
    ←VisitStackAuxiliaryCompactColumn.literal (H ▸ ζ) g 0,hg] at stock
  obtain ⟨f,lf,cf,pf,block,paid⟩:=stock hk
  have hr:0<r:=by dsimp [r];norm_num
  have hr':r≤1:=by dsimp only [r];exact Real.sqrt_le_one.mpr (by norm_num)
  obtain ⟨ta,ca,_⟩:=V0903OriginalReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode hr hr'
  let :IsProbabilityMeasure prior:=(SmoothGibbsCurvature.v13_normalized_posterior_curvature
    D.hk D.pars.1 hr hr' D.hsc D.hU.differentiable_one D.hlip D.x₀ D.hmode).1
  obtain ⟨cb,pb⟩:=HeatEquation.gaussian_density_contDiff_pos prior (show (0:ℝ)<1 from zero_lt_one)
  let N := fun p=>pulledSquare P (T p) A (w p) (w' p)
  have sameN (p : ℝ) : (∫z,‖w p (T p z)-w' p (A (T p z))‖^2 ∂P)=N p := by
    exact pulledSquare_eq P (T p) A (w p) (w' p)
  refine (lintegral_congr (fun p=>congrArg ENNReal.ofReal (sameN p))).trans_le ?_
  refine le_trans ?_ (paid I K hI hK cap)
  apply lower (L:=D.L) (by exact_mod_cast D.pars.2.2) _ _ N
  · exact fun p hp=>(block p hp).1
  · intro p _;exact add_nonneg (integral_nonneg (fun _=>sq_nonneg _)) (mul_nonneg (sq_nonneg _) (integral_nonneg (fun _=>sq_nonneg _)))
  · exact fun p hp=>(block p hp).2.1
  intro p hp
  obtain ⟨⟨l₀,d₀⟩,l₁,d₁⟩:=reads p hp
  have hh:0<p:=by linarith
  have pβ:0<gain p:=by unfold gain;positivity
  have hb:gain p<1:=by
    apply (sq_lt_one_iff₀ pβ.le).1
    rw [VisitTerminalJointFactor.gain_sq hh]
    exact (div_lt_one (by linarith)).2 (by linarith)
  change pulledSquare P (T p) A (w p) (w' p) ≤ _
  refine native_third_budget μ f lf (cf.of_le (by simp)) pf im η i ⟨pβ,hb⟩
    a b ca (cb.of_le (by simp)) (VisitTerminalBetaTameLogGradient.actual a ta).1 pb
    (F p) (F' p) _ ?_ l₀ d₀ l₁ d₁
  exact integral_nonneg (fun _=>sq_nonneg _)
end
end ColdStartV13.V0903TimeDataNormal
#assert_standard_axioms ColdStartV13.V0903TimeDataNormal.actual
