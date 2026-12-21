import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainRootKept
import ColdStartV13.V0808GainPhysicalAnchorTools
import ColdStartV13.V0808GainNormalizedAngularMarks
import ColdStartV13.VisitStackOriginalWeightedScore
import ColdStartV13.V0808GainRetainedRawCore
import ColdStartV13.V0808GainStarZeroAnchorInputs
import ColdStartV13.V0808ClosedClockJointProduct
import ColdStartV13.VisitFullArrayThirdChart
import ColdStartV13.VisitNativeLogJacobianTraceBound
import ColdStartV13.V0808OriginalRawFirst
import ColdStartV13.V0808TimeOriginalPrefix
import ColdStartV13.V0903QuantitativeLengthRealize

/-! The literal root anchor is the scheduled padded C*(t,s) at
the actual continuous or grid root clock t. Product equality is proved
by exact retained-coordinate transport and signed IBP on both native
laws, not by assuming those densities coincide or taking absolute scores. -/
namespace ColdStartV13.V0808GainRootTimeAnchor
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
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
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
open ColdStartV13.VisitNativePairAdjoints (dir)
open ColdStartV13.VisitHardPolynomialInputs (Poly)
open ColdStartV13.GibbsCurvature
open private raw_normalized from ColdStartV13.V0808GainNormalizedAngularMarks
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open ColdStartV13.V0808GainStarTimeAnchor (spatial spare_scalar log_obs_poly mark_eq cross_pair expand)
open ColdStartV13.VisitStackOriginalWeightedScore (dx)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open scoped RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 1600000
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (n+1) d
local notation "S" => State d (n+1)
local notation "sp" => Fin.last n


private theorem radius_pos {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) : 0<1-t^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (show 0≤(1/2:ℝ)+t from by linarith only [ht.1])]

theorem padded_shift (C : Data d) (hn : 0<n) (t : ℝ) (y : S) (w : X) :
    slice C t (y+atom sp w)=slice C t y+atom sp w := by
  have hne : sp≠(0:Fin (n+1)) := by
    intro hh
    have h := congrArg Fin.val hh
    change n=0 at h
    omega
  let R := root (d:=d) (n:=n)
  have hR : R.adjoint ((atom sp w).2)=0 := by
    have h := read_atom (d:=d) (basis (0:Fin (n+1))) sp w
    change (lift (basis (0:Fin (n+1)))).adjoint (atom sp w).2=_
    rw [h,basis,ite_eq_right hne,zero_smul]
  unfold slice
  apply Prod.ext
  · rfl
  · change (y.2+(atom sp w).2)+R
      (V0808ClosedNativeChart.momentum C (2*t) (y.1+0) (R.adjoint (y.2+(atom sp w).2))-
        R.adjoint (y.2+(atom sp w).2)) =
      (y.2+R (V0808ClosedNativeChart.momentum C (2*t) y.1 (R.adjoint y.2)-R.adjoint y.2))+(atom sp w).2
    rw [add_zero,map_add,hR,add_zero]
    abel

theorem output_exact (C : Data d) (hn : 0<n) {t s q : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (hs : s∈Icc (0:ℝ) (1/16)) (hq : 10≤q)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (e : S≃S) (he : ∀y,e y=slice C t y) (hE : ContDiff ℝ 3 e) (hI : ContDiff ℝ 3 e.symm)
    (x : S) :
    let β := precisionGain q
    let c := b (coeff n s) q
    let f := raw k c
    let α := alpha (coeff n s) q
    let μ := prior C
    let r := ref μ (1-t^2) (t • (root (d:=d) (n:=n)).adjoint)
    let L := fun y=>Real.log (obs e f y/r y)
    output μ f α t e x=⟪spatial L x,β⁻¹ • Z k c e x⟫_ℝ := by
  intro β c f α μ r L
  let : IsProbabilityMeasure μ := (V0808OldPositionFisher.reference C).1
  let R := root (d:=d) (n:=n)
  let D := t • R.adjoint
  let y := e.symm x
  have hY : e y=x := Equiv.apply_symm_apply _ _
  have hS (w : S) : peek sp (e w)=peek sp w := by
    rw [he]
    exact (V0808GainRootKept.padded_read C hn t w).2.2
  have hT (w : S) (v : X) : e (w+atom sp v)=e w+atom sp v := by
    rw [he,he]
    exact padded_shift C hn t w v
  have hD (v : X) : D (atom sp v).2=0 := by
    have hne : sp≠(0:Fin (n+1)) := by
      intro he
      have hh := congrArg Fin.val he
      change n=0 at hh
      omega
    change t • (lift (basis (0:Fin (n+1)))).adjoint (atom sp v).2=0
    rw [read_atom,basis,ite_eq_right hne,zero_smul,smul_zero]
  obtain ⟨hf,hfp⟩ := raw_jets k hk hkP c
  have hm : (vol d (n+1)).IsAddHaarMeasure := by unfold vol; infer_instance
  let : (vol d (n+1)).IsAddHaarMeasure := hm
  have hp := (VisitFullArrayChart.positive_C2_density_of_chart (vol d (n+1)) e hE hI f hf hfp).2.2
  have hr := (VisitNativeTranslatedReference.reference_density μ (radius_pos ht) D).2.2
  have hLog : L=(fun w=>Real.log (obs e f w)-logRef μ (t,w)) := by
    funext w
    exact Real.log_div (hp w).ne' (hr w).ne'
  have hh := spare_scalar hn hs hq
  have hSpare (i : Fin d) :
      dir L (spareDir α i) x=⟪β⁻¹ • Z k c e x,basisDir i⟫_ℝ := by
    have ha : (spareDir α i : S)=atom sp (α • basisDir (ι:=Fin d) i) := by
      change α • atom sp (basisDir (ι:=Fin d) i)=_
      rw [map_smul]
    have h := VisitGainNativeSpare.score μ (radius_pos ht) D k hk hkP c
      e hE hI sp hD hS hT y (α • basisDir (ι:=Fin d) i)
    change dir L (atom sp (α • basisDir (ι:=Fin d) i)) (e y)=
      c sp*⟪VisitGainNativeSpare.momentum k c y,α • basisDir (ι:=Fin d) i⟫_ℝ at h
    rw [hY] at h
    rw [ha,h,real_inner_smul_right,real_inner_smul_left]
    change c sp*(α*⟪VisitGainNativeSpare.momentum k c y,basisDir i⟫_ℝ)=
      β⁻¹*⟪VisitGainNativeSpare.momentum k c y,basisDir i⟫_ℝ
    rw [←mul_assoc,mul_comm (c sp) α,hh.2]
  unfold output
  rw [←hLog]
  rw [← (std (I:=Fin d)).sum_inner_mul_inner (spatial L x) (β⁻¹ • Z k c e x)]
  apply Finset.sum_congr rfl
  intro i _
  rw [hSpare,show (std (I:=Fin d)) i=basisDir i from EuclideanSpace.basisFun_apply _ _ _,
    real_inner_comm (β⁻¹ • Z k c e x) (basisDir i),spatial,toDual_symm_apply]
  rfl

/-- The existing padded time mean is the genuine observed product, at
the literal half clock. This uses its own density and never replaces
the padded mean by a newly named compact function. -/
theorem sampled_output (D : Inputs d) (hn : 0<D.count) {t s q : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (hs : s∈Icc (0:ℝ) (1/16)) (hq : 10≤q)
    (hk : ContDiff ℝ 2 (likelihood D.C D.depth D.ξ D.hist D.step q))
    (hkP : ∀x,0<likelihood D.C D.depth D.ξ D.hist D.step q x)
    (e : State d (D.count+1)≃State d (D.count+1)) (he : ∀y,e y=slice D.C t y)
    (hE : ContDiff ℝ 3 e) (hI : ContDiff ℝ 3 e.symm) :
    let k := likelihood D.C D.depth D.ξ D.hist D.step q
    let β := precisionGain q
    let c := b (coeff D.count s) q
    let f := raw k c
    let μ := prior D.C
    let r := ref μ (1-t^2) (t • (root (d:=d) (n:=D.count)).adjoint)
    let L := fun y=>Real.log (obs e f y/r y)
    let ν := (densityLaw (vol d (D.count+1)) f).map (slice D.C t)
    V0808TimeSampledLiteralRate.mean D D.count (t,(s,q))=
      ∫ x,⟪spatial L x,β⁻¹ • Z k c e x⟫_ℝ ∂ν := by
  intro k β c f μ r L ν
  let : IsProbabilityMeasure μ := (V0808OldPositionFisher.reference D.C).1
  let F := fun p=>raw (likelihood D.C D.depth D.ξ D.hist D.step (max 10 p)) (b (coeff D.count s) (max 10 p))
  let α := fun p=>alpha (coeff D.count s) (max 10 p)
  have hf : F q=f := by dsimp only [F,f,c,k]; rw [max_eq_right hq]
  have hα : α q=alpha (coeff D.count s) q := by dsimp only [α]; rw [max_eq_right hq]
  obtain ⟨hRaw,hRawP⟩ := raw_jets k hk hkP c
  have hMean := V0808ClosedClockJointProduct.exact_mean D.C μ F α q t
    ht (hf.symm ▸ hRaw) (hf.symm ▸ hRawP) e he hE hI
    (densityLaw (vol d (D.count+1)) f) (congrArg (densityLaw (vol d (D.count+1))) hf.symm)
  change V0808TimeSampledLiteralRate.mean D D.count (t,(s,q))=
    ∫ y,output μ (F q) (α q) t e y ∂ν at hMean
  rw [hMean]
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by rw [hf,hα]; exact output_exact D.C hn ht hs hq k hk hkP e he hE hI x)


theorem padded_analytic (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t s q : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hs : VisitOuterArithmetic.sampleLength (1/16) D.g₁ D.g₂=s) (hq : 10≤q) :
    let k := likelihood D.C D.depth D.ξ D.hist D.step q
    let f := raw k (b (coeff D.count s) q)
    let μ := densityLaw (vol d (D.count+1)) f
    ∃ e : State d (D.count+1)≃State d (D.count+1),
      let g := obs e f
      (∀y,e y=slice D.C t y) ∧ ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm ∧
      μ.map (slice D.C t)=densityLaw (vol d (D.count+1)) g ∧
      ContDiff ℝ 2 g ∧ (∀x,0<g x) ∧ HasMoment (densityLaw (vol d (D.count+1)) g) ∧
      VisitHardPolynomialInputs.Poly (fderiv ℝ (Real.log ∘ g)) := by
  intro k f μ
  let W := State d (D.count+1)
  let a : Fin (D.count+1) := 0
  let r : VisitNativeTraceRead.Slots (D.count+1) 0 := .root a
  let hr : r.rows.Nodup := List.nodup_singleton _
  let : (vol d (D.count+1)).IsAddHaarMeasure := by unfold vol; infer_instance
  obtain ⟨u,_,_,he,hI,_,_,_,hu,_,hChart,_⟩ := V0806InitialAmbientJets.actual (h:=D.depth)
    D.C a ht
  let e : W≃W := VisitNativeTraceReinsertion.chart r hr u
  have hActual (y : W) : e y=slice D.C t y := by
    unfold slice
    have h := hChart y
    change e y=replaceRow (root (d:=d) (n:=D.count))
      (fun x z=>VisitRootMomentumInverse.initialMomentumAt D.C.frame D.C.p1 ((2*t,x),z)) y at h
    exact h
  obtain ⟨hk,hkp,hLaw⟩ := (V0808CanonicalOldLikelihood.actual D.C.frame D.depth hξ D.hist D.step).2 q hq
  obtain ⟨hD,hM,_,B,hB,hGrad⟩ := V0808OriginalRawFirst.actual D.C.frame D.depth hξ D.hist D.step
    D.H D.nw D.time D.C.p1 D.g₁ D.g₂ D.paths hpaths D.reduction
    (fun i=>(D.reduction_bounds i).1) (fun i=>(D.reduction_bounds i).2) hq k hk hkp hLaw
  have hcoef := V0808TimeSampledLiteralRate.coefficients D hs
  change _=densityLaw (vol d (D.count+1)) (raw k (b D.retainedColumn q)) at hD
  change ∀y,‖fderiv ℝ (Real.log ∘ raw k (b D.retainedColumn q)) y‖≤B*(1+‖y‖) at hGrad
  rw [hcoef] at hD hGrad
  obtain ⟨hf,hfp⟩ := raw_jets k hk hkp (b (coeff D.count s) q)
  obtain ⟨hMap,hG,hGP⟩ := VisitFullArrayChart.positive_C2_density_of_chart
    (vol d (D.count+1)) e he hI f hf hfp
  let g := obs e f
  have hν : μ.map (slice D.C t)=densityLaw (vol d (D.count+1)) g := by
    rw [←show (e : W→W)=slice D.C t from funext hActual]
    exact hMap
  have hJ := V0806InitialAllDensityJets.chart_jets D.C a ht u hu 2
  have hEP : Priced e := VisitTerminalSameDensityTame.priced _ hJ.1
  have hIP : Priced e.symm := VisitTerminalSameDensityTame.priced _ hJ.2
  have hEP₀ := hEP
  obtain ⟨_,_,hEP'⟩ := hEP₀
  have hT : HasMoment (densityLaw (vol d (D.count+1)) g) :=
    hMap ▸ ExponentialSquareMoment.map_lipschitz hEP'.lip (hD ▸ hM)
  have hF : VisitHardPolynomialInputs.Poly (fderiv ℝ (Real.log ∘ f)) :=
    ⟨B,hB.le,1,fun y=>by simpa only [pow_one] using hGrad y⟩
  exact ⟨e,hActual,he,hI,hν,hG,hGP,hT,log_obs_poly f hf hfp hF e he hI hEP hIP⟩


section KeptTest
variable {m : ℕ}
local notation "Y" => State d m
local notation "K" => (X×X)×X

def tupleCenter (t : ℝ) : K→L[ℝ] X :=
  (fst ℝ X X+t • snd ℝ X X).comp (fst ℝ (X×X) X)

/-- The X derivative of the literal heat reference is a common kept
function, even though the Gaussian factors have different dimensions. -/
theorem ref_kept (t : ℝ) (P : Measure X) (J : X→ℝ) (hJ : ContDiff ℝ 2 J)
    (hHeat : ∀x,Real.exp (-J x)=HeatEquation.density P (1-t^2) x)
    (a z : Fin m) (D : ArraySpace m d→L[ℝ]X) (hD : ∀x:Y,D x.2=t • peek a x) :
    let r := ref P (1-t^2) D
    Differentiable ℝ r ∧ (∀x,0<r x) ∧
      ∀ (v : X) (x : Y),dir (Real.log ∘ r) (v,0) x=-dir J v (tupleCenter t (tuple a z x)) := by
  intro r
  let B := (tupleCenter (d:=d) t).comp (tuple a z)
  let P₂ := snd ℝ X (ArraySpace m d)
  have hR (x : Y) : r x=Real.exp (-J (B x))*stdDensity x.2 := by
    change HeatEquation.density P (1-t^2) (x.1+D x.2)*stdDensity x.2=_
    rw [hD,←hHeat]
    rfl
  have hc : ContDiff ℝ 2 r := by
    rw [show r=(fun x=>Real.exp (-J (B x))*stdDensity x.2) from funext hR]
    exact ((hJ.comp B.contDiff).neg.exp).mul (stdDensity_contDiff.comp contDiff_snd)
  refine ⟨hc.differentiable (by norm_num), ?_, ?_⟩
  · intro x
    rw [hR]
    exact mul_pos (Real.exp_pos _) (stdDensity_pos _)
  intro v x
  let G := fun y : ArraySpace m d=>Real.log (stdDensity y)
  have he : Real.log ∘ r=-(J ∘ B)+(G ∘ P₂) := by
    funext y
    change Real.log (r y)=-J (B y)+Real.log (stdDensity y.2)
    rw [hR,Real.log_mul (Real.exp_pos _).ne' (stdDensity_pos _).ne',Real.log_exp]
  have hd := ((hJ.differentiable (by norm_num) (B x)).hasFDerivAt.comp x B.hasFDerivAt).neg
  have hg := (((stdDensity_contDiff (E:=ArraySpace m d)).log (fun y=>(stdDensity_pos y).ne')).differentiable
    (by norm_num : (2:WithTop ℕ∞)≠0) (P₂ x)).hasFDerivAt.comp x P₂.hasFDerivAt
  rw [dir,he,(hd.add hg).fderiv,add_apply,neg_apply]
  change -(fderiv ℝ J (B x)) (B (v,0)) + (fderiv ℝ G (P₂ x)) (P₂ (v,0)) =
    -(fderiv ℝ J (B x)) v
  have hb : B (v,0)=v := by
    change v+t • ComparisonPhysicalDraws.readBlock a (0:ArraySpace m d)=v
    rw [map_zero,smul_zero,add_zero]
  rw [hb,show P₂ (v,0)=0 from rfl,map_zero,add_zero]

end KeptTest

theorem fixed_reference (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    let μ := gibbs (scaledPotential C.U C.a)
    let J := smoothedPotential μ (Real.sqrt (1-t^2))
    (∀ y,Real.exp (-J y)=HeatEquation.density μ (1-t^2) y) ∧
      ContDiff ℝ 2 J ∧ Poly (fderiv ℝ J) := by
  intro μ J
  have hh : 0 < Real.sqrt (1-t^2) := Real.sqrt_pos.mpr (radius_pos ht)
  obtain ⟨hJ,hRef,_,hDJ,_,_,_,_⟩ := VisitTerminalOriginalTargetReference.actual
    C.hk C.pars.1 C.hsc C.hU C.hlip C.x₀ C.hmode hh
    (Real.sqrt_le_one.mpr (by nlinarith only [sq_nonneg t]))
  refine ⟨fun y=>?_,hJ.of_le (by norm_num),hDJ.2.1⟩
  simpa only [Real.sq_sqrt (radius_pos ht).le] using hRef y

theorem root_adjoint {h : ℕ} (C : Data d) (E : State d (M C.p h)≃State d (M C.p h))
    (a : Fin (M C.p h)→ℝ) {t : ℝ} (hm : RootMaterial C E a t) (z : State d (M C.p h)) :
    (lift a).adjoint z.2=t • peek (slot (p:=C.p) (h:=h) none) z := by
  obtain ⟨_,_,_,_,_,_,_,hCenter,_⟩ := hm
  have hh := (hCenter z).symm
  change z.1+(lift a).adjoint z.2=z.1+t • peek (slot (p:=C.p) (h:=h) none) z at hh
  exact add_left_cancel hh

theorem actual {h : ℕ} (D : Inputs d) (hn : 0<D.count)
    (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    (ζ : Reduction D.C.p (h+1)) {t s q : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (hs : s∈Icc (0:ℝ) (1/16)) (hsample : VisitOuterArithmetic.sampleLength (1/16) D.g₁ D.g₂=s) (hq : 10≤q)
    (E : State d (M D.C.p h)≃State d (M D.C.p h)) (c : Fin (M D.C.p h)→ℝ)
    (hm : RootMaterial D.C E c t) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hX : ∀x,(E x).1=x.1)
    (hSp : ∀x,peek (Fin.last (physicalCount D.C.p h+size D.C.p h)) (E x)=
      peek (Fin.last (physicalCount D.C.p h+size D.C.p h)) x) :
    let k := likelihood D.C D.depth D.ξ D.hist D.step q
    let Λ := phaseLaw D.C.frame D.depth D.ξ D.hist (D.step+1)
    letI := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
    let ζ₀ := scaledReduction ζ zeroScale
    let c₁ := column ζ₀ s q
    let f₁ := obs E (raw k c₁)
    let ν₁ := observed Λ ζ₀ s q rfl E
    let r₁ := ref (prior D.C) (1-t^2) (lift c).adjoint
    let L₁ := fun y=>Real.log (f₁ y/r₁ y)
    (∫ y,⟪spatial L₁ y,(precisionGain q)⁻¹ • Z k c₁ E y⟫_ℝ ∂ν₁)=
      V0808TimeSampledLiteralRate.mean D D.count (t,(s,q)) := by
  intro k Λ ζ₀ c₁ f₁ ν₁ r₁ L₁
  let C := D.C
  let μ := prior C
  let W₁ := State d (M C.p h)
  let W₂ := State d (D.count+1)
  let K := (X×X)×X
  let β := precisionGain q
  let a₁ := slot (p:=C.p) (h:=h) none
  let z₁ := Fin.last (physicalCount C.p h+size C.p h)
  let a₂ : Fin (D.count+1) := 0
  let z₂ := Fin.last D.count
  let c₂ := b (coeff D.count s) q
  let f₂ := raw k c₂
  let ν₂ := (densityLaw (vol d (D.count+1)) f₂).map (slice C t)
  let Q₁ := tuple (d:=d) a₁ z₁
  let Q₂ := tuple (d:=d) a₂ z₂
  let v₁ (i : Fin d) : W₁ := ((std (I:=Fin d)) i,0)
  let v₂ (i : Fin d) : W₂ := ((std (I:=Fin d)) i,0)
  let m₁ := vol d (M C.p h)
  let m₂ := vol d (D.count+1)
  let : m₁.IsAddHaarMeasure := by unfold m₁ vol; infer_instance
  let : m₂.IsAddHaarMeasure := by unfold m₂ vol; infer_instance
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
  obtain ⟨hk,hkp,hLaw⟩ := (V0808CanonicalOldLikelihood.actual C.frame D.depth hξ D.hist D.step).2 q hq
  obtain ⟨e₂,he₂,hE₂,hI₂,hν₂,hf₂,hf₂p,hm₂,hLog₂⟩ :=
    padded_analytic D hξ hpaths ht hsample hq
  let g₂ := obs e₂ f₂
  let r₂ := ref μ (1-t^2) (t • (root (d:=d) (n:=D.count)).adjoint)
  let L₂ := fun y=>Real.log (g₂ y/r₂ y)
  have hMean := sampled_output D hn ht hs hq hk hkp e₂ he₂ hE₂ hI₂
  change V0808TimeSampledLiteralRate.mean D D.count (t,(s,q))=
    ∫ y,⟪spatial L₂ y,β⁻¹ • Z k c₂ e₂ y⟫_ℝ ∂ν₂ at hMean
  obtain ⟨e₀,he₀,hEread,heI,heP,hPE,hPI⟩ := V0808GainRootKept.root_priced C E c hm
  obtain ⟨hν₁,hf₁,hT₁⟩ := V0808GainNativeHaarOrigin.finite C.frame D.depth hξ D.hist D.step
    C.p1 ζ₀ rfl hs hq E hE hI hPE hPI
  have hMoment₁ := V0808GainStarZeroAnchorInputs.observed_moment Λ
    (phaseLaw_hasMoment C.frame D.depth D.ξ D.hist (D.step+1)).2 C.p1 ζ₀ hs hq E hPE
  have hm₁ : HasMoment (densityLaw m₁ f₁) := hν₁ ▸ hMoment₁
  let ℓ := length (D.hist D.step).1 (D.hist D.step).2
  let P := beforeNoiseLaw (phaseLaw C.frame D.depth D.ξ D.hist D.step) (baseLaw C.p (D.depth+1) d) ℓ
    (frozenImpulse C.frame D.depth (D.hist D.step).1 (D.hist D.step).2)
  let : IsProbabilityMeasure (phaseLaw C.frame D.depth D.ξ D.hist D.step) :=
    (phaseLaw_hasMoment C.frame D.depth D.ξ D.hist D.step).1
  obtain ⟨_,hLip⟩ := frozenImpulse_lipschitz C.frame D.depth (D.hist D.step).1 (D.hist D.step).2
  let : IsProbabilityMeasure P := beforeNoiseLaw_probability _ _ ℓ hLip
  have hMark := V0808GainStarZeroAnchorInputs.mark_canonical P
    (length_pos (D.hist D.step).1 (D.hist D.step).2) hξ hq c₁ e₀ heI heP
  let N (i : Fin d) (x : K) := ⟪(std (I:=Fin d)) i,markFun c₁ k e₀ x⟫_ℝ
  let J := smoothedPotential μ (Real.sqrt (1-t^2))
  let R (i : Fin d) (x : K) := -dir J ((std (I:=Fin d)) i) (tupleCenter (d:=d) t x)
  obtain ⟨hHeat,hJ,hJP⟩ := fixed_reference C ht
  have hRef₁ (x : W₁) : (lift c).adjoint x.2=t • peek a₁ x := root_adjoint (h:=h) C E c hm x
  have hRef₂ (x : W₂) : (t • (root (d:=d) (n:=D.count)).adjoint) x.2=t • peek a₂ x := by
    change t • (lift (basis a₂)).adjoint x.2=t • peek a₂ x
    congr 1
    ext i
    rw [basis_adjoint]
    rfl
  obtain ⟨hR₁,hR₁p,hR₁q⟩ := ref_kept t μ J hJ hHeat a₁ z₁ (lift c).adjoint hRef₁
  obtain ⟨hR₂,hR₂p,hR₂q⟩ := ref_kept t μ J hJ hHeat a₂ z₂
    (t • (root (d:=d) (n:=D.count)).adjoint) hRef₂
  have hQeq (i : Fin d) : Q₁ (v₁ i)=Q₂ (v₂ i) := by
    change (((std (I:=Fin d)) i,ComparisonPhysicalDraws.readBlock a₁ (0:ArraySpace (M C.p h) d)),
      ComparisonPhysicalDraws.readBlock z₁ (0:ArraySpace (M C.p h) d))=
      (((std (I:=Fin d)) i,ComparisonPhysicalDraws.readBlock a₂ (0:ArraySpace (D.count+1) d)),
      ComparisonPhysicalDraws.readBlock z₂ (0:ArraySpace (D.count+1) d))
    simp only [map_zero]
  obtain ⟨hr₁c,hz₁c,hcs⟩ := V0808GainStarPaddedRetained.compact_coefficients C.p1 ζ hs hq
  obtain ⟨hr₂c,hz₂c,hcp⟩ := V0808GainStarPaddedRetained.padded_coefficients hn (q:=q) hs
  have hRootc : c₂ a₂=c₁ a₁ := hr₂c.trans hr₁c.symm
  have hSpc : c₂ z₂=c₁ z₁ := hz₂c.trans hz₁c.symm
  have hne₂ : a₂≠z₂ := by
    intro he
    have hh := congrArg Fin.val he
    change 0=D.count at hh
    omega
  have hMark₁ (x : W₁) : Z k c₁ E x=markFun c₁ k e₀ (Q₁ x) :=
    mark_eq a₁ z₁ (not_spare none) c₁ hcs k e₀ E
      hEread hSp x
  have hPad (x : W₂) := V0808GainRootKept.padded_read C hn t x
  have hMark₂ (x : W₂) : Z k c₂ e₂ x=markFun c₁ k e₀ (Q₂ x) := by
    have h := mark_eq a₂ z₂ hne₂ c₂ hcp k e₀ e₂ (fun y=>by
      rw [he₂,he₀]
      apply Prod.ext
      · exact (hPad y).1
      · exact (hPad y).2.1)
      (fun y=>by rw [he₂]; exact (hPad y).2.2) x
    rw [h,hRootc,hSpc]
    rfl
  have hRootRead (x : W₁) : peek a₁ (E x)=
      VisitRootMomentumInverse.initialMomentumAt C.frame C.p1 ((2*t,x.1),peek a₁ x) :=
    congrArg Prod.snd ((hEread x).trans (he₀ x.1 (peek a₁ x)))
  have hMap := V0808GainRootKept.actual_post C hn ht Λ ζ hs hq k hk hkp hLaw E
    hE.continuous.measurable hRootRead hX hSp
  change ν₁.map Q₁=ν₂.map Q₂ at hMap
  have hν₁' : ν₁=densityLaw m₁ f₁ := hν₁
  have hν₂' : ν₂=densityLaw m₂ g₂ := hν₂
  rw [hν₁',hν₂'] at hMap
  have hN (i : Fin d) : C1Poly (N i) := c1poly_linear (innerSL ℝ ((std (I:=Fin d)) i)) hMark
  have hR (i : Fin d) : Continuous (R i) :=
    (((ContinuousLinearMap.apply ℝ ℝ ((std (I:=Fin d)) i)).continuous.comp
      (hJ.fderiv_right (m:=1) (by norm_num)).continuous).comp (tupleCenter t).continuous).neg
  have hRP (i : Fin d) : VisitHardPolynomialInputs.Poly (R i) :=
    poly_pre (poly_linear (-(ContinuousLinearMap.apply ℝ ℝ ((std (I:=Fin d)) i))) hJP)
      (tupleCenter t).lipschitzWith
  obtain ⟨hf₁p,_,B,hB,hLog₁⟩ := VisitTerminalBetaTameLogGradient.actual f₁ hT₁
  have hG₁ : VisitHardPolynomialInputs.Poly (fderiv ℝ (Real.log ∘ f₁)) :=
    ⟨B,hB,1,fun y=>by simpa only [pow_one] using hLog₁ y⟩
  have h := cross_pair m₁ m₂ f₁ r₁ g₂ r₂ v₁ v₂ Q₁ Q₂ N R hf₁ hf₁p hf₂ hf₂p
    hR₁ hR₁p hR₂ hR₂p (fun i=>(hN i).1) hR
    (fun i y=>hR₁q _ y) (fun i y=>hR₂q _ y) hQeq hm₁ hm₂ hMap
    (fun i=>poly_linear (ContinuousLinearMap.apply ℝ ℝ (v₁ i)) hG₁)
    (fun i=>poly_linear (ContinuousLinearMap.apply ℝ ℝ (v₂ i)) hLog₂)
    (fun i=>poly_pre (hN i).2.1 Q₁.lipschitzWith) (fun i=>poly_pre (hN i).2.1 Q₂.lipschitzWith)
    (fun i=>poly_pre (poly_linear (ContinuousLinearMap.apply ℝ ℝ (Q₁ (v₁ i))) (hN i).2.2) Q₁.lipschitzWith)
    (fun i=>poly_pre (poly_linear (ContinuousLinearMap.apply ℝ ℝ (Q₂ (v₂ i))) (hN i).2.2) Q₂.lipschitzWith)
    (fun i=>poly_pre (hRP i) Q₁.lipschitzWith) (fun i=>poly_pre (hRP i) Q₂.lipschitzWith)
  rw [hMean,hν₁',hν₂']
  simp_rw [real_inner_smul_right]
  rw [integral_const_mul,integral_const_mul]
  simp_rw [expand,hMark₁,hMark₂]
  exact congrArg (fun x : ℝ=>β⁻¹*x) h


def zeroPair {h : ℕ} (D : Inputs d) (ζ : Reduction D.C.p (h+1))
    (E : State d (M D.C.p h)≃State d (M D.C.p h)) (c : Fin (M D.C.p h)→ℝ)
    (t s q : ℝ) : ℝ :=
  let k := likelihood D.C D.depth D.ξ D.hist D.step q
  let Λ := phaseLaw D.C.frame D.depth D.ξ D.hist (D.step+1)
  letI := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
  let ζ₀ := scaledReduction ζ zeroScale
  let b := column ζ₀ s q
  let g := obs E (raw k b)
  let r := ref (prior D.C) (1-t^2) (lift c).adjoint
  let L := fun y=>Real.log (g y/r y)
  ∫ y,⟪spatial L y,(precisionGain q)⁻¹ • Z k b E y⟫_ℝ ∂observed Λ ζ₀ s q rfl E

/-- Exactly the branch consumed by full_tree and the outer Av.
Replace only the frozen pair used to realize the original numerical
length, as in TimeSampledLiteralRate.derivative; the padded count and
the old history/phase/likelihood are unchanged. -/
theorem actual_av {h : ℕ} (D : Inputs d)
    (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (ζ : Reduction D.C.p (h+1))
    (E : State d (M D.C.p h)≃State d (M D.C.p h)) (c : Fin (M D.C.p h)→ℝ)
    (hm : RootMaterial D.C E c t) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hX : ∀x,(E x).1=x.1)
    (hSp : ∀x,peek (Fin.last (physicalCount D.C.p h+size D.C.p h)) (E x)=
      peek (Fin.last (physicalCount D.C.p h+size D.C.p h)) x) :
    ∀ᵐ s ∂law d D.step,
      (∫ q,zeroPair D ζ E c t s q ∂bracketMeasure D.C.L)=V0808TimeOriginalPrefix.F D t s := by
  have hS : ∀ᵐ s ∂law d D.step,s∈Ioo lo hi := by
    rw [law_eq_density,ae_withDensity_iff density_measurable.ennreal_ofReal]
    apply ae_of_all
    intro s hs
    by_contra h
    simp [density,h] at hs
  filter_upwards [hS] with s hs
  obtain ⟨g,hg⟩ := V0903QuantitativeLengthRealize.realize hs
  let D' : Inputs d := {D with g₁:=g,g₂:=0}
  have hCount : D'.count=D.count := by
    simp only [Inputs.count,VisitActualMixedGainTape.paddedRows_length,D']
  have hn : 0<D'.count := by
    rw [Inputs.count,VisitActualMixedGainTape.paddedRows_length]
    omega
  have hs' : s∈Icc (0:ℝ) (1/16) :=
    ⟨(by norm_num : (0:ℝ)≤1/32).trans hs.1.le,hs.2.le⟩
  unfold V0808TimeOriginalPrefix.F
  apply V0808GainStarZeroAnchorInputs.bracket
  intro q hq
  have h := actual D' hn hξ hpaths ζ ht hs' hg hq E c hm hE hI hX hSp
  change zeroPair D ζ E c t s q=V0808TimeSampledLiteralRate.mean D' D'.count (t,(s,q)) at h
  rw [hCount] at h
  exact h


/-- The same root integral written with the article's original normalized marked score. -/
theorem zeroPair_native {h : ℕ} (D : Inputs d) (ζ : Reduction D.C.p (h+1))
    (E : State d (M D.C.p h)≃State d (M D.C.p h)) (c : Fin (M D.C.p h)→ℝ)
    (t s q : ℝ) (hq : 10≤q) :
    let k := likelihood D.C D.depth D.ξ D.hist D.step q
    let Λ := phaseLaw D.C.frame D.depth D.ξ D.hist (D.step+1)
    letI := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
    let ζ₀ := scaledReduction ζ zeroScale
    let b := column ζ₀ s q
    let L := fun y=>Real.log (obs E (raw k b) y/ref (prior D.C) (1-t^2) (lift c).adjoint y)
    zeroPair D ζ E c t s q=(∫ y,⟪dx (fderiv ℝ L y),observedMark k q b E y⟫_ℝ
      ∂observed Λ ζ₀ s q rfl E) := by
  intro k Λ ζ₀ b L
  have hβ : precisionGain q ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos (by linarith : 0<q) (by linarith : 0<1+q))).ne'
  unfold zeroPair
  apply integral_congr_ae
  apply ae_of_all
  intro y
  change ⟪dx (fderiv ℝ L y),(precisionGain q)⁻¹ • Z k b E y⟫_ℝ=_
  rw [raw_normalized k b E y q hβ,smul_smul,inv_mul_cancel₀ hβ,one_smul]

end
end ColdStartV13.V0808GainRootTimeAnchor
#assert_standard_axioms ColdStartV13.V0808GainRootTimeAnchor.output_exact
#assert_standard_axioms ColdStartV13.V0808GainRootTimeAnchor.padded_analytic
#assert_standard_axioms ColdStartV13.V0808GainRootTimeAnchor.actual
#assert_standard_axioms ColdStartV13.V0808GainRootTimeAnchor.actual_av
#assert_standard_axioms ColdStartV13.V0808GainRootTimeAnchor.zeroPair_native
