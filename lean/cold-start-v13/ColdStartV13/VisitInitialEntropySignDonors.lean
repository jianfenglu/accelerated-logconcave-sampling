import ColdStartV13.VisitInitialEntropyPhaseUnique
import ColdStartV13.VisitActualUniformGainLikelihood
import ColdStartV13.VisitNativeAncestralDensity
import ColdStartV13.VisitInitialRawLikelihoodUnique
import ColdStartV13.VisitInitialEntropyMean
import ColdStartV13.VisitInitialEntropyActualFTC
import ColdStartV13.VisitInitialFittedForceMean
import ColdStartV13.VisitInitialSignedExpectationFubini
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitActualCurvePositive
import ColdStartV13.VisitInitialNeumannDyadic
import ColdStartV13.VisitGaussianDirection
import ColdStartV13.VisitInitialSignedActualPair
import ColdStartV13.VisitInitialActualForceAffine
import ColdStartV13.VisitInitialNativeMarkPairMoment
import ColdStartV13.VisitInitialRawForceContinuity
import ColdStartV13.VisitInitialRawForceIntegrable
import ColdStartV13.VisitInitialActualSignedForceExpectation
import ColdStartV13.VisitInitialActualContractionIntegrable
import ColdStartV13.VisitInitialActualSignedRemainder
import ColdStartV13.VisitInitialSignedForceArithmetic

namespace ColdStartV13.VisitInitialEntropyRawLikelihood
open Set MeasureTheory ProbabilityTheory WithLp ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitActualMovingGainLikelihood ColdStartV13.VisitMovingGainScore
open ColdStartV13.VisitComplementDensity ColdStartV13.VisitRawFullDensity
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitGaussianArrayLikelihood
open scoped ENNReal
noncomputable section

variable {d : ℕ}
local notation "X" => Space d

/-- Bind any positive C² version of the literal scheduled retained phase
likelihood to the original native raw Haar law. In particular this works
for the joint-time choice and for the original finite-p signed witness. -/
theorem actual {grid rows : ℕ} {q L : ℝ} (F : Frame rows q L X) (depth : ℕ)
    {ξ : ℝ} (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ)
    (hg : 1≤grid) (g₁ g₂ : ℝ) (paths : Fin nw→List (Edge grid)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {p : ℝ} (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y)
    (hK : (momentumObservedLaw (phaseLaw F depth ξ history (jstep+1))
      (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let b := observedColumn (spareCompletion (reduced (paddedCoeff grid H nw g₁ g₂) ζ))
      (Fin.last n) (precisionGain p)
    rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p=densityLaw (vol d (n+1)) (raw k b) := by
  intro n b
  obtain ⟨k',hk',hk'P,hK',hGain⟩ := actual_uniform_gain_likelihood (grid:=grid) F depth hξ history jstep hp
  have he := phase_unique k' k hk'.continuous hk.continuous
    (fun y=>(hk'P y).le) (fun y=>(hkP y).le) (hK'.symm.trans hK)
  subst k'
  have hG := hGain H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁
  let S := fun y : State d (n+1)=>k (readL b y)
  have hG' : rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p=
      densityLaw ((stdGaussian X).prod (stdGaussian (ArraySpace (n+1) d))) S := hG
  exact hG'.trans (fixed_ambient_density S (hk.comp (readL b).contDiff) (fun y=>hkP _)).1

#print axioms phase_unique
#print axioms actual
end
end ColdStartV13.VisitInitialEntropyRawLikelihood


namespace ColdStartV13.VisitInitialEntropyScoreMoment
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitInitialReferencePrices
open ColdStartV13.VisitActualMovingChartControls ColdStartV13.VisitMovingChartControls
open ColdStartV13.VisitMovingRelativeNativeScore ColdStartV13.VisitRelativePairUniform
open ColdStartV13.VisitInitialPhysicalFields ColdStartV13.VisitInitialEntropyIBP
open ColdStartV13.VisitFullArrayChart ColdStartV13.VisitPricedObservedScore ColdStartV13.VisitRawLogPrice
open ColdStartV13.VisitDensityRatioCalculus ColdStartV13.VisitTestedScorePrice
open ColdStartV13.VisitNativeObservedMoment ColdStartV13.VisitInitialEntropyMaterial
open ColdStartV13.FisherHeatPointwise ColdStartV13.RelativeDeBruijn ColdStartV13.ExponentialSquareMoment
noncomputable section

variable {d n : ℕ}
local notation "X" => Space d
local notation "E" => State d n

/-- True observed entropy score action is integrable, and its Bochner
expectation is exactly the same score action on the original raw input
without a change of test, output position, or finite-precision law. -/
theorem actual (P : Measure X) [IsProbabilityMeasure P]
    (R : X→L[ℝ]ArraySpace n d) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (T : ℝ×E→E) (e : ℝ→E≃E)
    (hc : Controls (fun s : IntTime=>e s.val) (fun s=>vel T s.val))
    (f : E→ℝ) (hf : RatioTwo f) (hm : HasMoment (densityLaw (vol d n) f)) (t : ℝ) (ht : t∈IntTime) :
    let μ := densityLaw (vol d n) f
    let V := fun y=>adv T (e t) t y-initVel (logDensity P (1-t^2)) R t y
    let L := fun y=>Real.log (obs (e t) f y / rdens P R t y)
    let K := fun y=>fderiv ℝ L y (V y)
    Integrable (fun y=>K (e t y)) μ ∧
      (∫ y,K y ∂μ.map (e t))=(∫ y,K (e t y) ∂μ) := by
  intro μ V L K
  let m := vol d n
  let : m.IsAddHaarMeasure := by dsimp [m,vol]; infer_instance
  let i : IntTime := ⟨t,ht⟩
  let p := obs (e t) f
  let q := rdens P R t
  have hLaw := positive_C2_density_of_chart m (e t) (hc.sm i) (hc.invsm i) f hf.smooth hf.pos
  have hden : μ.map (e t)=densityLaw m p := hLaw.1
  obtain ⟨Kl,hKl⟩ := hc.bilip
  have hMo : HasMoment (μ.map (e t)) := map_lipschitz (hKl i).1 hm
  have hM : HasMoment (densityLaw m p) := hden ▸ hMo
  let : IsFiniteMeasure (densityLaw m p) := finite_of_moment hM
  have hqq : RatioTwo q := reference_ratio P (positive (w i)) (t • R.adjoint)
  have hprice := hc.price i
  have hObs := priced_observed_score (e t) hprice.1 hprice.2 (hc.invsm i) f
    (hf.smooth.differentiable (by norm_num)) hf.pos (ratio_jet hf)
  obtain ⟨_,hJ⟩ := fields P R hR (fun s : IntTime=>e s.val) (fun s=>vel T s.val) hc f hf
  have hTest := tested m p q V (hLaw.2.1.of_le (by norm_num)) (hqq.smooth.of_le (by norm_num))
    hLaw.2.2 hqq.pos hObs (ratio_jet hqq) (hJ i).2.1 hM
  have hK : Integrable K (μ.map (e t)) := hden.symm ▸ hTest.2.1
  have hmC : Measurable (e t) := (hc.sm i).continuous.measurable
  exact ⟨(integrable_map_measure hK.aestronglyMeasurable hmC.aemeasurable).mp hK,
    integral_map hmC.aemeasurable hK.aestronglyMeasurable⟩

#print axioms actual
end
end ColdStartV13.VisitInitialEntropyScoreMoment


namespace ColdStartV13.VisitInitialEntropyLeadingMoment
open Set Finset MeasureTheory ProbabilityTheory Polynomial InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitInitialFittedForceMean ColdStartV13.VisitInitialSignedExpectationFubini
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.VisitInitialFibreMarkedEnergy ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitGrid ColdStartV13.Quadrature ColdStartV13.QuadratureFit
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
noncomputable section
variable {d n m : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "E" => State d n
local notation "J" => Icc (0:ℝ) (1/2)

/-- The full leading force difference is integrable both on the actual time–raw product and on every fixed native raw slice. -/
theorem actual (μ : Measure E) [IsFiniteMeasure μ] (F : Frame m q L X) (hm : 1≤m)
    (R : X→L[ℝ]ArraySpace n d) (z : E→X)
    (hj : Integrable (fun a : ℝ×E=>inner ℝ (z a.2) (Fout F a.1 a.2.1 (R.adjoint a.2.2)))
      ((volume.restrict (Ioc (0:ℝ) (1/2))).prod μ))
    (hn : ∀t∈J,Integrable (fun y=>inner ℝ (z y) (Fout F t y.1 (R.adjoint y.2))) μ) :
    let out := fun t (y : E)=>inner ℝ (z y) (Fout F t y.1 (R.adjoint y.2))
    let fit := fun t (y : E)=>inner ℝ (z y) (fitted F hm t y.1 (R.adjoint y.2))
    Integrable (fun a : ℝ×E=>out a.1 a.2-fit a.1 a.2) ((volume.restrict (Ioc (0:ℝ) (1/2))).prod μ) ∧
      (∀ t∈J,Integrable (fun y=>out t y-fit t y) μ) ∧
      IntervalIntegrable (fun t=>∫ y,out t y-fit t y ∂μ) volume 0 (1/2) := by
  intro out fit
  let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) (1/2))
  let P := fun (j : Clock m) t=>(cardPoly m hm j).eval (2*t)
  let C := fun (j : Clock m) (y : E)=>inner ℝ (z y) (QF F y.1 (R.adjoint y.2) j)
  have hNode (j : ℕ) : node ((2^m)^2) j/2∈J := by
    unfold node
    exact ⟨by linarith [Real.cos_le_one (angle ((2^m)^2) j)],
      by linarith [Real.neg_one_le_cos (angle ((2^m)^2) j)]⟩
  have hQ (j : Clock m) : Integrable (C j) μ := by
    have h := hn (node ((2^m)^2) j/2) (hNode j)
    exact h.congr (ae_of_all _ (fun y=>congrArg (inner ℝ (z y)) (actual_node_force F y.1 (R.adjoint y.2) j)))
  have hP (j : Clock m) : Integrable (P j) ν := by
    have hh : Continuous (P j) := (cardPoly m hm j).continuous.comp (continuous_const.mul continuous_id)
    exact (hh.intervalIntegrable (μ:=volume) 0 (1/2)).1
  have hFit : Integrable (Function.uncurry fit) (ν.prod μ) := by
    have h := integrable_finsetSum (Finset.univ : Finset (Clock m)) (fun j _=>(hP j).mul_prod (hQ j))
    refine h.congr (ae_of_all _ fun a=>?_ )
    simp [Function.uncurry,fit,fitted,inner_sum,real_inner_smul_right,P,C,QF]
  have hProd : Integrable (fun a : ℝ×E=>out a.1 a.2-fit a.1 a.2) (ν.prod μ) := hj.sub hFit
  have hFitSlice (t : ℝ) : Integrable (fit t) μ := by
    have h := integrable_finsetSum (Finset.univ : Finset (Clock m))
      (fun j _=>(hQ j).const_mul (P j t))
    refine h.congr (ae_of_all _ fun y=>?_ )
    simp [fit,fitted,inner_sum,real_inner_smul_right,P,C,QF]
  refine ⟨hProd,fun t ht=>(hn t ht).sub (hFitSlice t),?_⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ)≤1/2)]
  exact hProd.integral_prod_left

#print axioms actual
end
end ColdStartV13.VisitInitialEntropyLeadingMoment


namespace ColdStartV13.VisitInitialEntropySignedError
open Set MeasureTheory
open scoped ENNReal
noncomputable section

variable {E : Type*} [MeasurableSpace E]

/-- Keep the sign on both expectations. Dominate only their difference
by the exact absolutely marked lag charge on the original raw law. -/
theorem actual (μ : Measure E) (F G : ℝ→E→ℝ) (A Q e : ℝ)
    (hF : ∀ t∈Ioo (0:ℝ) (1/2),Integrable (F t) μ)
    (hG : ∀ t∈Ioo (0:ℝ) (1/2),Integrable (G t) μ)
    (hF' : IntervalIntegrable (fun t=>∫ y,F t y ∂μ) volume 0 (1/2))
    (hG' : IntervalIntegrable (fun t=>∫ y,G t y ∂μ) volume 0 (1/2))
    (hA : A=∫ t in (0:ℝ)..(1/2),∫ y,F t y ∂μ)
    (hQ : |(∫ t in (0:ℝ)..(1/2),∫ y,G t y ∂μ)-Q|≤e)
    (H : ℝ→E→ℝ≥0∞)
    (hH : ∀ t∈Ioo (0:ℝ) (1/2),∀y,H t y=ENNReal.ofReal |F t y-G t y|) :
    ENNReal.ofReal |A-Q|≤
      (∫⁻ t in Ioc (0:ℝ) (1/2),∫⁻ y,H t y ∂μ)+ENNReal.ofReal e := by
  let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) (1/2))
  let f := fun t=>∫ y,F t y ∂μ
  let g := fun t=>∫ y,G t y ∂μ
  let b := ∫ t in (0:ℝ)..(1/2),g t
  have hA' : A=∫ t in (0:ℝ)..(1/2),f t := hA
  have hQ' : |b-Q|≤e := hQ
  have hle : (0:ℝ)≤1/2 := by norm_num
  have hab : A-b=∫ t,(f-g) t ∂ν := by
    rw [hA',show b=∫ t in (0:ℝ)..(1/2),g t from rfl,
      ←intervalIntegral.integral_sub hF' hG',intervalIntegral.integral_of_le hle]
    rfl
  have hInt : Integrable (f-g) ν := (hF'.sub hG').1
  have hN : Integrable (fun t=>|(f-g) t|) ν := hInt.abs
  have hae : ∀ᵐ t ∂ν,t∈Ioo (0:ℝ) (1/2) := by
    dsimp [ν]
    rw [←Measure.restrict_congr_set (μ:=volume) (Ioo_ae_eq_Ioc (a:=(0:ℝ)) (b:=(1/2:ℝ)))]
    exact ae_restrict_mem measurableSet_Ioo
  have hbnd : ENNReal.ofReal |A-b|≤(∫⁻ t,∫⁻ y,H t y ∂μ ∂ν) := by
    rw [hab]
    refine (ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs (μ:=ν))).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hN (ae_of_all _ fun t=>abs_nonneg _)]
    apply lintegral_mono_ae
    filter_upwards [hae] with t ht
    have hfg : (f-g) t=∫ y,F t y-G t y ∂μ := (integral_sub (hF t ht) (hG t ht)).symm
    rw [hfg]
    refine (ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs (μ:=μ))).trans ?_
    have hAμ : Integrable (fun y=>|F t y-G t y|) μ := ((hF t ht).sub (hG t ht)).abs
    rw [ofReal_integral_eq_lintegral_ofReal hAμ (ae_of_all _ fun y=>abs_nonneg _)]
    exact le_of_eq (lintegral_congr (fun y=>(hH t ht y).symm))
  calc
    _ ≤ ENNReal.ofReal (|A-b|+|b-Q|) := ENNReal.ofReal_le_ofReal (abs_sub_le A b Q)
    _ = ENNReal.ofReal |A-b|+ENNReal.ofReal |b-Q| :=
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ _ := add_le_add hbnd (ENNReal.ofReal_le_ofReal hQ')

#print axioms actual
end
end ColdStartV13.VisitInitialEntropySignedError


namespace ColdStartV13.VisitInitialEntropySelectedBounds
open Set MeasureTheory Filter
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitPrecisionAverage
open ColdStartV13.OuterTableColumns ColdStartV13.VisitOuterArithmetic
open scoped ENNReal
noncomputable section

variable {d : ℕ}

theorem dimension (C : Data d) : d≤(2:ℕ)^C.L := by
  have hN : (d:ℝ)≤Precision.size d C.eps :=
    (le_max_left (d:ℝ) C.eps⁻¹).trans (le_max_left _ _)
  have hW : (d:ℝ)≤Precision.W C.k :=
    hN.trans (Precision.selected_fit C.A (Precision.size d C.eps)).2
  have hD : d≤C.k^(C.k^2) := by
    unfold Precision.W at hW
    exact_mod_cast hW
  have hA : 1≤C.A := by have := C.hA; omega
  calc
    _ ≤ C.k^(C.k^2) := hD
    _ = ((2:ℕ)^C.s)^(C.k^2) := rfl
    _ = (2:ℕ)^(C.s*(C.k^2)) := (pow_mul (2:ℕ) _ _).symm
    _ ≤ (2:ℕ)^C.L := by
      apply Nat.pow_le_pow_right (by decide)
      unfold Data.L Precision.bits
      rw [←Nat.mul_assoc,Nat.mul_comm (C.k^2) C.s]
      have h := Nat.mul_le_mul_left (C.s*C.k^2) hA
      simpa only [Nat.mul_one] using h

theorem precision (C : Data d) : ∀ᵐ w ∂bracketMeasure C.L,
    10≤w ∧ w≤100*(C.L:ℝ)+10 ∧ max 10 w=w := by
  filter_upwards [VisitActualCurvePositive.bracket_support (C.L:ℝ)] with w hw
  exact ⟨hw.1.le,by simpa only [endPoint,add_comm] using hw.2,max_eq_right hw.1.le⟩

theorem remainder (C : Data d) (g₁ g₂ : ℝ) (T : ℝ≥0∞)
    (hT : ENNReal.ofReal (Precision.ε₀ C.A C.k)^2≤T) :
    ENNReal.ofReal ((sampleLength (1/16) g₁ g₂)^2*(Precision.ε₀ C.A C.k)^4) ≤
      ENNReal.ofReal (Real.sqrt C.a)*T := by
  have hA : 90≤C.A := by have := C.hA; omega
  have he : 0≤Precision.ε₀ C.A C.k := (Precision.ε₀_pos (by have := C.k16;omega)).le
  obtain ⟨hs,hs'⟩ := VisitGaussianDirection.sampleLength_small g₁ g₂
  have hx : (sampleLength (1/16) g₁ g₂)^2≤1 := pow_le_one₀ hs (hs'.trans (by norm_num))
  have h4 := VisitInitialNeumannDyadic.absorb_floor hA C.k16 rfl C.cut
    (T:=(Precision.ε₀ C.A C.k)^2) le_rfl
  calc
    _ ≤ ENNReal.ofReal ((Precision.ε₀ C.A C.k)^4) := ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_left (by positivity) hx)
    _ ≤ ENNReal.ofReal (Real.sqrt C.a*(Precision.ε₀ C.A C.k)^2) := ENNReal.ofReal_le_ofReal h4
    _ = ENNReal.ofReal (Real.sqrt C.a)*ENNReal.ofReal (Precision.ε₀ C.A C.k)^2 := by
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),ENNReal.ofReal_pow he]
    _ ≤ _ := by gcongr

#print axioms dimension
#print axioms precision
#print axioms remainder
end
end ColdStartV13.VisitInitialEntropySelectedBounds


namespace ColdStartV13.VisitInitialActualSignedLeadingWitness
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp InnerProductSpace
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.VisitInitialRawMarkDerivative ColdStartV13.VisitRawFullDensity
open ColdStartV13.VisitInitialPositionCotangent ColdStartV13.VisitInitialReferencePDE
open ColdStartV13.VisitInitialActualForceAffine ColdStartV13.VisitInitialActualPairScoreRejoin
open ColdStartV13.VisitInitialRawLikelihoodUnique ColdStartV13.VisitInitialActualRawMarkPrice
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitInitialPhysicalPrefix
open ColdStartV13.VisitInitialCanonicalTail
open ColdStartV13.VisitInitialActualSignedRemainder
open ColdStartV13.VisitInitialOutputMarkedEnergy ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitActualMovingChartControls ColdStartV13.VisitMovingChartControls
open ColdStartV13.VisitInitialPhysicalFields ColdStartV13.VisitRelativePairAdjoint
open ColdStartV13.VisitEulerianDensityPair ColdStartV13.VisitFiniteSparePair
open ColdStartV13.VisitDensityRatioCalculus ColdStartV13.VisitNativeObservedMoment
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitActualMixedArrayDensity ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GibbsCurvature ColdStartV13.FisherHeatPointwise ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitInitialSignedPairFTC ColdStartV13.ExponentialSquareMoment
open ColdStartV13.GainActualForwardClock
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- Original signed initial leading force term equals the signed
native derivative of the true C* pairing up to the strictly
priced epsilon0^4 Neumann remainder with its original coefficient.
The per-history, finite-p law stays fixed under the entire clock. -/
theorem actual {A K s : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K) (hDim : d≤(2:ℕ)^(Precision.bits A K s))
    {U : X→ℝ} {κ : ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hmode : ∀x,U x₀≤U x) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge (s*A))) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows (s*A) H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) (hζZ : ζ ⟨0,by simp [paddedRows]⟩=1) {p : ℝ} (hp : 10≤p)
    (hpMax : p≤100*(Precision.bits A K s:ℝ)+10) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hg := (scheduled_row_inputs hA hK hdy hCut).1
    let n := (paddedRows (s*A) H nw g₁ g₂).length
    let M := State d (n+1)
    let R := lift (d:=d) (basis (0 : Fin (n+1)))
    let T := chartT F hg R
    let μ := rawLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ p
    let P := gibbs (scaledPotential U (Precision.a A K))
    let α := coeff (paddedCoeff (s*A) H nw g₁ g₂) ζ p
    let b := observedColumn (spareCompletion
      (reduced (paddedCoeff (s*A) H nw g₁ g₂) ζ)) (Fin.last n) (precisionGain p)
    let sl := sampleLength (1/16) g₁ g₂
    ∃ e : ℝ→M≃M,∃ f : M→ℝ,∃ k : Joint X→ℝ,
      ContDiff ℝ 2 k ∧ (∀ y,0<k y) ∧
      RatioTwo f ∧ μ=densityLaw (vol d (n+1)) f ∧ μ=densityLaw (vol d (n+1)) (raw k b) ∧
      (∀r∈IntTime,∀y,e r y=T (r,y)) ∧
      let L := fun y : ℝ×M=>Real.log (obs (e y.1) f y.2)-Real.log (rdens P R y.1 y.2)
      let B := fun r=>initVel (logDensity P (1-r^2)) R r
      let V := fun r y=>adv T (e r) r y-B r y
      let law := fun r=>μ.map (fun y=>T (r,y))
      let D := fun r=>∫ y,∑ i : Fin d,post (rdens P R r) (slice L r) (B r) (V r)
        (Xdir n i) 0 (α • Sdir n i) 0 y ∂law r
      |sl*(∫ r in (0:ℝ)..(1/2),∫ y,inner ℝ (rawZ k p b y)
          (Fout F r y.1 (R.adjoint y.2)-fitted F hg r y.1 (R.adjoint y.2)) ∂μ)-
         sl*(∫ r in (0:ℝ)..(1/2),(initialCDF (s*A) r-r)*D r)|≤
        sl^2*(Precision.ε₀ A K)^4 := by
  intro F hg n M R T μ P α b sl
  let Λ := phaseLaw F depth ξ history (jstep+1)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable
    (Precision.a_pos (A:=A) (K:=K) (by omega : 1≤K))
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hSC hU.continuous x₀ hmode))
  obtain ⟨e,f,hf,hμ,he,_,hSigned⟩ := VisitInitialSignedActualPair.actual hA hK hdy hCut
    hk hSC hU hLip x₀ hmode depth hξ history jstep H nw time g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  obtain ⟨k,hkC,hkP,hKlaw,hAff⟩ := VisitInitialActualForceAffine.actual hA hK hdy hCut
    hk hSC hU hLip x₀ hmode depth hξ history jstep H nw time g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hζZ hp e f hf hμ he
  obtain ⟨k',hk'C,hk'P,hKlaw',hScore⟩ := VisitInitialActualPairScoreRejoin.actual hA hK hdy hCut
    hk hSC hU hLip x₀ hmode depth hξ history jstep H nw time g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp e f hf hμ he
  have hb : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X :=
    actual_mixed_observed_isometry (d:=d) H nw hg g₁ g₂ ζ hζ₀ hζ₁ hp
  have hkEq := VisitInitialRawLikelihoodUnique.actual b hb k' k hk'C hkC hk'P hkP (hKlaw'.symm.trans hKlaw)
  subst k'
  have hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit (0:Fin (n+1)))
  have hμ' : μ=densityLaw (vol d (n+1)) f := hμ
  have hKlawF : densityLaw (vol d (n+1)) f=densityLaw (vol d (n+1)) (raw k b) := hμ.symm.trans hKlaw
  have hM : HasMoment μ := actual_raw_moment F depth hξ history jstep H nw time hg g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp
  have hM' : HasMoment (densityLaw (vol d (n+1)) f) := hμ' ▸ hM
  let : IsFiniteMeasure μ := finite_of_moment hM
  obtain ⟨hz,hB₀⟩ := VisitInitialActualRawMarkPrice.actual (grid:=s*A) (H:=H) (nw:=nw)
    g₁ g₂ hg ζ hζ₀ hζ₁ hp k hkC hkP P f hf hKlawF
  obtain ⟨hFC,hFF⟩ := VisitInitialRawForceContinuity.actual hA hK hdy hCut
    hk hSC hU hLip x₀ hmode R hR e he
  obtain ⟨hFP,hFN,hFE⟩ := VisitInitialRawForceIntegrable.actual μ hM F R k p b hz hFC hFF
  have hFubini := VisitInitialActualSignedForceExpectation.actual μ F hg R (rawZ k p b) hFP hFN hFE
  let z := rawZ k p b
  let XF := fun r : ℝ=>∫ y,inner ℝ (z y) (Fout F r y.1 (R.adjoint y.2)) ∂μ
  let G := fun r : ℝ=>∫ y : M,contraction (sourceQ Λ p (rawRead b y)) (canonicalRootK
    (fderiv ℝ (B F r y.1) (R.adjoint y.2)-1)
    (fderiv ℝ (fun x=>B F r x (R.adjoint y.2)) y.1)) ∂μ
  let L := fun y : ℝ×M=>Real.log (obs (e y.1) f y.2)-Real.log (rdens P R y.1 y.2)
  let Pair := fun r=>∫ y,inner ℝ (VisitFiniteSparePair.U (slice L r) y) (Z (slice L r) α y) ∂μ.map (fun y=>T (r,y))
  let k₀ := (∫ y,∑i : Fin d,(z y) i*posScore (raw k b) (rdens P R 0) y (basisDir i) ∂μ)-
    ∫ y,inner ℝ (z y) (F.force 1 y.1) ∂μ
  have hXF : IntervalIntegrable XF volume 0 (1/2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ)≤1/2)]
    exact hFP.integral_prod_left
  have hG : IntervalIntegrable G volume 0 (1/2) :=
    (VisitInitialActualContractionIntegrable.actual hA hK hdy hCut
      hk hSC hU hLip x₀ hmode depth hξ history jstep H nw time g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp).2
  have hRisk : |signedFejer (s*A) G|≤(Precision.ε₀ A K)^4 :=
    VisitInitialActualSignedRemainder.actual hA hK hdy hCut hDim hk hSC hU hLip x₀ hmode depth hξ
      history jstep H nw time g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hp hpMax
  have hRControls := VisitActualMovingChartControls.actual hA hK hdy hCut hk hSC hU hLip x₀ hmode R hR
    (fun t=>e t.val) (fun t=>he t.val t.property)
  have hMap : ∀ r∈IntTime,μ.map (fun y=>T (r,y))=μ.map (e r) := by
    intro r hr
    rw [show (fun y=>T (r,y))=⇑(e r) from (funext (he r hr)).symm]
  have hPure₀ : Integrable (fun y=>∑i : Fin d,(z y) i*posScore (raw k b) (rdens P R 0) y (basisDir i)) μ := by
    simpa only [posScore,sub_apply] using
      VisitInitialRawPairIntegrable.baseline μ hM z hz _ hB₀
  have hF₀ : Integrable (fun y=>inner ℝ (z y) (F.force 1 y.1)) μ := by
    simpa [Fout] using hFN 0 (by norm_num)
  have hAffine (t : ℝ) (ht : t∈Ioo (0:ℝ) (1/2)) : Pair t=XF t+sl*G t+k₀ := by
    let v := fun y : M=>Fout F t y.1 (R.adjoint y.2)
    let v₀ := fun y : M=>F.force 1 y.1
    let U₀ := fun y : M=>WithLp.toLp 2 (fun i : Fin d=>posScore (raw k b) (rdens P R 0) y (basisDir i))
    let U₁ := fun y : M=>VisitFiniteSparePair.U (slice L t) (e t y)
    have hRadius : 0<1-t^2 := by nlinarith [mul_pos ht.1 (sub_pos.mpr ht.2)]
    have hScoreZ (y : M) : Z (slice L t) α (e t y)=rawZ k p b y := (hScore t ht y).2
    have hU₁ := VisitInitialRawPairIntegrable.actual P R t hRadius (e t)
      (hRControls.price ⟨t,ht⟩).1 (hRControls.price ⟨t,ht⟩).2 (hRControls.invsm ⟨t,ht⟩)
      f hf hM' k b p α hScoreZ
    have hU₁' : Integrable (fun y=>inner ℝ (z y) (U₁ y)) μ := by
      rw [hμ']
      refine hU₁.1.congr (ae_of_all _ fun y=>?_ )
      simp only [PiLp.inner_apply,Real.inner_apply,z,U₁]; rfl
    have hU₀' : Integrable (fun y=>inner ℝ (z y) (U₀ y)) μ := by
      simpa only [PiLp.inner_apply,Real.inner_apply,U₀] using hPure₀
    have hRest := VisitInitialForceAffineIntegral.actual μ z U₁ U₀ v v₀
      (fun y : M=>contraction (sourceQ Λ p (rawRead b y)) (canonicalRootK
        (fderiv ℝ (B F t y.1) (R.adjoint y.2)-1)
        (fderiv ℝ (fun x=>B F t x (R.adjoint y.2)) y.1))) sl hU₁' hU₀'
      (hFN t ⟨ht.1.le,ht.2.le⟩) hF₀ (hAff t ht)
    have hPull : Pair t=∫ y,inner ℝ (z y) (U₁ y) ∂μ := by
      unfold Pair
      rw [hMap t ht,hμ']
      exact hU₁.2
    rw [hPull]
    simpa only [PiLp.inner_apply,Real.inner_apply,U₀,XF,G,k₀,v,v₀] using hRest
  refine ⟨e,f,k,hkC,hkP,hf,hμ,hKlaw,he,?_⟩
  dsimp only
  change |sl*(∫ r in (0:ℝ)..(1/2),∫ y,inner ℝ (z y)
      (Fout F r y.1 (R.adjoint y.2)-fitted F hg r y.1 (R.adjoint y.2)) ∂μ)-
      sl*(∫ r in (0:ℝ)..(1/2),(initialCDF (s*A) r-r)*
        (∫ y,∑ i : Fin d,post (rdens P R r) (slice L r)
          (initVel (logDensity P (1-r^2)) R r)
          (fun y=>adv T (e r) r y-initVel (logDensity P (1-r^2)) R r y)
          (Xdir n i) 0 (α • Sdir n i) 0 y ∂μ.map (fun y=>T (r,y))))|≤sl^2*(Precision.ε₀ A K)^4
  have hFub : (∫ r in (0:ℝ)..(1/2),∫y,inner ℝ (z y)
      (Fout F r y.1 (R.adjoint y.2)-fitted F hg r y.1 (R.adjoint y.2)) ∂μ)=signedFejer (s*A) XF := by
    simpa only [inner_sub_right] using hFubini
  rw [hFub,←hSigned]
  exact VisitInitialSignedForceScalar.rejoin hg Pair XF G sl k₀ (Precision.ε₀ A K) hXF hG hAffine hRisk

#print axioms actual
end
end ColdStartV13.VisitInitialActualSignedLeadingWitness
