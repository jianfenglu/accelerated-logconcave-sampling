import ColdStartV13.VisitNativeF2ActualWindow
import ColdStartV13.VisitActualNativeMomentumEnergy
import ColdStartV13.VisitNativeTranslatedReference
import ColdStartV13.VisitNativePairAdjoints
import ColdStartV13.VisitInitialVelocityDefect
import ColdStartV13.VisitPositionMixedScore
import ColdStartV13.VisitGainNativeSpare
import ColdStartV13.VisitReducedArrayGainGeometry
import ColdStartV13.VisitSparePrecisionSpeed

namespace ColdStartV13.VisitNativeF2CanonicalRejoin
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped ProbabilityTheory ENNReal RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitAmbientGainPDE ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.VisitActualPathHessianPrice (pathPotential pathRadius)
open ColdStartV13.GibbsCurvature ColdStartV13.FisherHeatPointwise
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSpareRead ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.VisitChartContinuity ColdStartV13.VisitNativeTranslatedReference
open ColdStartV13.VisitReducedArrayGainGeometry
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "S" => State d m
local notation "F" => ArraySpace m d

/-- These are the literal erased/retained and spare coordinates, not
a proper-slot projection of the native array. -/
def eraseRead (j : Fin m) (y : S) : S := y-atom j (peek j y)
def splitRead (j : Fin m) (y : S) : S×X := (eraseRead j y,peek j y)
def sideKey (j : Fin m) (y : S) : F := (eraseRead j y).2
def pairKey (j : Fin m) (y : S) : X×X := (y.1,peek j y)
def fibreMap (j : Fin m) (a : F) (q : X×X) : S := (q.1,a+(atom j q.2).2)

theorem splitRead_cont (j : Fin m) : Continuous (splitRead (d:=d) j) := by
  unfold splitRead eraseRead
  fun_prop

theorem physical_rejoin (j : Fin m) (y : S) :
    fibreMap j (sideKey j y) (pairKey j y)=y := by
  apply Prod.ext
  · rfl
  · change y.2-(atom j (peek j y)).2+(atom j (peek j y)).2=y.2
    exact sub_add_cancel _ _

def fibreLinear (j : Fin m) : (X×X)→L[ℝ]S :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp ((atom j).comp (ContinuousLinearMap.snd ℝ _ _)))

theorem fibreMap_derivative (j : Fin m) (a : F) (q : X×X) :
    HasFDerivAt (fibreMap j a) (fibreLinear j) q := by
  have h : fibreMap j a=(fun y=>fibreLinear j y+((0:X),a)) := by
    funext y
    apply Prod.ext
    · exact (add_zero _).symm
    · exact add_comm _ _
  rw [h]
  exact (fibreLinear j).hasFDerivAt.add_const _

def rawMomentum (k : Joint X→ℝ) (b : Fin m→ℝ) (y : S) : X :=
  gradient (fun u=>mid k (y.1,u)) ((lift b).adjoint y.2)

theorem side_marginal (j : Fin m) (μ ν : Measure S) [IsProbabilityMeasure ν]
    (K : Kernel S X) [IsMarkovKernel K] (h : μ.map (splitRead j)=ν ⊗ₘ K) :
    μ.map (sideKey j)=(ν.map (MeasurableEquiv.prodComm : S≃ᵐ F×X)).fst := by
  have h₁ := congrArg Measure.fst h
  rw [Measure.fst_compProd] at h₁
  have h₂ := congrArg Measure.snd h₁
  change ((μ.map (splitRead j)).map Prod.fst).map Prod.snd=ν.map Prod.snd at h₂
  rw [Measure.map_map measurable_fst (splitRead_cont j).measurable,
    Measure.map_map measurable_snd (measurable_fst.comp (splitRead_cont j).measurable)] at h₂
  change μ.map (sideKey j)=ν.map Prod.snd at h₂
  unfold Measure.fst
  rw [Measure.map_map measurable_fst MeasurableEquiv.prodComm.measurable]
  exact h₂

theorem actual_J_read (U : X→ℝ) (a : ℝ) (b : Fin m→ℝ)
    (hb : (∑ i,(b i)^2)<1) (v : F) :
    (fun x=>-logDensity (gibbs (scaledPotential U a)) (1-∑ i,(b i)^2) (x+(lift b).adjoint v)) =
        VisitNativeF2ActualWindow.sidePotential U a b v := by
  have h : 0<1-∑ i,(b i)^2 := sub_pos.mpr hb
  funext x
  unfold VisitNativeF2ActualWindow.sidePotential pathPotential pathRadius
  exact (congrFun (VisitInitialVelocityDefect.smoothed_eq (gibbs (scaledPotential U a)) _ h)
    (x+(lift b).adjoint v)).symm

theorem riesz_normalization (k : Joint X→ℝ) (p : ℝ) (b : Fin m→ℝ)
    (C : S≃S) (y : S) :
    observedMark k p b C y = (precisionGain p)⁻¹ • rawMomentum k b (C.symm y) := by
  simp only [observedMark,VisitActualPhaseMomentumL2.score,rawRead,rawMomentum,gradient,map_smul]

/-- Use the literal canonical log ratio up to its side-only constant.
The directional input is exactly the strictly proved spare dot product
with b_j=ρ/β, not a quantitative estimate or auxiliary choice of k. -/
theorem canonical_from_native_direction (k : Joint X→ℝ) (p : ℝ) (b : Fin m→ℝ) (C : S≃S)
    (j : Fin m) (a' : F) (q : X×X) (L : S→ℝ) (ℓ : X×X→ℝ) (c ρ : ℝ)
    (hL : DifferentiableAt ℝ L (fibreMap j a' q))
    (hℓ : ℓ=(fun w=>L (fibreMap j a' w)+c))
    (hDir : ∀ v,fderiv ℝ L (fibreMap j a' q) (atom j v)=
      (ρ/(precisionGain p))*⟪rawMomentum k b (C.symm (fibreMap j a' q)),v⟫_ℝ) :
    DifferentiableAt ℝ ℓ q ∧
      momScore ℓ q=ρ • observedMark k p b C (fibreMap j a' q) := by
  let y := fibreMap j a' q
  have hd : HasFDerivAt ℓ ((fderiv ℝ L y).comp (fibreLinear j)) q := by
    rw [hℓ]
    exact ((hL.hasFDerivAt.comp q (fibreMap_derivative j a' q)).add_const c)
  refine ⟨hd.differentiableAt,?_⟩
  apply ext_inner_right ℝ
  intro v
  rw [momScore_eq_gradient ℓ q hd.differentiableAt,inner_gradient_left,riesz_normalization]
  simp only [real_inner_smul_left]
  have hs := (hd.comp q.2 (hasFDerivAt_prodMk_right (𝕜:=ℝ) q.1 q.2)).fderiv
  have hEval := congrArg (fun M : X→L[ℝ]ℝ=>M v) hs
  change fderiv ℝ (fun o : X=>ℓ (q.1,o)) q.2 v=
    fderiv ℝ L y (fibreLinear j (0,v)) at hEval
  have ha : fibreLinear j (0,v)=atom j v := by
    apply Prod.ext <;> rfl
  rw [hEval,ha,hDir v]
  simp only [div_eq_mul_inv,mul_assoc]

/-- The exact padded distinguished coefficient. This is the original
algebra of native_gain and observed_spare_read without importing the
older canonical disintegration dependency chain. -/
theorem actual_spare_coefficient {n : ℕ} (η : Fin n→ℝ) (hη : ∑ i,(η i)^2≤1/128)
    {p : ℝ} (hp : 10≤p) :
    observedColumn (spareCompletion η) (Fin.last n) (precisionGain p) (Fin.last n)=
      Real.sqrt (spareVariance (∑ i,(η i)^2) p)/precisionGain p := by
  have hR : 0<Real.sqrt (1-∑ i,(η i)^2) := Real.sqrt_pos.mpr (by linarith)
  have hn : spareGain (spareCompletion η) (Fin.last n) (precisionGain p)=
      Real.sqrt (spareVariance (∑ i,(η i)^2) p)/Real.sqrt (1-∑ i,(η i)^2) := by
    rw [reduced_enlarged_spare_gain_exact η hη]
    have hp0 : 0≤p/(1+p) := by positivity
    unfold precisionGain spareVariance
    rw [Real.sq_sqrt hp0]
  change ((if Fin.last n=Fin.last n then
    spareGain (spareCompletion η) (Fin.last n) (precisionGain p)*spareCompletion η (Fin.last n)
    else spareCompletion η (Fin.last n))/precisionGain p)=_
  rw [ite_eq_left rfl,hn,spareCompletion,Fin.snoc_last,div_mul_cancel₀ _ hR.ne']

theorem actual_spare_radius_sq {c p : ℝ} (hc : 0≤c) (hc' : c≤1/128) (hp : 10≤p) :
    (Real.sqrt (spareVariance c p))^2≤1 := by
  have hd : 0<1+p := by linarith
  have hl : (10/11:ℝ)≤p/(1+p) := (le_div_iff₀ hd).2 (by linarith)
  have hu : p/(1+p)<1 := (div_lt_one₀ hd).2 (by linarith)
  have hn : 0≤spareVariance c p := by unfold spareVariance; linarith
  rw [Real.sq_sqrt hn]
  unfold spareVariance
  linarith

/-- Exact literal chart density divided by the genuine translated
reference. Its spare derivative reuses the original qualified theorem
(the same native k, signed direction, and real observed spare). -/
theorem actual_canonical_momentum {n : ℕ}
    (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : ArraySpace (n+1) d→L[ℝ]X) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hPos : ∀ x,0<k x)
    (C : State d (n+1)≃State d (n+1)) (hC : ContDiff ℝ 3 C) (hI : ContDiff ℝ 3 C.symm)
    (hD : ∀ v,D (atom (Fin.last n) v).2=0)
    (hS : ∀x,peek (Fin.last n) (C x)=peek (Fin.last n) x)
    (hT : ∀ x v,C (x+atom (Fin.last n) v)=C x+atom (Fin.last n) v)
    (η : Fin n→ℝ) (hη : ∑ i,(η i)^2≤1/128) {p : ℝ} (hp : 10≤p)
    (a' : ArraySpace (n+1) d) (q : X×X) (ℓ : X×X→ℝ) (c₀ : ℝ) :
    let j := Fin.last n
    let ρ := Real.sqrt (spareVariance (∑ i,(η i)^2) p)
    let b := observedColumn (spareCompletion η) j (precisionGain p)
    let L := fun y=>Real.log (obs C (raw k b) y/ref P r D y)
    ℓ=(fun w=>L (fibreMap j a' w)+c₀) →
    DifferentiableAt ℝ ℓ q ∧
      momScore ℓ q=ρ • observedMark k p b C (fibreMap j a' q) ∧ ρ^2≤1 := by
  intro j ρ b L hℓ
  let y := fibreMap j a' q
  let μ := vol d (n+1)
  let : μ.IsAddHaarMeasure := by dsimp [μ,vol]; infer_instance
  have hrw := raw_jets k hk hPos b
  have hObs := VisitFullArrayChart.positive_C2_density_of_chart μ C hC hI _ hrw.1 hrw.2
  have hRef := reference_density P hr D
  have hRatio : ContDiff ℝ 2 L :=
    (hObs.2.1.div hRef.2.1 (fun a=>(hRef.2.2 a).ne')).log
      (fun a=>(div_pos (hObs.2.2 a) (hRef.2.2 a)).ne')
  have hDir (v : X) : fderiv ℝ L y (atom j v)=
      (ρ/(precisionGain p))*⟪rawMomentum k b (C.symm y),v⟫_ℝ := by
    have hh := VisitGainNativeSpare.score P hr D k hk hPos b C hC hI j hD hS hT (C.symm y) v
    change fderiv ℝ L (C (C.symm y)) (atom j v)=_ at hh
    rw [C.apply_symm_apply] at hh
    have hCoeff : b j=ρ/precisionGain p := actual_spare_coefficient η hη hp
    rw [hCoeff] at hh
    exact hh
  have h := canonical_from_native_direction k p b C j a' q L ℓ c₀ ρ
    (hRatio.differentiable (by norm_num) y) hℓ hDir
  exact ⟨h.1,h.2,actual_spare_radius_sq (Finset.sum_nonneg fun _ _=>sq_nonneg _) hη hp⟩

#print axioms actual_spare_coefficient
#print axioms actual_spare_radius_sq
#print axioms actual_canonical_momentum
#print axioms physical_rejoin
#print axioms side_marginal
#print axioms actual_J_read
#print axioms riesz_normalization
#print axioms canonical_from_native_direction
end
end ColdStartV13.VisitNativeF2CanonicalRejoin
