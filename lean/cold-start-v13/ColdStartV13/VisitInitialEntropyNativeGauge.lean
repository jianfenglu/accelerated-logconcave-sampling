import ColdStartV13.VisitFullArrayChart
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import ColdStartV13.VisitInitialReferencePDE
import ColdStartV13.GaussianConvolution
import ColdStartV13.FisherHeatPointwise
import ColdStartV13.VisitInitialEntropyMaterial
import ColdStartV13.VisitCoefficientInitialNativeLag
import ColdStartV13.VisitFreshJointScore

namespace ColdStartV13.VisitInitialEntropyRootDet
open ContinuousLinearMap
open ColdStartV13.VisitFullArrayChart
noncomputable section

/-- Rectangular determinant identity applied directly to finite-dimensional linear maps.
This avoids a choice of spectator complement in the physical raw law. -/
theorem det_add_comp {E X : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (U : X→ₗ[ℝ]E) (V : E→ₗ[ℝ]X) :
    LinearMap.det ((LinearMap.id : E→ₗ[ℝ]E)+U.comp V)=
      LinearMap.det ((LinearMap.id : X→ₗ[ℝ]X)+V.comp U) := by
  classical
  let bE := Module.finBasis ℝ E
  let bX := Module.finBasis ℝ X
  rw [←LinearMap.det_toMatrix bE ((LinearMap.id : E→ₗ[ℝ]E)+U.comp V),
    ←LinearMap.det_toMatrix bX ((LinearMap.id : X→ₗ[ℝ]X)+V.comp U),
    map_add,map_add,LinearMap.toMatrix_id,LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp bE bX bE U V,LinearMap.toMatrix_comp bX bE bX V U]
  exact Matrix.det_one_add_mul_comm (LinearMap.toMatrix bX bE U) (LinearMap.toMatrix bE bX V)

variable {X A : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]

/-- Original full replaceRow determinant is exactly the determinant of
the real root momentum derivative (not an asserted bound or a changed
density). The other array coordinates are left unchanged. -/
theorem replace_det (R : X→L[ℝ]A) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (G : X×X→X) (hG : Differentiable ℝ G) (y : X×A) :
    (fderiv ℝ (replaceRow R (fun x z=>G (x,z))) y).det =
      (fderiv ℝ (fun z=>G (y.1,z)) (R.adjoint y.2)).det := by
  let K : X×A→L[ℝ]X×X := (fst ℝ X A).prod (R.adjoint.comp (snd ℝ X A))
  let U : X→L[ℝ]X×A := (inr ℝ X A).comp R
  let V : X×A→L[ℝ]X := (fderiv ℝ G (K y)).comp K-R.adjoint.comp (snd ℝ X A)
  have hG' := (hG (K y)).hasFDerivAt.comp y K.hasFDerivAt
  have hV := hG'.sub (R.adjoint.comp (snd ℝ X A)).hasFDerivAt
  have hUV := U.hasFDerivAt.comp y hV
  have h := ((hasFDerivAt_id y).add hUV).fderiv
  have he : (fun z : X×A=>z+U (G (K z)-R.adjoint z.2))=replaceRow R (fun x z=>G (x,z)) := by
    funext z
    exact Prod.ext (by simp [U,replaceRow]) rfl
  change fderiv ℝ (fun z : X×A=>z+U (G (K z)-R.adjoint z.2)) y=
    ContinuousLinearMap.id ℝ (X×A)+U.comp V at h
  rw [he] at h
  have hZ : fderiv ℝ (fun z=>G (y.1,z)) (R.adjoint y.2)=
      (fderiv ℝ G (K y)).comp (inr ℝ X X) :=
    ((hG (K y)).hasFDerivAt.comp (R.adjoint y.2) (hasFDerivAt_prodMk_right _ _)).fderiv
  have hVU : ContinuousLinearMap.id ℝ X+V.comp U=
      fderiv ℝ (fun z=>G (y.1,z)) (R.adjoint y.2) := by
    ext v
    rw [hZ]
    have hv : R.adjoint (R v)=v := DFunLike.congr_fun hR v
    change v+((fderiv ℝ G (K y)) (0,R.adjoint (R v))-R.adjoint (R v))=
      (fderiv ℝ G (K y)) (0,v)
    rw [hv]
    abel
  rw [h,←hVU]
  exact det_add_comp U.toLinearMap V.toLinearMap

#print axioms det_add_comp
#print axioms replace_det
end
end ColdStartV13.VisitInitialEntropyRootDet


namespace ColdStartV13.VisitInitialEntropyGaussianSpectators
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitFullArrayChart ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitNativeTranslatedReference ColdStartV13.FisherHeatPointwise
open ColdStartV13.GaussianConvolution ColdStartV13.HeatSpatialJets ColdStartV13.HeatEquation
open scoped RealInnerProductSpace
noncomputable section

variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "E" => State d n

/-- Exact spectator cancellation for a physical root replacement. -/
theorem norm_shift (R : X→L[ℝ]A) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (y : A) (u : X) :
    ‖y+R (u-R.adjoint y)‖^2-‖y‖^2=‖u‖^2-‖R.adjoint y‖^2 := by
  let z := R.adjoint y
  let b := y-R z
  have hR' (v : X) : R.adjoint (R v)=v := DFunLike.congr_fun hR v
  have hb : R.adjoint b=0 := by
    change R.adjoint (y-R z)=0
    rw [map_sub,hR']
    exact sub_self _
  have hnorm (v : X) : ‖R v‖^2=‖v‖^2 := by
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,←R.adjoint_inner_right,hR']
  have hortho (v : X) : ⟪R v,b⟫_ℝ=0 := by
    rw [←R.adjoint_inner_right,hb,inner_zero_right]
  have hadd (v : X) : ‖R v+b‖^2=‖v‖^2+‖b‖^2 := by
    have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (R v) b (hortho v)
    simp only [←pow_two] at hh
    rw [hnorm] at hh
    exact hh
  have hy : y=R z+b := by change y=R z+(y-R z); abel
  have hu : y+R (u-z)=R u+b := by
    change y+R (u-z)=R u+(y-R z)
    rw [map_sub]
    abel
  change ‖y+R (u-z)‖^2-‖y‖^2=‖u‖^2-‖z‖^2
  rw [hu,hy,hadd,hadd]
  ring

theorem std_log_difference (x y : A) :
    Real.log (stdDensity x)-Real.log (stdDensity y)=(1/2:ℝ)*(‖y‖^2-‖x‖^2) := by
  have h₀ : 0 < ((Real.sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ A := by positivity
  unfold stdDensity
  rw [Real.log_mul h₀.ne' (Real.exp_pos _).ne',Real.log_mul h₀.ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp]
  ring

theorem smoothed_log (P : Measure X) (r : ℝ) (x : X) :
    smoothedPotential P r x=-logDensity P (r^2) x := by
  unfold smoothedPotential logDensity HeatEquation.density HeatEquation.prefactor
    HeatEquation.normalizer HeatEquation.weight
  simp_rw [norm_sub_rev x]

/-- The actual position reference along the original root replacement plus
its true kinetic Gaussian. The spectator density cancels exactly. -/
theorem reference_difference (P : Measure X) [IsProbabilityMeasure P]
    (R : X→L[ℝ]A) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (D : X→X→X) (t : ℝ) (ht : 0<1-t^2) (y : E) :
    let u := D y.1 (R.adjoint y.2)
    Real.log (rdens P R 0 y)-Real.log (rdens P R t (replaceRow R D y))=
      (1/2:ℝ)*(‖u‖^2-‖R.adjoint y.2‖^2)+
        smoothedPotential P (Real.sqrt (1-t^2)) (y.1+t • u)-smoothedPotential P 1 y.1 := by
  intro u
  let y' := replaceRow R D y
  have hz : R.adjoint y'.2=u := read_replaceRow R hR D y
  have hx : y'.1=y.1 := rfl
  have h₀ := (gaussian_density_contDiff_pos P (show (0:ℝ)<1-0^2 by norm_num)).2 y.1
  have h₁ := (gaussian_density_contDiff_pos P ht).2 (y.1+t • u)
  have h0 : rdens P R 0 y=HeatEquation.density P (1-0^2) y.1*stdDensity y.2 := by
    unfold rdens ref
    simp only [zero_smul,zero_apply,add_zero]
  have h1 : rdens P R t y'=HeatEquation.density P (1-t^2) (y.1+t • u)*stdDensity y'.2 := by
    unfold rdens ref
    rw [smul_apply,hx,hz]
  rw [h0,h1,Real.log_mul h₀.ne' (stdDensity_pos y.2).ne',
    Real.log_mul h₁.ne' (stdDensity_pos y'.2).ne']
  have hStd := std_log_difference (x:=y.2) (y:=y'.2)
  have hnorm : ‖y'.2‖^2-‖y.2‖^2=‖u‖^2-‖R.adjoint y.2‖^2 := norm_shift R hR y.2 u
  rw [hnorm] at hStd
  rw [smoothed_log,Real.sq_sqrt ht.le,smoothed_log]
  norm_num only [zero_pow,sub_zero,one_pow]
  unfold logDensity
  linarith only [hStd]

#print axioms norm_shift
#print axioms std_log_difference
#print axioms smoothed_log
#print axioms reference_difference
end
end ColdStartV13.VisitInitialEntropyGaussianSpectators


namespace ColdStartV13.VisitInitialEntropyNativeGauge
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.HeatEquation ColdStartV13.FisherHeatPointwise
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitInitialEntropyMaterial
open ColdStartV13.VisitTimeChartJacobi ColdStartV13.VisitFullArrayChart
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitCoefficientInitialNativeLag
open ColdStartV13.VisitInitialEntropyRootDet ColdStartV13.VisitInitialEntropyGaussianSpectators
open ColdStartV13.VisitFreshJointScore ColdStartV13.VisitFreshPullback
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.VisitFreshNativeLag ColdStartV13.GaussianObservation
noncomputable section

variable {d n : ℕ}
local notation "X" => Space d
local notation "E" => State d n

/-- Same actual raw log defect used in the Eulerian entropy derivative and in
the conditional marked row. The proof cancels the actual spectators and
uses the exact root momentum Jacobian, not conditional-information loss. -/
theorem original (C : Data d) {t : ℝ} (ht : 0<1-t^2)
    (R : X→L[ℝ]ArraySpace n d) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ X)
    (D : X×X→X) (hD : Differentiable ℝ D) (θ : X→X≃ᵐX)
    (hθ : ∀x z,D (x,z)=θ x z)
    (hpos : ∀x z,0<(fderiv ℝ (θ x) z).det)
    (T : ℝ×E→E) (hT : Differentiable ℝ T)
    (he : ∀y,T (t,y)=replaceRow R (fun x z=>D (x,z)) y) (y : E) :
    let P := gibbs (scaledPotential C.U C.a)
    j P R T t y=logChart C t θ (y.1,R.adjoint y.2) := by
  intro P
  let : IsProbabilityMeasure P := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc
      C.hU.continuous C.x₀ C.hmode))
  let z := R.adjoint y.2
  let r := Real.sqrt (1-t^2)
  let y' := replaceRow R (fun x z=>D (x,z)) y
  have hDrow : (fun z=>D (y.1,z))=⇑(θ y.1) := funext (hθ y.1)
  have hJ : (jac T t y).det=(fderiv ℝ (θ y.1) z).det := by
    rw [←jac_slice hT,show (fun x=>T (t,x))=replaceRow R (fun x z=>D (x,z)) from funext he,
      replace_det R hR D hD y,hDrow]
  have href := reference_difference P R hR (fun x z=>D (x,z)) t ht y
  dsimp only at href
  rw [hθ y.1 z] at href
  have hlog := chartLog_eq_energy P y.1 (r:=1) (s:=r) t zero_lt_one
    (Real.sqrt_pos.mpr ht) (θ y.1) (fun v=>fderiv ℝ (θ y.1) v) (hpos y.1) z
  change logChart C t θ (y.1,z)=_ at hlog
  rw [one_mul] at hlog
  unfold j
  rw [he,hJ,abs_of_pos (hpos y.1 z),hlog]
  change Real.log (rdens P R 0 y)-Real.log (fderiv ℝ (θ y.1) z).det-
      Real.log (rdens P R t y')=_
  dsimp only [shiftedCenter] at hlog ⊢
  simp only [one_mul] at hlog ⊢
  linarith only [href]

#print axioms original
end
end ColdStartV13.VisitInitialEntropyNativeGauge
