import ColdStartV13.VisitActualPriceFrame
import ColdStartV13.VisitPositionHessianRoot
import ColdStartV13.SmoothGibbsCurvature
import ColdStartV13.ObservationDerivatives

/-! Literal H_j of §6: the Hessian of the actually smoothed target at
the affine read of the retained transformed table. The scale and
operator bound come from the original U and a. -/
namespace ColdStartV13.VisitActualPathHessianPrice
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Set Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution
open ColdStartV13.ObservationDerivatives ColdStartV13.SmoothGibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitPositionHessianRoot
open ColdStartV13.VisitActualPriceFrame ColdStartV13.VisitActualSpareFibreEntropy
open ColdStartV13.VisitActualSpareHistoryInterval ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.OuterTableColumns ColdStartV13.VisitPrecisionAverage
open scoped ENNReal ContDiff InnerProduct NNReal
noncomputable section
variable {I Y T : Type*} [Fintype I] [Fintype T]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "X" => V I
local notation "γ" => (stdGaussian X)

def pathRead (x : X) (d : T→ℝ) (A' : Y→T→X) (y : Y) : X :=
  x+∑ i,d i • (A' y i)

def pathRadius (d : T→ℝ) : ℝ := √(1-∑ i,(d i)^2)

def pathPotential (U : X→ℝ) (a : ℝ) (d : T→ℝ) : X→ℝ :=
  smoothedPotential (gibbs (scaledPotential U a)) (pathRadius d)

theorem path_potential_regular {U : X→ℝ} {κ a : ℝ} {d : T→ℝ}
    (hκ : 1≤κ) (ha : 0<a) (hd : (∑ i,(d i)^2)<1)
    (hU : ContDiff ℝ 1 U) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hMode : ∀ x,U x₀≤U x) :
    let W := pathPotential U a d
    ContDiff ℝ 2 W ∧
      (∀ x v,0≤fderiv ℝ (fderiv ℝ W) x v v ∧
        fderiv ℝ (fderiv ℝ W) x v v≤a*‖v‖^2) ∧
      (∀ x,hessianOp W x =
        fderiv ℝ (meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) (pathRadius d)) x) := by
  intro W
  let r := pathRadius d
  have hr : 0<r := Real.sqrt_pos.mpr (sub_pos.mpr hd)
  have hr1 : r≤1 := Real.sqrt_le_one.mpr (by
    have h : 0≤∑ i,(d i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg (d i))
    linarith)
  have hU' : ContDiff ℝ 1 (scaledPotential U a) :=
    hU.comp (contDiff_id.const_smul (Real.sqrt a))
  have hLg := GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip
    (⟨a,ha.le⟩:NNReal)
  have hIz := scaled_integrable ha (gibbs_integrable_of_mode
    (inv_pos.mpr (zero_lt_one.trans_le hκ)) hSC hU.continuous x₀ hMode)
  let : IsProbabilityMeasure (gibbs (scaledPotential U a)) := gibbs_probability hIz
  have hh := (v13_normalized_posterior_curvature hκ ha hr hr1 hSC
    (hU.differentiable one_ne_zero) hLip x₀ hMode).2.1
  refine ⟨smoothedPotential_contDiff _ hr, ?_, ?_⟩
  · intro x v
    exact ⟨(show 0≤a/(κ+a)*‖v‖^2 by positivity).trans (hh x v).1,(hh x v).2⟩
  · intro x
    exact (meanForce_hasFDerivAt hU' hLg hIz hr x).fderiv.symm

def pathFrame (U : X→ℝ) (a : ℝ) (d : T→ℝ)
    (hW : ContDiff ℝ 2 (pathPotential U a d)) (x : X) (A' : Y→T→X) (y : Y) : X→L[ℝ]X :=
  hessianRoot (pathPotential U a d) hW (pathRead x d A' y)

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] [BorelSpace Y] in
theorem path_frame_actual_facts {U : X→ℝ} {κ a : ℝ} {d : T→ℝ}
    (hκ : 1≤κ) (ha : 0<a) (hd : (∑ i,(d i)^2)<1)
    (hU : ContDiff ℝ 1 U) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hMode : ∀ x,U x₀≤U x)
    [MeasurableSpace (X→L[ℝ]X)] [BorelSpace (X→L[ℝ]X)]
    (x : X) (A' : Y→T→X) (hA' : ∀ i,Measurable (fun y => A' y i)) :
    let hW := (path_potential_regular hκ ha hd hU hSC hLip x₀ hMode).1
    let B := pathFrame U a d hW x A'
    Measurable B ∧ (∀ y,‖B y‖^2≤a) ∧
      (∀ y,(B y).adjoint.comp (B y) =
        fderiv ℝ (meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) (pathRadius d))
          (pathRead x d A' y)) := by
  intro hW B
  let W := pathPotential U a d
  have hD := (path_potential_regular hκ ha hd hU hSC hLip x₀ hMode).2
  have hPSD (y v : X) : 0≤fderiv ℝ (fderiv ℝ W) y v v := (hD.1 y v).1
  have hRead : Measurable (pathRead x d A') := by
    unfold pathRead
    exact measurable_const.add (Finset.measurable_sum _ (fun i _ => (hA' i).const_smul (d i)))
  have hM : Measurable B := (hessianRoot_continuous W hW hPSD).measurable.comp hRead
  have hE (y : Y) (v : X) : ‖B y v‖^2 = fderiv ℝ (fderiv ℝ W) (pathRead x d A' y) v v := by
    have h' := hessianRoot_inner W hW hPSD (pathRead x d A' y) v v
    rw [hessianRoot_adjoint,real_inner_self_eq_norm_sq] at h'
    exact h'
  have hOp (y : Y) : ‖B y‖^2≤a := by
    have hm : ‖B y‖≤√a := by
      apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
      intro v
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow,Real.sq_sqrt ha.le,hE]
      exact (hD.1 _ _).2
    rw [←Real.sq_sqrt ha.le]
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hm
  refine ⟨hM,hOp,?_⟩
  intro y
  rw [←hD.2]
  change (hessianRoot W hW _).adjoint.comp (hessianRoot W hW _) = hessianOp W _
  rw [hessianRoot_adjoint]
  apply ColdStartV13.VisitMatrixKlein.spectralRoot_square
  intro v
  rw [real_inner_comm (hessianOp W _ v) v,hessianOp_inner]
  exact hPSD _ v

/-- Literal source H_j in the kept-table price at one input position.
The path renderer is only an observed retained array, not a chosen
stronger weight. No PSD, Hessian regularity, spectral root or frame
premise is assumed. -/
theorem actual_path_Hj_priceOU (μ : Measure X) [IsProbabilityMeasure μ]
    (J : X→L[ℝ]Y) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X)
    {r κ a : ℝ} (hr : r^2≤1/128) (hκ : 1≤κ) (ha : 0<a)
    (hKL : klDiv μ γ≠⊤)
    {U : X→ℝ} (hU : ContDiff ℝ 1 U) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hMode : ∀ x,U x₀≤U x)
    (x : X) (d : T→ℝ) (hd : (∑ i,(d i)^2)<1) (A' : Y→T→X)
    (hA' : ∀ i,Measurable (fun y => A' y i)) (L : ℕ) (hL : 1≤L) :
    let W := (path_potential_regular hκ ha hd hU hSC hLip x₀ hMode).1
    let B := pathFrame U a d W x A'
    let c := r^2
    let ρ := (sourceRetainedJoint μ J r).fst
    let K := standardizedBayes μ J r
    let Q := fun p : ℝ => ∫⁻ A₀,∑ i, directionalCurvaturePrice K c (adjointFrame B i) p A₀ ∂ρ
    let Z := fun p : ℝ => ∫⁻ A₀,∑ i, directionalMarkPrice K c (adjointFrame B i) p A₀ ∂ρ
    let P := endPoint L
    (∫⁻ p, Q p ∂bracketMeasure L) ≤ ENNReal.ofReal (8*(P+2)^2*Real.exp 3)*
      ((∫⁻ p, Z p ∂bracketMeasure L) +
       ENNReal.ofReal (10*a*(P+2)*Real.exp (1-100*(L:ℝ)))*klDiv μ γ) := by
  let : MeasurableSpace (X→L[ℝ]X) := borel _
  let : BorelSpace (X→L[ℝ]X) := ⟨rfl⟩
  intro W B c ρ K Q Z P
  have hB := path_frame_actual_facts hκ ha hd hU hSC hLip x₀ hMode x A' hA'
  exact actual_priceOU_operator μ J hJ hr ha.le hKL B hB.1 hB.2.1 L hL

end
end ColdStartV13.VisitActualPathHessianPrice
open ColdStartV13.VisitActualPathHessianPrice
