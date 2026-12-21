import ColdStartV13.VisitInitialFibreMarkedEnergy
import ColdStartV13.VisitInitialMarkedReadWeights
import ColdStartV13.VisitClockMarkPolynomial
open private ColdStartV13.VisitLocalOutputTableEnergy.actual_spatial_force_adjoint_eq from ColdStartV13.VisitLocalOutputTableEnergy
namespace ColdStartV13.VisitInitialOutputMarkedEnergy
open Set Finset MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.Quadrature ColdStartV13.QuadratureError
open ColdStartV13.InitialBlockCoordinates ColdStartV13.ImplicitRowMap
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.VisitInitialMarkedReadWeights
open ColdStartV13.VisitInitialFibreMarkedEnergy ColdStartV13.VisitClockMarkPolynomial
open scoped ContDiff NNReal
noncomputable section
variable {ι : Type} [Fintype ι] {p : ℕ} {q L : ℝ}

def B (F : Frame p q L (V ι)) (t : ℝ) (x z : V ι) : V ι := initialB F (identityReads p (V ι)) (2*t) (x,z)
def Fout (F : Frame p q L (V ι)) (t : ℝ) (x z : V ι) : V ι := F.force (Real.sqrt (1-t^2)) (x+t • B F t x z)
def price (μ : Measure (V ι)) (F : Frame p q L (V ι)) (t : ℝ) (x z v : V ι) : ℝ :=
  tableE μ F x z v+t^2*smoothHessian μ (Real.sqrt (1-t^2)) (x+t • B F t x z) v v

theorem signed_Q_diff {U : V ι→ℝ} {κ a : ℝ} (hk : 1≤κ) (ha : 0<a)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (F : Frame p q L (V ι))
    (hForce : ∀ t,F.force t=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) t)
    (x : V ι) (c : Clock p→ℝ) : Differentiable ℝ (fun z : V ι=>∑ j,c j • QF F x z j) := by
  have hF (j : Clock p) : ContDiff ℝ 1 (F.force (rootRadius p j)) := by
    rw [hForce]
    exact ClockTableHessian.actual_physical_force_smooth hk ha hU hsc hLip x₀ hmode _ (rootRadius_bounds p j).1 1
  have hRight : ContDiff ℝ 1 (fun z : V ι =>rootRight p x z) :=
    contDiff_pi.mpr (fun j=>contDiff_const.add (contDiff_id.const_smul _))
  have hs := solve_contDiff (rootMatrix p) (fun j=>F.force (rootRadius p j)) F.root_force_lip hF one_ne_zero F.root_row F.root_contract
  have hy (j : Clock p) : ContDiff ℝ 1 (fun z : V ι=>F.rootSolve x z j) :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Clock p=>V ι) j).contDiff.comp (hs.comp hRight)
  exact (ContDiff.sum (fun j (_ : j∈(univ : Finset (Clock p)))=>((hF j).comp (hy j)).const_smul (c j))).differentiable one_ne_zero

theorem t_output_first_energy {U : V ι→ℝ} {κ a : ℝ} (hk : 1≤κ) (ha : 0<a)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (F : Frame p q L (V ι))
    (hForce : ∀ t,F.force t=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) t)
    (hLipA : (F.lip:ℝ)≤a) (hSmall : a*(F.rootBound:ℝ)≤1/2)
    {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (x z : V ι) :
    let μ := gibbs (scaledPotential U a)
    let H := price μ F t x z
    let D := fderiv ℝ (Fout F t x) z
    let C := 1+2*(∑ j,|initialWeight p (2*t) j|)*a
    ‖D‖≤C*a ∧ (∀ v,‖D v‖≤C*Real.sqrt (a*H v)) ∧
      (∀ w,‖D.adjoint w‖≤C*Real.sqrt (a*H w)) := by
  intro μ H D C
  let ρ := Real.sqrt (1-t^2)
  let c := initialWeight p (2*t)
  let Q := fun z : V ι=>∑ j,c j • QF F x z j
  let Qd := fderiv ℝ Q z
  let R := 2*(∑ j,|c j|)
  let J := ContinuousLinearMap.id ℝ (V ι)+Qd
  let y := x+t • B F t x z
  let T := fderiv ℝ (F.force ρ) y
  let P := fun v=>smoothHessian μ ρ y v v
  let G := tableE μ F x z
  have ht0 := ht.1
  have ht1 : t≤1 := ht.2.trans (by norm_num)
  have hr : 0<ρ := Real.sqrt_pos.mpr (by nlinarith [ht.2,mul_nonneg ht0 (sub_nonneg.mpr ht.2)])
  have hr1 : ρ≤1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg t])
  have hF : ContDiff ℝ 1 (F.force ρ) := by
    rw [hForce]; exact ClockTableHessian.actual_physical_force_smooth hk ha hU hsc hLip x₀ hmode _ hr 1
  have hT : ‖T‖≤a := ((hF.differentiable one_ne_zero y).hasFDerivAt.le_of_lipschitz (F.force_lip hr hr1)).trans hLipA
  have hTs : T.adjoint=T := by
    dsimp only [T]
    rw [hForce]
    exact ColdStartV13.VisitLocalOutputTableEnergy.actual_spatial_force_adjoint_eq hk ha hr hU hsc hLip x₀ hmode y
  have hP (w) : 0≤P w := (show 0≤a/(κ+a)*‖w‖^2 by positivity).trans
    ((v13_normalized_posterior_curvature hk ha hr hr1 hsc (hU.differentiable one_ne_zero) hLip x₀ hmode).2.1 y w).1
  have hG (w) : 0≤G w := by
    apply Finset.sum_nonneg
    intro j _
    exact (show 0≤a/(κ+a)*‖w‖^2 by positivity).trans
      ((v13_normalized_posterior_curvature hk ha (rootRadius_bounds p j).1 (rootRadius_bounds p j).2
        hsc (hU.differentiable one_ne_zero) hLip x₀ hmode).2.1 _ w).1
  have hH (w) : H w=G w+t^2*P w := rfl
  have hTH (w) : ‖t • T w‖ ≤ Real.sqrt (a*H w) := by
    have hh := LocalOutputClockEnergy.actual_meanForce_adjoint_energy hk ha hr hr1 hU hsc hLip x₀ hmode y w
    have h' : ‖T w‖^2≤a*P w := by
      rw [← hTs]
      dsimp only [T]
      rw [hForce]
      exact hh
    apply (Real.le_sqrt (norm_nonneg _) (mul_nonneg ha.le ((hH w) ▸ add_nonneg (hG w) (mul_nonneg (sq_nonneg t) (hP w))))).mpr
    rw [norm_smul,Real.norm_of_nonneg ht0,mul_pow,hH]
    nlinarith only [mul_le_mul_of_nonneg_left h' (sq_nonneg t),mul_nonneg ha.le (hG w)]
  have hQ := actual_fibre_first_energy hk ha hU hsc hLip x₀ hmode F hForce hLipA hSmall x c z
  have hQn : ‖Qd‖≤R*a := hQ.1
  have hQv (w) : ‖Qd w‖≤R*Real.sqrt (a*H w) := (hQ.2.1 w).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (show G w≤H w by rw [hH]; exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg t) (hP w))) ha.le))
    (by change 0≤2*∑ j,|c j|; positivity))
  have hR : 0≤R := by change 0≤2*∑ j,|c j|; positivity
  have hC : C=1+R*a := rfl
  have hC0 : 0≤C := by rw [hC]; positivity
  have hJn : ‖J‖≤C := by
    rw [hC]
    exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.norm_id_le) hQn)
  have hQc : HasFDerivAt Q Qd z := (signed_Q_diff hk ha hU hsc hLip x₀ hmode F hForce x c z).hasFDerivAt
  have hB : HasFDerivAt (B F t x) J z := ((hasFDerivAt_id (𝕜:=ℝ) z).add hQc)
  have hD : D=t • T.comp J := by
    apply ((hF.differentiable one_ne_zero y).hasFDerivAt.comp z ((hB.const_smul t).const_add x)).fderiv.trans
    ext1 v
    exact T.map_smul t (J v)
  refine ⟨?_,?_,?_⟩
  · rw [hD,norm_smul,Real.norm_of_nonneg ht0]
    calc
      _ ≤ t*(a*C) := mul_le_mul_of_nonneg_left ((opNorm_comp_le _ _).trans
        (mul_le_mul hT hJn (norm_nonneg _) ha.le)) ht0
      _ ≤ C*a := by nlinarith only [mul_le_mul_of_nonneg_right ht1 (mul_nonneg ha.le hC0)]
  · intro v
    let e := Real.sqrt (a*H v)
    have hJv : J v=v+Qd v := rfl
    rw [hD,smul_apply,comp_apply,hJv,map_add,smul_add]
    have h₂ : ‖t • T (Qd v)‖≤a*(R*e) := by
      rw [norm_smul,Real.norm_of_nonneg ht0]
      apply (mul_le_of_le_one_left (norm_nonneg _) ht1).trans
      exact (T.le_opNorm _).trans (mul_le_mul hT (hQv v) (norm_nonneg _) ha.le)
    exact (norm_add_le _ _).trans ((add_le_add (hTH v) h₂).trans_eq (by change e+a*(R*e)=(1+R*a)*e;ring))
  · intro w
    have hw : D.adjoint w=J.adjoint (t • T w) := by
      rw [hD,map_smulₛₗ,adjoint_comp,smul_apply,comp_apply,hTs,map_smul];rfl
    rw [hw]
    exact (J.adjoint.le_opNorm _).trans (mul_le_mul (by simpa only [LinearIsometryEquiv.norm_map] using hJn)
      (hTH w) (norm_nonneg _) hC0)
end
end ColdStartV13.VisitInitialOutputMarkedEnergy
#print axioms ColdStartV13.VisitInitialOutputMarkedEnergy.t_output_first_energy
