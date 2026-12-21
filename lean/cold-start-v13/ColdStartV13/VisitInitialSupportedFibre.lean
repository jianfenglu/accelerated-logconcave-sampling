import ColdStartV13.VisitInitialFejerSupport
import ColdStartV13.VisitInitialOutputMarkedEnergy
open private ColdStartV13.VisitLocalMomentumTableEnergy.row_direction_bound from ColdStartV13.VisitLocalMomentumTableEnergy
open private ColdStartV13.VisitLocalMomentumTableEnergy.norm_linear_sum from ColdStartV13.VisitLocalMomentumTableEnergy
open private ColdStartV13.VisitLocalOutputTableEnergy.actual_spatial_force_adjoint_eq from ColdStartV13.VisitLocalOutputTableEnergy
namespace ColdStartV13.VisitInitialSupportedFibre
open ColdStartV13.VisitInitialFibreMarkedEnergy (QF)
open ColdStartV13.VisitInitialFejerSupport
open Set Finset MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature ColdStartV13.ObservationDerivatives
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonTableBounds ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.ImplicitRowMap
open scoped ContDiff InnerProduct NNReal

open ColdStartV13.Quadrature ColdStartV13.QuadratureError ColdStartV13.VisitController
open ColdStartV13.ClockScheduledPathRenderer
noncomputable section
variable {ι : Type} [Fintype ι] {p : ℕ} {q L : ℝ}
def supportedE (μ : Measure (V ι)) (F : Frame p q L (V ι)) (x z v : V ι) : ℝ :=
  ∑ j ∈ Finset.univ.erase (0 : Clock p),smoothHessian μ (rootRadius p j) (F.rootSolve x z j) v v
set_option maxHeartbeats 1200000 in
theorem actual_fibre_supported_energy {U : V ι→ℝ} {κ a : ℝ}
    (hk : 1≤κ) (ha : 0<a)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    (F : Frame p q L (V ι))
    (hForce : ∀ t,F.force t=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) t)
    (hLipA : (F.lip:ℝ)≤a) (hSmall : a*(F.rootBound:ℝ)≤1/2)
    (x : V ι) (c : Clock p→ℝ) (hc : c 0=0) (A : V ι) :
    let μ := gibbs (scaledPotential U a)
    let H := supportedE μ F x A
    let D := fderiv ℝ (fun B : V ι=>∑ j,c j • QF F x B j) A
    let C := 2*(∑ j, |c j|)
    ‖D‖≤C*a ∧ (∀ v : V ι, ‖D v‖≤C*Real.sqrt (a*H v)) ∧
      (∀ w : V ι, ‖D.adjoint w‖≤C*Real.sqrt (a*H w)) := by
  intro μ H D C
  let R := rootRadius p
  let f := fun j : Clock p=>F.force (R j)
  let Y := F.rootSolve x
  let Q := QF F x
  let Yd := fun j : Clock p=>fderiv ℝ (fun B=>Y B j) A
  let Qd := fun j : Clock p=>fderiv ℝ (fun B=>Q B j) A
  let T := fun j : Clock p=>fderiv ℝ (f j) (Y A j)
  let m := (F.rootBound:ℝ)
  let s := fun j : Clock p=>node ((2^p)^2) j/2
  let Z := fun j : Clock p=>s j • ContinuousLinearMap.id ℝ (V ι)
  let H₀ := fun j w => smoothHessian μ (R j) (Y A j) w w
  let S := ∑ j, |c j|
  have hR (j) : 0<R j ∧ R j≤1 := rootRadius_bounds p j
  have hF (j) : ContDiff ℝ 1 (f j) := by
    rw [show f j=F.force (R j) from rfl,hForce]
    exact ClockTableHessian.actual_physical_force_smooth hk ha hU hsc hLip x₀ hmode _ (hR j).1 1
  have hL (j) : ‖T j‖≤a :=
    (((hF j).differentiable one_ne_zero (Y A j)).hasFDerivAt.le_of_lipschitz (F.root_force_lip j)).trans hLipA
  have hz (j : Clock p) : |s j|≤1 := by
    have e := node_mem_unitInterval ((2^p)^2) j
    rw [abs_le]
    exact ⟨by dsimp [s]; linarith [e.1],by dsimp [s];linarith [e.2]⟩
  have hS (B : V ι) (i) : Y B i=x+Z i B+∑ j,rootMatrix p i j • Q B j := F.rootSolve_eq _ _ i
  have hRight : ContDiff ℝ 1 (fun B : V ι=>rootRight p x B) := by
    apply contDiff_pi.mpr
    intro j
    exact contDiff_const.add (Z j).contDiff
  have hY (j) : ContDiff ℝ 1 (fun B=>Y B j) := by
    have hs := solve_contDiff (rootMatrix p) f F.root_force_lip hF one_ne_zero F.root_row F.root_contract
    exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Clock p=>V ι) j).contDiff.comp (hs.comp hRight)
  have hYC (j) : HasFDerivAt (fun B=>Y B j) (Yd j) A :=
    ((hY j).differentiable one_ne_zero A).hasFDerivAt
  have hDQ (j) : HasFDerivAt (fun B=>Q B j) ((T j).comp (Yd j)) A :=
    ((hF j).differentiable one_ne_zero (Y A j)).hasFDerivAt.comp A (hYC j)
  have hQd (j) : Qd j = (T j).comp (Yd j) := (hDQ j).fderiv
  have hYd (i) : Yd i = Z i+∑ j,rootMatrix p i j • Qd j := by
    have hD (j) : HasFDerivAt (fun B=>Q B j) (Qd j) A := by rw [hQd]; exact hDQ j
    have hsum := HasFDerivAt.fun_sum (u:=Finset.univ)
      (fun j _ => (hD j).const_smul (rootMatrix p i j))
    have hd := (((Z i).hasFDerivAt (x:=A)).const_add x).add hsum
    exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun B => by simpa only [Pi.add_apply,Pi.smul_apply] using hS B i)).fderiv
  have hDT (v : V ι) (i) :
      Qd i v = T i (Z i v+∑ j, rootMatrix p i j • Qd j v) := by
    rw [hQd i,comp_apply,hYd i,add_apply,_root_.sum_apply]
    simp only [smul_apply]
  have hR' (w : V ι) (j) : 0≤H₀ j w := by
    exact (show 0≤a/(κ+a)*‖w‖^2 by positivity).trans
      ((v13_normalized_posterior_curvature hk ha (hR j).1 (hR j).2 hsc
        (hU.differentiable one_ne_zero) hLip x₀ hmode).2.1 (Y A j) w).1
  have hH (w) : 0≤H w := Finset.sum_nonneg (fun j _ => hR' w j)
  have hdom (j : Clock p) (hj : j≠0) (w) : H₀ j w≤H w :=
    Finset.single_le_sum (fun k _ => hR' w k) (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)
  have hTadj (j : Clock p) (hj : j≠0) (w) : ‖(T j).adjoint w‖≤Real.sqrt (a*H w) := by
    have hs := LocalOutputClockEnergy.actual_meanForce_adjoint_energy hk ha
      (hR j).1 (hR j).2 hU hsc hLip x₀ hmode (Y A j) w
    dsimp only at hs
    apply (Real.le_sqrt (norm_nonneg _) (mul_nonneg ha.le (hH w))).mpr
    change ‖(fderiv ℝ (F.force (R j)) (Y A j)).adjoint w‖^2≤_
    rw [hForce]
    exact hs.trans (mul_le_mul_of_nonneg_left (hdom j hj w) ha.le)
  have hTs (j) : (T j).adjoint=T j := by
    change (fderiv ℝ (F.force (R j)) (Y A j)).adjoint=_
    rw [hForce,show T j=fderiv ℝ (F.force (R j)) (Y A j) from rfl,hForce]
    exact ColdStartV13.VisitLocalOutputTableEnergy.actual_spatial_force_adjoint_eq hk ha (hR j).1 hU hsc hLip x₀ hmode (Y A j)
  have hZn (j) : ‖Z j‖≤1 := by
    apply opNorm_le_bound _ zero_le_one
    intro v
    change ‖s j • v‖≤1*‖v‖
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hz j) (norm_nonneg _)
  have hYnorm (j) : ‖Yd j‖≤2 := by
    apply opNorm_le_bound _ (by norm_num)
    intro v
    have hB (i) : ‖T i (Z i v)‖≤a*‖v‖ :=
      ((T i).le_opNorm _).trans (mul_le_mul (hL i)
        (((Z i).le_opNorm v).trans ((mul_le_mul_of_nonneg_right (hZn i) (norm_nonneg _)).trans_eq (one_mul _)))
        (norm_nonneg _) ha.le)
    have hV := ColdStartV13.VisitLocalMomentumTableEnergy.row_direction_bound (fun i=>Qd i v) T (rootMatrix p)
      m a (a*‖v‖) F.rootBound.coe_nonneg ha.le (by positivity) hSmall F.root_row hL (fun i=>Z i v) hB (hDT v)
    rw [hYd j,add_apply,_root_.sum_apply]
    simp only [smul_apply]
    refine (norm_add_le _ _).trans ?_
    have hh := ColdStartV13.VisitLocalMomentumTableEnergy.norm_linear_sum (rootMatrix p j) (fun i=>Qd i v) _ (norm_le_pi_norm _)
    have hh' := hh.trans (mul_le_mul (F.root_row j) hV (norm_nonneg _) F.rootBound.coe_nonneg)
    have hhZ := ((Z j).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hZn j) (norm_nonneg _))
    have hsm := mul_le_mul_of_nonneg_right hSmall (show 0≤2*‖v‖ by positivity)
    nlinarith only [hhZ,hh',hsm]
  have hD : D = ∑ j,c j • Qd j := by
    exact (HasFDerivAt.fun_sum (u:=Finset.univ) (fun j _ => ((hQd j).symm ▸ hDQ j).const_smul (c j))).fderiv
  have hC : C=2*S := rfl
  refine ⟨?_,?_,?_⟩
  · rw [hD,hC]
    refine (ColdStartV13.VisitLocalMomentumTableEnergy.norm_linear_sum c Qd (2*a) ?_).trans_eq (by dsimp [S]; ring)
    intro j
    rw [hQd]
    exact (opNorm_comp_le _ _).trans
      ((mul_le_mul (hL j) (hYnorm j) (norm_nonneg _) ha.le).trans_eq (by ring))
  · intro v
    let e := Real.sqrt (a*H v)
    have hB (i) : ‖T i (Z i v)‖≤e := by
      change ‖T i (s i • v)‖≤e
      by_cases hi : i=0
      · subst i
        have h0 : s 0=0 := by simp [s,node,angle]
        rw [h0,zero_smul,map_zero,norm_zero]
        exact Real.sqrt_nonneg _
      · rw [map_smul,norm_smul,Real.norm_eq_abs,← hTs i]
        exact (mul_le_mul (hz i) (hTadj i hi v) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hV := ColdStartV13.VisitLocalMomentumTableEnergy.row_direction_bound (fun i=>Qd i v) T (rootMatrix p)
      m a e F.rootBound.coe_nonneg ha.le (Real.sqrt_nonneg _) hSmall F.root_row hL (fun i=>Z i v) hB (hDT v)
    rw [hD,hC,_root_.sum_apply]
    simp only [smul_apply]
    exact (ColdStartV13.VisitLocalMomentumTableEnergy.norm_linear_sum c (fun i=>Qd i v) _ (fun i=>(norm_le_pi_norm _ i).trans hV)).trans_eq
      (by change _ = 2*S*e; dsimp only [S]; ring)
  · intro w
    let Adj := (ContinuousLinearMap.adjoint :
      (V ι→L[ℝ] V ι) ≃ₗᵢ[ℝ] (V ι→L[ℝ] V ι))
    have hh : D.adjoint = ∑ j,c j • (Qd j).adjoint := by
      change Adj D=∑ j,c j • Adj (Qd j)
      rw [hD,map_sum]
      simp only [map_smul]
    rw [hh,hC,_root_.sum_apply]
    simp only [smul_apply]
    refine (norm_sum_le _ _).trans ?_
    have hh (j : Clock p) : ‖c j • (Qd j).adjoint w‖ ≤ |c j| *(2*Real.sqrt (a*H w)) := by
      by_cases hj : j=0
      · subst j
        simp [hc]
      · rw [norm_smul,Real.norm_eq_abs,hQd,adjoint_comp,comp_apply]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact (((Yd j).adjoint).le_opNorm _).trans
          (mul_le_mul (by simpa only [LinearIsometryEquiv.norm_map] using hYnorm j)
            (hTadj j hj w) (norm_nonneg _) (by positivity))
    calc
      _ ≤ ∑ j, |c j| *(2*Real.sqrt (a*H w)) := Finset.sum_le_sum fun j _=>hh j
      _ = _ := by rw [←Finset.sum_mul]; dsimp only [S]; ring


end
end ColdStartV13.VisitInitialSupportedFibre
#print axioms ColdStartV13.VisitInitialSupportedFibre.actual_fibre_supported_energy
