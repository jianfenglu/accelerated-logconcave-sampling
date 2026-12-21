import ColdStartV13.VisitLocalMomentumTableEnergy
import ColdStartV13.VisitLocalLagTableEnergy

/-! The source center slice of the exact physical finite table, in the
scale x/r used by the marked estimates. The entering two Gaussian marks
are kept unchanged while the centre varies. -/

open private ColdStartV13.VisitLocalMomentumTableEnergy.row_direction_bound
  ColdStartV13.VisitLocalMomentumTableEnergy.norm_linear_sum from ColdStartV13.VisitLocalMomentumTableEnergy

open private ColdStartV13.VisitLocalOutputTableEnergy.actual_spatial_force_adjoint_eq from ColdStartV13.VisitLocalOutputTableEnergy

namespace ColdStartV13.VisitLocalCentreRowEnergy
open Set Finset MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature ColdStartV13.ObservationDerivatives
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.ImplicitRowMap
open ColdStartV13.VisitLocalMomentumTableEnergy ColdStartV13.VisitLocalOutputTableEnergy
open scoped ContDiff InnerProduct NNReal

noncomputable section
variable {ι : Type} [Fintype ι]
variable {p : ℕ} {q L r : ℝ}

def localCentreY (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1) (x : V ι)
    (A : Marks (V ι)) (v : V ι) : Cube p → V ι :=
  F.localSolve r hr hr1 (x+r • v) A.fst A.snd

def localCentreQ (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1) (x : V ι)
    (A : Marks (V ι)) (v : V ι) : Cube p → V ι :=
  localFibreQ F hr hr1 (x+r • v) A

set_option maxHeartbeats 2000000 in
/-- The center-to-marked-force derivative of the same actual signed
table, with its own Hessian sum and no assumed derivative cap. -/
theorem physical_local_centre_read_first_energy {U : V ι→ℝ} {κ a : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    (F : Frame p q L (V ι))
    (hForce : ∀ t,F.force t=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) t)
    (hLipA : (F.lip:ℝ)≤a) (hSmall : a*(F.localBound:ℝ)≤1/2)
    (x : V ι) (c : Cube p→ℝ) (A : Marks (V ι)) :
    let μ := gibbs (scaledPotential U a)
    let H := tableEnergy μ F hr hr1 x A
    let D := fderiv ℝ (fun v : V ι=>∑ j,c j • localCentreQ F hr hr1 x A v j) 0
    let C := 2*r*(∑ j, |c j|)
    ‖D‖≤C*a ∧
      (∀ v : V ι, ‖D v‖≤C*Real.sqrt (a*H v)) ∧
      (∀ w : V ι, ‖D.adjoint w‖≤C*Real.sqrt (a*H w)) := by
  intro μ H D C
  let f := fun j : Cube p=>F.force (r*scale p (q^2) L j)
  let R := fun j : Cube p=>r*scale p (q^2) L j
  let Y := localCentreY F hr hr1 x A
  let Q := localCentreQ F hr hr1 x A
  let Yd := fun j : Cube p=>fderiv ℝ (fun v=>Y v j) 0
  let Qd := fun j : Cube p=>fderiv ℝ (fun v=>Q v j) 0
  let T := fun j : Cube p=>fderiv ℝ (f j) (Y 0 j)
  let m := (F.localBound:ℝ)
  let Z := r • (ContinuousLinearMap.id ℝ (V ι))
  let H₀ := fun j w => smoothHessian μ (R j) (Y 0 j) w w
  let S := ∑ j, |c j|
  have hY₀ (j) : Y 0 j=localFibreY F hr hr1 x A j := by
    simp [Y,localCentreY,localFibreY]
  have hR (j) : 0<R j ∧ R j≤1 := by
    have h := scale_bounds (p:=p) (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor j
    exact ⟨mul_pos hr h.1,(mul_le_of_le_one_right hr.le h.2).trans hr1⟩
  have hF (j) : ContDiff ℝ 1 (f j) := by
    rw [show f j=F.force (R j) from rfl,hForce]
    exact ClockTableHessian.actual_physical_force_smooth hk ha hU hsc hLip x₀ hmode _ (hR j).1 1
  have hL (j) : ‖T j‖≤a :=
    (((hF j).differentiable one_ne_zero (Y 0 j)).hasFDerivAt.le_of_lipschitz
      (F.local_force_lip hr hr1 j)).trans hLipA
  let b := fun j=>localRight p q L r x A.fst A.snd j
  have hZR (v : V ι) (j) :
      localRight p q L r (x+r • v) A.fst A.snd j=b j+Z v := by
    simp only [localRight,b,Z,smul_apply,id_apply]
    abel
  have hS (v : V ι) (i) :
      Y v i=b i+Z v+∑ j, localMatrix p q L r i j • Q v j := by
    rw [← hZR]
    exact F.localSolve_eq r hr hr1 (x+r • v) A.fst A.snd i
  have hRight : ContDiff ℝ 1 (fun v : V ι=>localRight p q L r (x+r • v) A.fst A.snd) := by
    apply contDiff_pi.mpr
    intro j
    simp_rw [hZR]
    exact contDiff_const.add Z.contDiff
  have hY (j) : ContDiff ℝ 1 (fun v=>Y v j) := by
    have hs := solve_contDiff (localMatrix p q L r) f (F.local_force_lip hr hr1)
      hF one_ne_zero (F.local_row r hr hr1) F.local_contract
    exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Cube p=>V ι) j).contDiff.comp (hs.comp hRight)
  have hYC (j) : HasFDerivAt (fun v=>Y v j) (Yd j) 0 :=
    ((hY j).differentiable one_ne_zero 0).hasFDerivAt
  have hDQ (j) : HasFDerivAt (fun v=>Q v j) ((T j).comp (Yd j)) 0 :=
    ((hF j).differentiable one_ne_zero (Y 0 j)).hasFDerivAt.comp 0 (hYC j)
  have hQd (j) : Qd j = (T j).comp (Yd j) := (hDQ j).fderiv
  have hYd (i) : Yd i = Z+∑ j,localMatrix p q L r i j • Qd j := by
    have hD (j) : HasFDerivAt (fun v=>Q v j) (Qd j) 0 := by rw [hQd]; exact hDQ j
    have hsum := HasFDerivAt.fun_sum (u:=Finset.univ)
      (fun j _ => (hD j).const_smul (localMatrix p q L r i j))
    have hd := ((Z.hasFDerivAt (x:=0)).const_add (b i)).add hsum
    exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => by
      simpa only [Pi.add_apply,Pi.smul_apply] using hS v i)).fderiv
  have hDT (v : V ι) (i) :
      Qd i v = T i (Z v+∑ j, localMatrix p q L r i j • Qd j v) := by
    rw [hQd i,comp_apply,hYd i,add_apply,_root_.sum_apply]
    simp only [smul_apply]
  have hR' (w : V ι) (j) : 0≤H₀ j w := by
    exact (show 0≤a/(κ+a)*‖w‖^2 by positivity).trans
      ((v13_normalized_posterior_curvature hk ha (hR j).1 (hR j).2 hsc
        (hU.differentiable one_ne_zero) hLip x₀ hmode).2.1 (Y 0 j) w).1
  have hSum (w : V ι) : H w=∑ j,H₀ j w := by
    unfold H tableEnergy
    simp only [H₀,R,hY₀]
  have hH (w : V ι) : 0≤H w := by rw [hSum]; exact Finset.sum_nonneg (fun j _ => hR' w j)
  have hdom (j) (w) : H₀ j w≤H w := by
    rw [hSum]
    exact Finset.single_le_sum (fun k _ => hR' w k) (Finset.mem_univ j)
  have hTadj (j) (w) : ‖(T j).adjoint w‖≤Real.sqrt (a*H w) := by
    have hs := LocalOutputClockEnergy.actual_meanForce_adjoint_energy hk ha
      (hR j).1 (hR j).2 hU hsc hLip x₀ hmode (Y 0 j) w
    dsimp only at hs
    apply (Real.le_sqrt (norm_nonneg _) (mul_nonneg ha.le (hH w))).mpr
    change ‖(fderiv ℝ (F.force (R j)) (Y 0 j)).adjoint w‖^2≤_
    rw [hForce]
    exact hs.trans (mul_le_mul_of_nonneg_left (hdom j w) ha.le)
  have hTs (j) : (T j).adjoint=T j := by
    change (fderiv ℝ (F.force (R j)) (Y 0 j)).adjoint = _
    change _=fderiv ℝ (F.force (R j)) (Y 0 j)
    rw [hForce]
    exact ColdStartV13.VisitLocalOutputTableEnergy.actual_spatial_force_adjoint_eq
      hk ha (hR j).1 hU hsc hLip x₀ hmode (Y 0 j)
  have hZ (v : V ι) : ‖Z v‖=r*‖v‖ := by
    change ‖r • v‖=_
    rw [norm_smul,Real.norm_of_nonneg hr.le]
  have hYnorm (j) : ‖Yd j‖≤2*r := by
    apply opNorm_le_bound _ (by positivity)
    intro v
    have hB (i) : ‖T i (Z v)‖≤a*(r*‖v‖) := ((T i).le_opNorm _).trans
      (mul_le_mul (hL i) (hZ v).le (norm_nonneg _) ha.le)
    have hV := ColdStartV13.VisitLocalMomentumTableEnergy.row_direction_bound
      (fun i=>Qd i v) T (localMatrix p q L r)
      m a (a*(r*‖v‖)) F.localBound.coe_nonneg ha.le (by positivity) hSmall
      (F.local_row r hr hr1) hL (fun _=>Z v) hB (hDT v)
    rw [hYd j,add_apply,_root_.sum_apply]
    simp only [smul_apply]
    refine (norm_add_le _ _).trans ?_
    have hh := ColdStartV13.VisitLocalMomentumTableEnergy.norm_linear_sum
      (localMatrix p q L r j) (fun i=>Qd i v) _ (norm_le_pi_norm _)
    have hh' := hh.trans (mul_le_mul (F.local_row r hr hr1 j) hV (norm_nonneg _) F.localBound.coe_nonneg)
    have hp := mul_le_mul_of_nonneg_right hSmall (show 0≤2*r*‖v‖ by positivity)
    nlinarith only [add_le_add (hZ v).le hh',hp]
  have hD : D=∑ j,c j • Qd j := by
    exact (HasFDerivAt.fun_sum (u:=Finset.univ) (fun j _ => ((hQd j).symm ▸ hDQ j).const_smul (c j))).fderiv
  have hC : C=2*r*S := rfl
  refine ⟨?_,?_,?_⟩
  · rw [hD,hC]
    refine (ColdStartV13.VisitLocalMomentumTableEnergy.norm_linear_sum c Qd (2*r*a) ?_).trans_eq (by dsimp [S]; ring)
    intro j
    rw [hQd]
    exact (opNorm_comp_le _ _).trans
      ((mul_le_mul (hL j) (hYnorm j) (norm_nonneg _) ha.le).trans_eq (by ring))
  · intro v
    let e := Real.sqrt (a*H v)
    have hB (i) : ‖T i (Z v)‖≤r*e := by
      change ‖T i (r • v)‖≤_
      rw [map_smul,norm_smul,Real.norm_of_nonneg hr.le,← hTs i]
      exact mul_le_mul_of_nonneg_left (hTadj i v) hr.le
    have hV := ColdStartV13.VisitLocalMomentumTableEnergy.row_direction_bound
      (fun i=>Qd i v) T (localMatrix p q L r)
      m a (r*e) F.localBound.coe_nonneg ha.le (by positivity) hSmall
      (F.local_row r hr hr1) hL (fun _=>Z v) hB (hDT v)
    rw [hD,hC,_root_.sum_apply]
    simp only [smul_apply]
    exact (ColdStartV13.VisitLocalMomentumTableEnergy.norm_linear_sum c (fun i=>Qd i v)
      _ (fun i=>(norm_le_pi_norm _ i).trans hV)).trans_eq
      (by change _ = 2*r*S*e; dsimp only [S]; ring)
  · intro w
    let Adj := (ContinuousLinearMap.adjoint :
      (V ι→L[ℝ] V ι) ≃ₗᵢ[ℝ] (V ι→L[ℝ] V ι))
    have hh : D.adjoint = ∑ j,c j • (Qd j).adjoint := by
      change Adj D=∑ j,c j • Adj (Qd j)
      rw [hD,map_sum]
      simp only [map_smul]
    rw [hh,hC,_root_.sum_apply]
    simp only [smul_apply]
    refine (ColdStartV13.VisitLocalMomentumTableEnergy.norm_linear_sum c (fun i=>(Qd i).adjoint w)
      (2*r*Real.sqrt (a*H w)) ?_).trans_eq (by dsimp only [S]; ring)
    intro j
    rw [hQd,adjoint_comp,comp_apply]
    exact (((Yd j).adjoint).le_opNorm _).trans
      (mul_le_mul (by simpa only [LinearIsometryEquiv.norm_map] using hYnorm j)
        (hTadj j w) (norm_nonneg _) (by positivity))

end
end ColdStartV13.VisitLocalCentreRowEnergy

#print axioms ColdStartV13.VisitLocalCentreRowEnergy.physical_local_centre_read_first_energy
