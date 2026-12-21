import ColdStartV13.VisitLocalCentreRowEnergy
import ColdStartV13.VisitComparisonChartBudget
import ColdStartV13.VisitLocalFibreInverseEnergy

open private ColdStartV13.VisitLocalFibreInverseEnergy.scheduled_inverse_small from ColdStartV13.VisitLocalFibreInverseEnergy

namespace ColdStartV13.VisitLocalJointInverseEnergy
open Set Finset MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitLocalMomentumTableEnergy ColdStartV13.VisitLocalPositionClockEnergy
open ColdStartV13.VisitLocalOutputTableEnergy ColdStartV13.VisitLocalLagTableEnergy
open ColdStartV13.VisitLocalCentreRowEnergy ColdStartV13.VisitComparisonChartBudget
open scoped ContDiff InnerProduct NNReal

noncomputable section
variable {ι : Type} [Fintype ι]
variable {p : ℕ} {q L r : ℝ}

private theorem norm_pair_bound {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (v : E) (w : F) : ‖WithLp.toLp 2 (v,w)‖≤‖v‖+‖w‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖v‖^2+‖w‖^2≤(‖v‖+‖w‖)^2
  nlinarith only [mul_nonneg (norm_nonneg v) (norm_nonneg w)]

def jointH (H : V ι→ℝ) (v : LagSpace (V ι)) : ℝ :=
  H v.fst+H v.snd.fst+H v.snd.snd

def localJointQ (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1) (x : V ι)
    (v : LagSpace (V ι)) := localFibreQ F hr hr1 (x+r • v.fst) v.snd

theorem localJointQ_contDiff (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1) (x : V ι)
    (hF : ∀ t : ℝ, 0<t → t≤1 → ContDiff ℝ 1 (F.force t)) (j : Cube p) :
    ContDiff ℝ 1 (fun v : LagSpace (V ι)=>localJointQ F hr hr1 x v j) := by
  let E := V ι
  let M := Marks E
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  let f := WithLp.fstL 2 ℝ E M
  let g := WithLp.sndL 2 ℝ E M
  have h : ContDiff ℝ 1 (fun v : LagSpace E=>(x+r • f v,e (g v))) :=
    (contDiff_const.add (f.contDiff.const_smul _)).prodMk (e.contDiff.comp g.contDiff)
  exact (actualForce_contDiff F hr hr1 hF one_ne_zero j).comp h

set_option maxHeartbeats 1700000 in
theorem physical_local_joint_read_first_energy {U : V ι→ℝ} {κ a : ℝ}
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
    let D := fderiv ℝ (fun v : LagSpace (V ι)=>∑ j,c j • localJointQ F hr hr1 x v j) (WithLp.toLp 2 (0,A))
    let C := 6*r*(∑ j,|c j|)
    ‖D‖≤C*a ∧
      (∀ v : LagSpace (V ι),‖D v‖≤C*Real.sqrt (a*jointH H v)) ∧
      (∀ w : V ι,‖D.adjoint w‖≤C*Real.sqrt (a*H w)) := by
  intro μ H D C
  let E := V ι
  let M := Marks E
  let J := LagSpace E
  let Z := (WithLp.toLp 2 (0,A) : J)
  let I := (WithLp.prodContinuousLinearEquiv 2 ℝ E M).symm
  let IX := I.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E M)
  let IA := I.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E M)
  let D₁ := fderiv ℝ (fun v : E=>∑ j,c j • ColdStartV13.VisitLocalCentreRowEnergy.localCentreQ F hr hr1 x A v j) 0
  let D₂ := fderiv ℝ (fun v : M=>∑ j,c j • localFibreQ F hr hr1 x v j) A
  let C₁ := 2*r*(∑ j,|c j|)
  let C₂ := 4*r*(∑ j,|c j|)
  have hF (t : ℝ) (ht : 0<t) (_ : t≤1) : ContDiff ℝ 1 (F.force t) := by
    rw [hForce]
    exact ClockTableHessian.actual_physical_force_smooth hk ha hU hsc hLip x₀ hmode t ht 1
  have hQ : HasFDerivAt (fun v : J=>∑ j,c j • localJointQ F hr hr1 x v j) D Z :=
    ((ContDiff.sum fun j _=>(localJointQ_contDiff F hr hr1 x hF j).const_smul _).differentiable one_ne_zero Z).hasFDerivAt
  have hX : HasFDerivAt (fun v : E=>I (v,A)) IX 0 := by
    have he := (IX.hasFDerivAt (x:=0)).add_const (I (0,A))
    refine he.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v=>?_ )
    change I (v,A)=I (v,0)+I (0,A)
    rw [← I.map_add]
    congr 1
    exact (Prod.ext (add_zero _).symm (zero_add _).symm)
  have hA : HasFDerivAt (fun v : M=>I (0,v)) IA A := IA.hasFDerivAt
  have h₁ : D₁=D.comp IX := by
    have hQ' : HasFDerivAt (fun v : J=>∑ j,c j • localJointQ F hr hr1 x v j) D (I (0,A)) := hQ
    exact (hQ'.comp 0 hX).fderiv
  have h₂ : D₂=D.comp IA := by
    have hh := (hQ.comp A hA).fderiv
    change fderiv ℝ (fun v : M=>∑ j,c j • localFibreQ F hr hr1 (x+r • (0:E)) v j) A = _ at hh
    simpa only [smul_zero,add_zero] using hh
  have hd (v : J) : D v=D₁ v.fst+D₂ v.snd := by
    rw [h₁,h₂]
    change D v = D (IX v.fst)+D (IA v.snd)
    rw [← map_add]
    congr 1
    change v=I (v.fst,0)+I (0,v.snd)
    rw [← I.map_add]
    apply WithLp.ofLp_injective
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  have hAdj (w : E) : D.adjoint w=WithLp.toLp 2 (D₁.adjoint w,D₂.adjoint w) := by
    apply ext_inner_left ℝ
    intro v
    rw [adjoint_inner_right,hd,inner_add_left,WithLp.prod_inner_apply]
    change _=inner ℝ v.fst (D₁.adjoint w)+inner ℝ v.snd (D₂.adjoint w)
    rw [adjoint_inner_right,adjoint_inner_right]
  have hc := physical_local_centre_read_first_energy hk ha hr hr1 hU hsc hLip x₀ hmode F hForce hLipA hSmall x c A
  have hf := physical_local_read_first_energy hk ha hr hr1 hU hsc hLip x₀ hmode F hForce hLipA hSmall x c A
  have hC : C=C₁+C₂ := by dsimp only [C,C₁,C₂]; ring
  have hC₁ : 0≤C₁ := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _=>abs_nonneg _)
  have hC₂ : 0≤C₂ := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _=>abs_nonneg _)
  have hH (w : E) : 0≤H w := by
    apply Finset.sum_nonneg
    intro j _
    have hs := scale_bounds (p:=p) (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor j
    have hi : r*scale p (q^2) L j≤1 := (mul_le_of_le_one_right hr.le hs.2).trans hr1
    exact (show 0≤a/(κ+a)*‖w‖^2 by positivity).trans
      ((v13_normalized_posterior_curvature hk ha (mul_pos hr hs.1) hi hsc
        (hU.differentiable one_ne_zero) hLip x₀ hmode).2.1 (localFibreY F hr hr1 x A j) w).1
  refine ⟨?_,?_,?_⟩
  · apply opNorm_le_bound _ (by rw [hC]; positivity)
    intro v
    have h₁ : ‖D₁‖≤C₁*a := hc.1
    have h₂ : ‖D₂‖≤C₂*a := hf.1
    rw [hd,hC]
    calc
      _ ≤ ‖D₁ v.fst‖+‖D₂ v.snd‖ := norm_add_le _ _
      _ ≤ (C₁*a)*‖v‖+(C₂*a)*‖v‖ := add_le_add
        ((D₁.le_opNorm _).trans (mul_le_mul h₁ (WithLp.norm_fst_le E v) (norm_nonneg _) (by positivity)))
        ((D₂.le_opNorm _).trans (mul_le_mul h₂ (WithLp.norm_snd_le E v) (norm_nonneg _) (by positivity)))
      _ = _ := by ring
  · intro v
    let e := Real.sqrt (a*jointH H v)
    have h₁ : Real.sqrt (a*H v.fst)≤e :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (show H v.fst≤H v.fst+H v.snd.fst+H v.snd.snd by linarith only [hH v.snd.fst,hH v.snd.snd]) ha.le)
    have h₂ : Real.sqrt (a*(H v.snd.fst+H v.snd.snd))≤e :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (show H v.snd.fst+H v.snd.snd≤H v.fst+H v.snd.fst+H v.snd.snd by linarith only [hH v.fst]) ha.le)
    have hh₁ : ‖D₁ v.fst‖≤C₁*Real.sqrt (a*H v.fst) := hc.2.1 _
    have hh₂ : ‖D₂ v.snd‖≤C₂*Real.sqrt (a*(H v.snd.fst+H v.snd.snd)) := hf.2.1 _
    rw [hd,hC]
    exact (norm_add_le _ _).trans ((add_le_add
      (hh₁.trans (mul_le_mul_of_nonneg_left h₁ hC₁))
      (hh₂.trans (mul_le_mul_of_nonneg_left h₂ hC₂))).trans_eq (by change _= (C₁+C₂)*e; ring))
  · intro w
    let e := Real.sqrt (a*H w)
    have h₁ : ‖D₁.adjoint w‖≤C₁*e := hc.2.2 _
    have h₂ : ‖D₂.adjoint w‖≤C₂*e := hf.2.2 _
    rw [hAdj,hC]
    exact (norm_pair_bound _ _).trans ((add_le_add h₁ h₂).trans_eq (by change _=(C₁+C₂)*e; ring))

private theorem inverse_diagonal_threeQuarters {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : E→L[ℝ]E) (hA : ‖A‖≤3/4) :
    let N := Ring.inverse (1+A)-1
    ‖N‖≤4*‖A‖ ∧
      (∀ v : E, ‖N v‖≤4*‖A v‖) ∧
      (∀ v : E, ‖N.adjoint v‖≤4*‖A.adjoint v‖) := by
  intro N
  obtain ⟨U,hU,hNorm⟩ := small_operator_inverse (by norm_num : (3/4:ℝ)<1) hA
  let S := (U.symm : E→L[ℝ]E)
  let W : (E→L[ℝ]E)ˣ := ⟨U,S,by ext1 v; exact U.apply_symm_apply v,by ext1 v; exact U.symm_apply_apply v⟩
  have hW : (W : E→L[ℝ]E)=1+A := hU
  have hS : Ring.inverse (1+A)=S := by rw [← hW,Ring.inverse_unit]; rfl
  have hSn : ‖S‖≤4 := hNorm.trans_eq (by norm_num)
  have hNₗ : N=-(S.comp A) := by
    change Ring.inverse (1+A)-1=_
    rw [hS]
    ext1 v
    have hv := U.symm_apply_apply v
    change S ((U : E→L[ℝ]E) v)=v at hv
    rw [hU,add_apply] at hv
    change S (v+A v)=v at hv
    rw [map_add] at hv
    change S v-v = -(S (A v))
    calc
      S v-v = S v-(S v+S (A v)) := congrArg (fun q=>S v-q) hv.symm
      _ = _ := by abel
  have hNᵣ : N=-(A.comp S) := by
    change Ring.inverse (1+A)-1=_
    rw [hS]
    ext1 v
    have hv := U.apply_symm_apply v
    change (U : E→L[ℝ]E) (S v)=v at hv
    rw [hU,add_apply] at hv
    change S v+A (S v)=v at hv
    change S v-v = -(A (S v))
    calc
      S v-v = S v-(S v+A (S v)) := congrArg (fun q=>S v-q) hv.symm
      _ = _ := by abel
  refine ⟨?_,?_,?_⟩
  · rw [hNₗ,norm_neg]
    exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right hSn (norm_nonneg _))
  · intro v
    rw [hNₗ,neg_apply,norm_neg,comp_apply]
    exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_right hSn (norm_nonneg _))
  · intro v
    rw [hNᵣ,map_neg,adjoint_comp,neg_apply,norm_neg,comp_apply]
    exact (S.adjoint.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (by simpa only [LinearIsometryEquiv.norm_map] using hSn) (norm_nonneg _))


/-- Normalized joint chart, with literal center identity. At (0,A) its
physical center is x, and the center derivative slot is measured in x/r. -/
def jointClock (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (u : ℝ) (v : LagSpace (V ι)) : LagSpace (V ι) :=
  WithLp.toLp 2 (v.fst,localClock terminal F hr hr1 (x+r • v.fst) u v.snd)

set_option maxHeartbeats 2800000 in
/-- Full scheduled joint lag inverse minus identity, including the
centre-to-array block, for each actual physical clock endpoint. This
is precisely the unsymmetrized zeroth inverse field in Eq. (lag).
Its adjoint has the same bound with the two cuts interchanged. -/
theorem scheduled_joint_clock_inverse_energy {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) (A : Marks (V (Fin d))) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let H := jointH (tableEnergy μ F hr hr1 x A)
    let N := Ring.inverse (fderiv ℝ (jointClock terminal F hr hr1 x u) (WithLp.toLp 2 (0,A)))-1
    let C := 48*r*rowBound p q
    ‖N‖≤C*a ∧ (∀ v,‖N v‖≤C*Real.sqrt (a*H v)) ∧
      (∀ v,‖N.adjoint v‖≤C*Real.sqrt (a*H v)) := by
  intro p a q F μ H N C
  let L := (Precision.bits B K s:ℝ)
  let E := V (Fin d)
  let M := Marks E
  let V₀ := LagSpace E
  let Z : V₀ := WithLp.toLp 2 (0,A)
  let f := fun t=>meanForce μ (scaledPotential U a) t
  let Y := jointClock terminal F hr hr1 x u
  let D := fderiv ℝ Y Z-1
  let C₀ := 6*r*rowBound p q
  let T := tableEnergy μ F hr hr1 x A
  let cw := if terminal then thetaW p r (1/2) (q^2) L u 1 (1/2) else zeroRowW p q L r u
  let cg := zeroRowG p u
  let W := fun v : V₀=>∑ j,cw j • localJointQ F hr hr1 x v j
  let G := fun v : V₀=>∑ j,cg j • localJointQ F hr hr1 x v j
  let W' := fderiv ℝ W Z
  let G' := fderiv ℝ G Z
  let I := (WithLp.prodContinuousLinearEquiv 2 ℝ E M).symm
  let I' := (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm
  let IA := I.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E M)
  have ha : 0<a := Precision.a_pos (by omega)
  have hBoth : F.force=f ∧ (F.lip:ℝ)=a ∧ (F.localBound:ℝ)=rowBound p q := by
    unfold F ScheduledComparisonLaw.posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hB hK hdy hCut = hData
    rcases hData with ⟨hp,hq,hQ,hL,hα,hM,hcon⟩
    exact ⟨rfl,rfl,rfl⟩
  have hSmall : a*(F.localBound:ℝ)≤1/2 := by
    rw [hBoth.2.2]
    exact (LocalZeroGainCoordinates.scheduled_local_residual_constant hB hK hdy hCut).trans (by norm_num)
  obtain ⟨_,hq,_,hL,hα,hM,_⟩ := scheduled_row_inputs hB hK hdy hCut
  have hqQ : q^2≤1/2 := F.q_ceil
  have hcW : ∑ j,|cw j|≤rowBound p q := by
    cases terminal
    · exact (LocalZeroGainCoordinates.zeroRows_l1_le hu hr hr1 hq hqQ hL hα hM).1
    · exact pureOutputRow_l1_le hr hr1 hq hqQ hL hα hM hu
  have hcG : ∑ j,|cg j|≤rowBound p q :=
    (LocalZeroGainCoordinates.zeroRows_l1_le hu hr hr1 hq hqQ hL hα hM).2
  have hF (t : ℝ) (ht : 0<t) (_ : t≤1) : ContDiff ℝ 1 (F.force t) := by
    rw [hBoth.1]
    exact ClockTableHessian.actual_physical_force_smooth hk ha hU hsc hLip x₀ hmode t ht 1
  have hW : ContDiff ℝ 1 W :=
    ContDiff.sum (fun j _ => (localJointQ_contDiff F hr hr1 x hF j).const_smul _)
  have hG : ContDiff ℝ 1 G :=
    ContDiff.sum (fun j _ => (localJointQ_contDiff F hr hr1 x hF j).const_smul _)
  have hY (v : V₀) : Y v=v+IA (I' (W v,G v)) := by
    let x' := x+r • v.fst
    let b := v.snd
    have hW' : (localClock terminal F hr hr1 x' u b).fst=b.fst+W v := by
      cases terminal
      · change (phi0 F hr hr1 u (x',WithLp.ofLp b)).1=_
        rw [phi0_eq]
        rfl
      · rfl
    have hG' : (localClock terminal F hr hr1 x' u b).snd=b.snd+G v := by
      change (phi0 F hr hr1 u (x',WithLp.ofLp b)).2=_
      rw [phi0_eq]
      rfl
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change v.fst=v.fst+0
      exact (add_zero _).symm
    · apply WithLp.ofLp_injective
      exact Prod.ext hW' hG'
  have hD (v : V₀) : D v=WithLp.toLp 2 (0,WithLp.toLp 2 (W' v,G' v)) := by
    have h' := I'.toContinuousLinearMap.hasFDerivAt.comp Z
      (((hW.differentiable one_ne_zero Z).hasFDerivAt).prodMk ((hG.differentiable one_ne_zero Z).hasFDerivAt))
    have h'' := IA.hasFDerivAt.comp Z h'
    have h := ((hasFDerivAt_id Z).add h'').congr_of_eventuallyEq (Filter.Eventually.of_forall hY)
    change (fderiv ℝ Y Z-1) v=_
    rw [h.fderiv]
    change ((1 : V₀→L[ℝ]V₀)+IA.comp (I'.toContinuousLinearMap.comp (W'.prod G'))-1) v = _
    rw [add_sub_cancel_left]
    rfl
  have hDa (w : V₀) : D.adjoint w=W'.adjoint w.snd.fst+G'.adjoint w.snd.snd := by
    apply ext_inner_left ℝ
    intro v
    rw [adjoint_inner_right,hD,WithLp.prod_inner_apply,WithLp.prod_inner_apply,
      inner_add_right,adjoint_inner_right,adjoint_inner_right]
    change inner ℝ (0:E) w.fst + (inner ℝ (W' v) w.snd.fst+inner ℝ (G' v) w.snd.snd)=_
    rw [inner_zero_left,zero_add]
  have hC₀ : 0≤C₀ := by dsimp only [C₀,rowBound]; positivity
  have hW₀ := physical_local_joint_read_first_energy hk ha hr hr1 hU hsc hLip x₀ hmode
    F (congrFun hBoth.1) hBoth.2.1.le hSmall x cw A
  have hG₀ := physical_local_joint_read_first_energy hk ha hr hr1 hU hsc hLip x₀ hmode
    F (congrFun hBoth.1) hBoth.2.1.le hSmall x cg A
  have hCW : 6*r*(∑ j, |cw j|)≤C₀ := mul_le_mul_of_nonneg_left hcW (by positivity)
  have hCG : 6*r*(∑ j, |cg j|)≤C₀ := mul_le_mul_of_nonneg_left hcG (by positivity)
  have hNorm (j k : E) :
      ‖WithLp.toLp 2 ((0:E),WithLp.toLp 2 (j,k))‖≤‖j‖+‖k‖ := by
    rw [WithLp.norm_toLp_snd 2 E M]
    exact norm_pair_bound _ _
  have hDn : ‖D‖≤(2*C₀)*a := by
    apply opNorm_le_bound _ (by positivity)
    intro v
    have hW' : ‖W'‖≤C₀*a := hW₀.1.trans (mul_le_mul_of_nonneg_right hCW ha.le)
    have hG' : ‖G'‖≤C₀*a := hG₀.1.trans (mul_le_mul_of_nonneg_right hCG ha.le)
    rw [hD]
    refine (hNorm _ _).trans (?_ : ‖W' v‖+‖G' v‖≤_)
    exact (add_le_add ((W'.le_opNorm _).trans (mul_le_mul_of_nonneg_right hW' (norm_nonneg _)))
      ((G'.le_opNorm _).trans (mul_le_mul_of_nonneg_right hG' (norm_nonneg _)))).trans_eq (by ring)
  have hDv (v : V₀) : ‖D v‖≤(2*C₀)*Real.sqrt (a*H v) := by
    have hW' : ‖W' v‖≤C₀*Real.sqrt (a*H v) :=
      (hW₀.2.1 _).trans (mul_le_mul_of_nonneg_right hCW (Real.sqrt_nonneg _))
    have hG' : ‖G' v‖≤C₀*Real.sqrt (a*H v) :=
      (hG₀.2.1 _).trans (mul_le_mul_of_nonneg_right hCG (Real.sqrt_nonneg _))
    rw [hD]
    exact (hNorm _ _).trans ((add_le_add hW' hG').trans_eq (by ring))
  have hH (w : E) : 0≤T w := by
    apply Finset.sum_nonneg
    intro j _
    have hs := scale_bounds (p:=p) (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor j
    have hi : r*scale p (q^2) L j≤1 := (mul_le_of_le_one_right hr.le hs.2).trans hr1
    exact (show 0≤a/(κ+a)*‖w‖^2 by positivity).trans
      ((v13_normalized_posterior_curvature hk ha (mul_pos hr hs.1) hi hsc
        (hU.differentiable one_ne_zero) hLip x₀ hmode).2.1 (localFibreY F hr hr1 x A j) w).1
  have hDadj (w : V₀) : ‖D.adjoint w‖≤(2*C₀)*Real.sqrt (a*H w) := by
    have hW' : ‖W'.adjoint w.snd.fst‖≤C₀*Real.sqrt (a*T w.snd.fst) :=
      (hW₀.2.2 _).trans (mul_le_mul_of_nonneg_right hCW (Real.sqrt_nonneg _))
    have hG' : ‖G'.adjoint w.snd.snd‖≤C₀*Real.sqrt (a*T w.snd.snd) :=
      (hG₀.2.2 _).trans (mul_le_mul_of_nonneg_right hCG (Real.sqrt_nonneg _))
    have ht₁ : T w.snd.fst≤H w := by
      change _≤T w.fst+T w.snd.fst+T w.snd.snd
      linarith only [hH w.fst,hH w.snd.snd]
    have ht₂ : T w.snd.snd≤H w := by
      change _≤T w.fst+T w.snd.fst+T w.snd.snd
      linarith only [hH w.fst,hH w.snd.fst]
    rw [hDa]
    exact (norm_add_le _ _).trans ((add_le_add
      (hW'.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht₁ ha.le)) hC₀))
      (hG'.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht₂ ha.le)) hC₀))).trans_eq (by ring))
  have hDn' : ‖D‖≤3/4 := by
    have hh := ColdStartV13.VisitLocalFibreInverseEnergy.scheduled_inverse_small
      hB hK hdy hCut (r:=1) (by norm_num) le_rfl
    have hh' : (8*rowBound p q+4)*a≤1/2 := by simpa only [one_mul,mul_one] using hh
    have ha' : 0≤rowBound p q*a := by unfold rowBound; positivity
    have C' : (2*C₀)*a≤3/4 := by
      dsimp only [C₀]
      calc
        _ = 12*r*(rowBound p q*a) := by ring
        _ ≤ 12*1*(rowBound p q*a) := by gcongr
        _ ≤ _ := by nlinarith only [hh',ha.le]
    exact hDn.trans C'
  have hInv := inverse_diagonal_threeQuarters D hDn'
  have hN : N=Ring.inverse (1+D)-1 := by
    change Ring.inverse (fderiv ℝ Y Z)-1=_
    have he : (1+D)=fderiv ℝ Y Z := by dsimp only [D]; abel
    rw [he]
  have hC : C=4*(2*C₀) := by dsimp only [C,C₀]; ring
  rw [hN,hC]
  refine ⟨hInv.1.trans ((mul_le_mul_of_nonneg_left hDn (by norm_num)).trans_eq (by ring)),?_,?_⟩
  · intro v
    exact (hInv.2.1 v).trans ((mul_le_mul_of_nonneg_left (hDv v) (by norm_num)).trans_eq (by ring))
  · intro v
    exact (hInv.2.2 v).trans ((mul_le_mul_of_nonneg_left (hDadj v) (by norm_num)).trans_eq (by ring))

end
end ColdStartV13.VisitLocalJointInverseEnergy

#print axioms ColdStartV13.VisitLocalJointInverseEnergy.physical_local_joint_read_first_energy

#print axioms ColdStartV13.VisitLocalJointInverseEnergy.scheduled_joint_clock_inverse_energy
