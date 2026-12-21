import ColdStartV13.VisitLocalPositionClockEnergy
import ColdStartV13.VisitLocalOutputTableEnergy

/-! The non-adjoint B coefficient of the exact local lag differential,
with the same normalizations and physical Hessian prices as §6.2. -/
namespace ColdStartV13.VisitLocalLagTableEnergy

open Set Finset MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitLocalMomentumTableEnergy ColdStartV13.VisitLocalPositionClockEnergy
open ColdStartV13.VisitLocalOutputTableEnergy
open scoped ContDiff InnerProduct NNReal

noncomputable section

variable {ι : Type} [Fintype ι]
variable {p : ℕ} {q L r : ℝ}

abbrev LagSpace (E : Type*) := WithLp 2 (E×Marks E)

def gain (terminal : Bool) (q : ℝ) : ℝ :=
  if terminal then endpoint (q^2) else 0

def lagOutput (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (u : ℝ) (A : Marks (V ι)) : V ι :=
  if terminal then outForce F r x (fittedC F hr hr1 u (x,WithLp.ofLp A)) else F.force r x

def lagB (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (u : ℝ) (A : Marks (V ι)) : LagSpace (V ι) :=
  let Θ := localClock terminal F hr hr1 x u A
  let Y := lagOutput terminal F hr hr1 x u A
  WithLp.toLp 2 (Y-F.force r x,WithLp.toLp 2
    (r⁻¹ • (Θ.fst-A.fst)+gain terminal q • Y,r⁻¹ • (Θ.snd-A.snd)))

/-- Undo the relative score normalization simply by multiplying both
array slots by r. This is the literal non-adjoint part of Eq. (lag). -/
theorem lagB_exact (terminal : Bool) (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (u : ℝ) (A : Marks (V ι)) :
    let Θ := localClock terminal F hr hr1 x u A
    let Y := lagOutput terminal F hr hr1 x u A
    (lagB terminal F hr hr1 x u A).fst = Y-F.force r x ∧
    r • (lagB terminal F hr hr1 x u A).snd =
      Θ-A+WithLp.toLp 2 ((r*gain terminal q) • Y,0) := by
  intro Θ Y
  refine ⟨rfl,?_⟩
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change r • (r⁻¹ • (Θ.fst-A.fst)+gain terminal q • Y) =
      Θ.fst-A.fst+(r*gain terminal q) • Y
    simp only [smul_add,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  · change r • (r⁻¹ • (Θ.snd-A.snd)) = Θ.snd-A.snd+0
    simp only [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,add_zero]

def lagEnergy (terminal : Bool) (μ : Measure (V ι)) (F : Frame p q L (V ι)) (hr : 0<r)
    (hr1 : r≤1) (x : V ι) (u : ℝ) (A : Marks (V ι)) (w : V ι) : ℝ :=
  tableEnergy μ F hr hr1 x A w + if terminal then outputEnergy μ F hr hr1 x u A w else 0

private theorem norm_pair_bound {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (v : E) (w : F) : ‖WithLp.toLp 2 (v,w)‖≤‖v‖+‖w‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖v‖^2+‖w‖^2≤(‖v‖+‖w‖)^2
  nlinarith only [mul_nonneg (norm_nonneg v) (norm_nonneg w)]

set_option maxHeartbeats 4300000 in
/-- Literal B fields of both local lag charts after dividing the array
part by r. The input and adjoint tests charge the same physical cube
and, at the ordered output, its exact terminal Hessian. -/
theorem scheduled_lagB_first_energy {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (terminal : Bool) (x : V (Fin d)) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) (Z : Marks (V (Fin d))) :
    let p := s*B
    let a := Precision.a B K
    let q := Precision.q B K
    let F := ScheduledComparisonLaw.posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let H := lagEnergy terminal μ F hr hr1 x u Z
    let D := fderiv ℝ (lagB terminal F hr hr1 x u) Z
    let C := 8*rowBound p q+4*r
    ‖D‖≤C*a ∧
      (∀ v : Marks (V (Fin d)), ‖D v‖≤C*Real.sqrt (a*(H v.fst+H v.snd))) ∧
      (∀ w : LagSpace (V (Fin d)), ‖D.adjoint w‖≤C*Real.sqrt (a*(H w.fst+H w.snd.fst+H w.snd.snd))) := by
  intro p a q F μ H D C
  let L := (Precision.bits B K s:ℝ)
  let E := V (Fin d)
  let M := Marks E
  let f := fun t=>meanForce μ (scaledPotential U a) t
  let O := lagOutput terminal F hr hr1 x u
  let O' := fderiv ℝ O Z
  let cw := if terminal then thetaW p r (1/2) (q^2) L u 1 (1/2) else zeroRowW p q L r u
  let cg := zeroRowG p u
  let W := fun Y : M=>∑ j,cw j • localFibreQ F hr hr1 x Y j
  let G := fun Y : M=>∑ j,cg j • localFibreQ F hr hr1 x Y j
  let W' := fderiv ℝ W Z
  let G' := fderiv ℝ G Z
  let C₀ := 4*rowBound p q
  let C₁ := 2*r
  let P := fun w=>if terminal then outputEnergy μ F hr hr1 x u Z w else 0
  let T := tableEnergy μ F hr hr1 x Z
  let t := gain terminal q
  have ha : 0<a := Precision.a_pos (by omega)
  have hBoth : F.force=f ∧ (F.lip:ℝ)=a ∧ (F.localBound:ℝ)=rowBound p q := by
    unfold F ScheduledComparisonLaw.posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hB hK hdy hCut = hData
    rcases hData with ⟨hp,hq,hQ,hL,hα,hM,hcon⟩
    exact ⟨rfl,rfl,rfl⟩
  have hRow := LocalZeroGainCoordinates.scheduled_local_residual_constant hB hK hdy hCut
  have hSmall : a*(F.localBound:ℝ)≤1/2 := by rw [hBoth.2.2]; exact hRow.trans (by norm_num)
  obtain ⟨_,hq,_,hL,hα,hM,_⟩ := scheduled_row_inputs hB hK hdy hCut
  have hqQ : q^2≤1/2 := F.q_ceil
  have hF (s : ℝ) (hs : 0<s) (_ : s≤1) : ContDiff ℝ 1 (F.force s) := by
    rw [hBoth.1]
    exact ClockTableHessian.actual_physical_force_smooth hk ha hU hsc hLip x₀ hmode s hs 1
  have hQ (j : Cube p) : ContDiff ℝ 1 (fun Y : M=>localFibreQ F hr hr1 x Y j) :=
    (actualForce_contDiff F hr hr1 hF one_ne_zero j).comp
      (contDiff_const.prodMk (WithLp.prodContinuousLinearEquiv 2 ℝ E E).contDiff)
  have hcW : ∑ j, |cw j|≤rowBound p q := by
    cases terminal
    · exact (LocalZeroGainCoordinates.zeroRows_l1_le hu hr hr1 hq hqQ hL hα hM).1
    · exact pureOutputRow_l1_le hr hr1 hq hqQ hL hα hM hu
  have hcG : ∑ j, |cg j|≤rowBound p q :=
    (LocalZeroGainCoordinates.zeroRows_l1_le hu hr hr1 hq hqQ hL hα hM).2
  have hρ : 0<r*q^2 := mul_pos hr (sq_pos_of_pos hq)
  have hρ1 : r*q^2≤1 := (mul_le_of_le_one_right hr.le (hqQ.trans (by norm_num))).trans hr1
  have hPpos (w : E) : 0≤P w := by
    cases terminal
    · exact le_rfl
    · exact (show 0≤a/(κ+a)*‖w‖^2 by positivity).trans
        ((v13_normalized_posterior_curvature hk ha hρ hρ1 hsc
          (hU.differentiable one_ne_zero) hLip x₀ hmode).2.1 (outputCentre F hr hr1 x u Z) w).1
  have hTpos (w : E) : 0≤T w := by
    apply Finset.sum_nonneg
    intro j _
    have hs := scale_bounds (p:=p) (sq_pos_of_pos hq) hqQ hL j
    have hi : r*scale p (q^2) L j≤1 := (mul_le_of_le_one_right hr.le hs.2).trans hr1
    exact (show 0≤a/(κ+a)*‖w‖^2 by positivity).trans
      ((v13_normalized_posterior_curvature hk ha (mul_pos hr hs.1) hi hsc
        (hU.differentiable one_ne_zero) hLip x₀ hmode).2.1 (localFibreY F hr hr1 x Z j) w).1
  have hHpos (w : E) : 0≤H w := add_nonneg (hTpos w) (hPpos w)
  have hP_H (w : E) : P w≤H w := le_add_of_nonneg_left (hTpos w)
  have hT_H (w : E) : T w≤H w := le_add_of_nonneg_right (hPpos w)
  have ht : 0≤t ∧ t≤1 := by
    cases terminal
    · exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨Real.sqrt_nonneg _,endpoint_le_one _⟩
  have hW : ContDiff ℝ 1 W := ContDiff.sum (fun j _ => (hQ j).const_smul _)
  have hG : ContDiff ℝ 1 G := ContDiff.sum (fun j _ => (hQ j).const_smul _)
  have hO : ContDiff ℝ 1 O := by
    cases terminal
    · exact contDiff_const
    · change ContDiff ℝ 1 (fun Y : M=>F.force (r*q^2)
        (x+(r*endpoint (q^2)) • ((WithLp.fstL 2 ℝ E E) Y+W Y)))
      exact (hF _ hρ hρ1).comp (contDiff_const.add
        (((WithLp.fstL 2 ℝ E E).contDiff.add hW).const_smul _))
  let OW' := r⁻¹ • W'+t • O'
  let OG' := r⁻¹ • G'
  let Pm := (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm
  let Pu := (WithLp.prodContinuousLinearEquiv 2 ℝ E M).symm
  have hMap (Y : M) : lagB terminal F hr hr1 x u Y =
      Pu (O Y-F.force r x,Pm (r⁻¹ • W Y+t • O Y,r⁻¹ • G Y)) := by
    have hLW : (localClock terminal F hr hr1 x u Y).fst-Y.fst=W Y := by
      cases terminal
      · change (phi0 F hr hr1 u (x,WithLp.ofLp Y)).1-Y.fst=_
        rw [phi0_eq]
        exact add_sub_cancel_left _ _
      · change fittedC F hr hr1 u (x,WithLp.ofLp Y)-Y.fst=_
        unfold fittedC
        exact add_sub_cancel_left _ _
    have hLG : (localClock terminal F hr hr1 x u Y).snd-Y.snd=G Y := by
      change (phi0 F hr hr1 u (x,WithLp.ofLp Y)).2-Y.snd=_
      rw [phi0_eq]
      exact add_sub_cancel_left _ _
    change Pu (O Y-F.force r x,Pm (r⁻¹ • ((localClock terminal F hr hr1 x u Y).fst-Y.fst)+t • O Y,
      r⁻¹ • ((localClock terminal F hr hr1 x u Y).snd-Y.snd)))=_
    rw [hLW,hLG]
  have hD (v : M) : D v=WithLp.toLp 2 (O' v,WithLp.toLp 2 (OW' v,OG' v)) := by
    let dO := (hO.differentiable one_ne_zero Z).hasFDerivAt
    let dW := (hW.differentiable one_ne_zero Z).hasFDerivAt
    let dG := (hG.differentiable one_ne_zero Z).hasFDerivAt
    have hA := ((dW.const_smul r⁻¹).add (dO.const_smul t)).prodMk (dG.const_smul r⁻¹)
    have hB := Pm.toContinuousLinearMap.hasFDerivAt.comp Z hA
    have hR := Pu.toContinuousLinearMap.hasFDerivAt.comp Z ((dO.sub_const (F.force r x)).prodMk hB)
    have hp := (hR.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y=>hMap Y)).fderiv
    exact congrArg (fun P : M→L[ℝ]LagSpace E=>P v) hp
  have hDa (w : LagSpace E) : D.adjoint w=O'.adjoint w.fst+OW'.adjoint w.snd.fst+OG'.adjoint w.snd.snd := by
    apply ext_inner_left ℝ
    intro v
    rw [adjoint_inner_right,hD,WithLp.prod_inner_apply,WithLp.prod_inner_apply,
      inner_add_right,inner_add_right,adjoint_inner_right,adjoint_inner_right,adjoint_inner_right]
    change inner ℝ (O' v) w.fst + (inner ℝ (OW' v) w.snd.fst + inner ℝ (OG' v) w.snd.snd) = _
    rw [add_assoc]

  have hC₀ : 0≤C₀ := by unfold C₀ rowBound; positivity
  have hC₁ : 0≤C₁ := by dsimp only [C₁]; positivity
  have hRead (c : Cube p→ℝ) (hc : ∑ j,|c j|≤rowBound p q) :
      let K' := r⁻¹ • fderiv ℝ (fun Y : M=>∑ j,c j • localFibreQ F hr hr1 x Y j) Z
      ‖K'‖≤C₀*a ∧
        (∀ v : M,‖K' v‖≤C₀*Real.sqrt (a*(H v.fst+H v.snd))) ∧
        (∀ w : E,‖K'.adjoint w‖≤C₀*Real.sqrt (a*H w)) := by
    intro K'
    let J := fderiv ℝ (fun Y : M=>∑ j,c j • localFibreQ F hr hr1 x Y j) Z
    let K := 4*r*(∑ j,|c j|)
    have h := physical_local_read_first_energy hk ha hr hr1 hU hsc hLip x₀ hmode
      F (congrFun hBoth.1) hBoth.2.1.le hSmall x c Z
    have hE : r⁻¹*K≤C₀ := by
      have he : r⁻¹*K=4*(∑ j,|c j|) := by dsimp only [K]; field_simp
      rw [he]
      exact mul_le_mul_of_nonneg_left hc (by norm_num)
    have hi : 0≤r⁻¹ := inv_nonneg.mpr hr.le
    have hK : 0≤K := mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _=>abs_nonneg _))
    refine ⟨?_,?_,?_⟩
    · change ‖r⁻¹ • J‖≤_
      rw [norm_smul,Real.norm_of_nonneg hi]
      exact (mul_le_mul_of_nonneg_left h.1 hi).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hE ha.le)
    · intro v
      have hs : Real.sqrt (a*(T v.fst+T v.snd))≤Real.sqrt (a*(H v.fst+H v.snd)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add (hT_H _) (hT_H _)) ha.le)
      change ‖r⁻¹ • J v‖≤_
      rw [norm_smul,Real.norm_of_nonneg hi]
      refine (mul_le_mul_of_nonneg_left (h.2.1 v) hi).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul hE hs (Real.sqrt_nonneg _) hC₀
    · intro w
      have hs : Real.sqrt (a*T w)≤Real.sqrt (a*H w) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hT_H _) ha.le)
      change ‖(r⁻¹ • J).adjoint w‖≤_
      rw [map_smulₛₗ]
      change ‖r⁻¹ • J.adjoint w‖≤_
      rw [norm_smul,Real.norm_of_nonneg hi]
      refine (mul_le_mul_of_nonneg_left (h.2.2 w) hi).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul hE hs (Real.sqrt_nonneg _) hC₀
  have hWo := hRead cw hcW
  have hGo := hRead cg hcG
  have hOc : ‖O'‖≤C₁*a ∧
      (∀ v : M, ‖O' v‖≤C₁*Real.sqrt (a*(H v.fst+H v.snd))) ∧
      (∀ w : E, ‖O'.adjoint w‖≤C₁*Real.sqrt (a*H w)) := by
    cases terminal
    · have he : O'=0 := fderiv_const_apply _
      rw [he,opNorm_zero]
      have hz : (0 : M→L[ℝ] E).adjoint=0 :=
        map_zero (ContinuousLinearMap.adjoint : (M→L[ℝ]E) ≃ₗᵢ[ℝ] (E→L[ℝ]M))
      rw [hz]
      simp only [zero_apply,norm_zero]
      exact ⟨by positivity,fun _=>by positivity,fun _=>by positivity⟩
    · have hs := pureOutputRow_l1_le hr hr1 hq hqQ hL hα hM hu
      have hC : r*(1+pureOutputReadSize p q L r u*a)≤C₁ := by
        have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (show 0≤4*r by positivity)) ha.le
        change pureOutputReadSize p q L r u*a≤_ at hh
        have hh' := mul_le_mul_of_nonneg_left hRow (show 0≤4*r by positivity)
        have hw : pureOutputReadSize p q L r u*a≤1 := by linarith only [hh,hh',hr1]
        have ht' := mul_le_mul_of_nonneg_left hw hr.le
        dsimp only [C₁]
        linarith
      have h := actual_fitted_output_first_energy hk ha hr hr1 hU hsc hLip x₀ hmode
        F (congrFun hBoth.1) hBoth.2.1.le hSmall x u Z
      refine ⟨h.1.trans (mul_le_mul_of_nonneg_right hC ha.le),?_,?_⟩
      · intro v
        have he : T v.fst+T v.snd+outputEnergy μ F hr hr1 x u Z v.fst+outputEnergy μ F hr hr1 x u Z v.snd =
            H v.fst+H v.snd := by
          change _=(T v.fst+outputEnergy μ F hr hr1 x u Z v.fst)+(T v.snd+outputEnergy μ F hr hr1 x u Z v.snd)
          ring
        have h₁ : ‖O' v‖ ≤ _ := h.2.1 v
        rw [he] at h₁
        exact h₁.trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))
      · intro w
        have h₁ : ‖O'.adjoint w‖ ≤ r*(1+pureOutputReadSize p q L r u*a)*Real.sqrt (a*P w) := h.2.2 w
        exact h₁.trans (mul_le_mul hC
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hP_H w) ha.le)) (Real.sqrt_nonneg _) hC₁)
  have hTW₀ : ‖OW'‖≤(C₀+C₁)*a := by
    have hWo₀ : ‖r⁻¹ • W'‖≤C₀*a := hWo.1
    have hh : ‖t • O'‖≤C₁*a := by
      rw [norm_smul,Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left hOc.1 ht.1).trans (mul_le_of_le_one_left (by positivity) ht.2)
    exact (norm_add_le _ _).trans ((add_le_add hWo₀ hh).trans_eq (by ring))
  have hTWv (v : M) : ‖OW' v‖≤(C₀+C₁)*Real.sqrt (a*(H v.fst+H v.snd)) := by
    let A := Real.sqrt (a*(H v.fst+H v.snd))
    have hWo₁ : ‖r⁻¹ • W' v‖≤C₀*A := hWo.2.1 v
    have hn : ‖t • O' v‖≤C₁*A := by
      rw [norm_smul,Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left (hOc.2.1 v) ht.1).trans (mul_le_of_le_one_left (by positivity) ht.2)
    change ‖r⁻¹ • W' v+t • O' v‖≤_
    exact (norm_add_le _ _).trans ((add_le_add hWo₁ hn).trans_eq (by change _=(C₀+C₁)*A; ring))
  have hTWa (w : E) : ‖OW'.adjoint w‖≤(C₀+C₁)*Real.sqrt (a*H w) := by
    let A := Real.sqrt (a*H w)
    have hWo₁ : ‖(r⁻¹ • W').adjoint w‖≤C₀*A := hWo.2.2 w
    have hn : ‖(t • O').adjoint w‖≤C₁*A := by
      rw [map_smulₛₗ]
      change ‖t • O'.adjoint w‖≤_
      rw [norm_smul,Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left (hOc.2.2 w) ht.1).trans (mul_le_of_le_one_left (by positivity) ht.2)
    change ‖(r⁻¹ • W'+t • O').adjoint w‖≤_
    rw [map_add,add_apply]
    exact (norm_add_le _ _).trans ((add_le_add hWo₁ hn).trans_eq (by change _=(C₀+C₁)*A; ring))
  have hC : C=C₁+((C₀+C₁)+C₀) := by dsimp only [C,C₀,C₁]; ring
  refine ⟨?_,?_,?_⟩
  · apply opNorm_le_bound _ (by rw [hC]; positivity)
    intro v
    have hG₀ : ‖OG'‖≤C₀*a := hGo.1
    have h₁ := (O'.le_opNorm v).trans (mul_le_mul_of_nonneg_right hOc.1 (norm_nonneg _))
    have h₂ := (OW'.le_opNorm v).trans (mul_le_mul_of_nonneg_right hTW₀ (norm_nonneg _))
    have h₃ := (OG'.le_opNorm v).trans (mul_le_mul_of_nonneg_right hG₀ (norm_nonneg _))
    rw [hD,hC]
    calc
      _ ≤ ‖O' v‖+(‖OW' v‖+‖OG' v‖) :=
        (norm_pair_bound _ _).trans (add_le_add le_rfl (norm_pair_bound _ _))
      _ ≤ _ := (add_le_add h₁ (add_le_add h₂ h₃)).trans_eq (by ring)
  · intro v
    let A := Real.sqrt (a*(H v.fst+H v.snd))
    have hGv : ‖OG' v‖≤C₀*A := hGo.2.1 v
    have hOv : ‖O' v‖≤C₁*A := hOc.2.1 v
    rw [hD,hC]
    calc
      _ ≤ ‖O' v‖+(‖OW' v‖+‖OG' v‖) :=
        (norm_pair_bound _ _).trans (add_le_add le_rfl (norm_pair_bound _ _))
      _ ≤ _ := (add_le_add hOv (add_le_add (hTWv v) hGv)).trans_eq (by change _ = _ * A; ring)
  · intro w
    let A := Real.sqrt (a*(H w.fst+H w.snd.fst+H w.snd.snd))
    have h₁ : Real.sqrt (a*H w.fst)≤A :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith only [hHpos w.snd.fst,hHpos w.snd.snd]) ha.le)
    have h₂ : Real.sqrt (a*H w.snd.fst)≤A :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith only [hHpos w.fst,hHpos w.snd.snd]) ha.le)
    have h₃ : Real.sqrt (a*H w.snd.snd)≤A :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith only [hHpos w.fst,hHpos w.snd.fst]) ha.le)
    have hGd : ‖OG'.adjoint w.snd.snd‖≤C₀*Real.sqrt (a*H w.snd.snd) := hGo.2.2 _
    rw [hDa,hC]
    calc
      _ ≤ (‖O'.adjoint w.fst‖+‖OW'.adjoint w.snd.fst‖)+‖OG'.adjoint w.snd.snd‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (C₁*A+(C₀+C₁)*A)+C₀*A :=
        add_le_add (add_le_add ((hOc.2.2 _).trans (mul_le_mul_of_nonneg_left h₁ hC₁))
          ((hTWa _).trans (mul_le_mul_of_nonneg_left h₂ (add_nonneg hC₀ hC₁))))
          (hGd.trans (mul_le_mul_of_nonneg_left h₃ hC₀))
      _ = _ := by change _ = _ * A; ring

end
end ColdStartV13.VisitLocalLagTableEnergy

#print axioms ColdStartV13.VisitLocalLagTableEnergy.lagB_exact
#print axioms ColdStartV13.VisitLocalLagTableEnergy.scheduled_lagB_first_energy
