import ColdStartV13.VisitScheduledMarkTable

namespace ColdStartV13.VisitCoefficientLocalBareSmooth
open Set Finset MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.VisitLocalMomentumTableEnergy
open ColdStartV13.VisitLocalLagTableEnergy ColdStartV13.VisitLocalOutputTableEnergy
open scoped ContDiff
noncomputable section

/-- The precise non-adjoint lag, velocity and residual maps are jointly
C¹ in the actual entering center and its two Gaussian input rows.
For velocity use the exact finite coefficient derivatives, so this
also applies at printed endpoint clock values. -/
theorem actual_three {A K s d : ℕ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : V (Fin d)→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x) (terminal : Bool) (u : ℝ) :
    let E := V (Fin d)
    let F := ScheduledComparisonLaw.posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hmode
    ContDiff ℝ 1 (fun z : E×Marks E=>lagB terminal F hr hr1 z.1 u z.2) ∧
      ContDiff ℝ 1 (fun z : E×Marks E=>deriv (fun t=>localClock terminal F hr hr1 z.1 t z.2) u) ∧
      ContDiff ℝ 1 (fun z : E×Marks E=>localResidual F hr hr1 u (z.1,WithLp.ofLp z.2)) := by
  intro E F
  let p := s*A
  let q := Precision.q A K
  let L := (Precision.bits A K s:ℝ)
  let a := Precision.a A K
  let P := (WithLp.prodContinuousLinearEquiv 2 ℝ E E)
  let Q := (WithLp.prodContinuousLinearEquiv 2 ℝ E (Marks E))
  let raw := fun z : E×Marks E=>(z.1,P z.2)
  have hx : ContDiff ℝ 1 (fun z : E×Marks E=>z.1) := contDiff_fst
  have hw : ContDiff ℝ 1 (fun z : E×Marks E=>(P z.2).1) := contDiff_fst.comp (P.contDiff.comp contDiff_snd)
  have hg : ContDiff ℝ 1 (fun z : E×Marks E=>(P z.2).2) := contDiff_snd.comp (P.contDiff.comp contDiff_snd)
  have hraw : ContDiff ℝ 1 raw := hx.prodMk (P.contDiff.comp contDiff_snd)
  have ha : 0<a := Precision.a_pos (by omega)
  have hForce (v : ℝ) (hv : 0<v) (_ : v≤1) : ContDiff ℝ 1 (F.force v) := by
    have hh : F.force=fun v=>meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) v := by
      unfold F ScheduledComparisonLaw.posteriorFrame scheduledFrame
      generalize scheduled_row_inputs hA hK hdy hCut = hData
      rcases hData with ⟨hp,hq,hQ,hL,hα,hM,hcon⟩
      rfl
    rw [hh]
    exact ClockTableHessian.actual_physical_force_smooth hk ha hU hsc hLip x₀ hmode v hv 1
  have hf (j : Cube p) : ContDiff ℝ 1 (fun z : E×Marks E=>actualForce F hr hr1 (raw z) j) :=
    (actualForce_contDiff F hr hr1 hForce one_ne_zero j).comp hraw
  have hsum (w : Cube p→ℝ) :
      ContDiff ℝ 1 (fun z : E×Marks E=>∑ j,w j • actualForce F hr hr1 (raw z) j) :=
    ContDiff.sum fun j _=>(hf j).const_smul _
  have hC : ContDiff ℝ 1 (fun z : E×Marks E=>fittedC F hr hr1 u (raw z)) :=
    hw.add (hsum _)
  have hφ : ContDiff ℝ 1 (fun z : E×Marks E=>phi0 F hr hr1 u (raw z)) := by
    simp_rw [phi0_eq]
    exact (hw.add (hsum _)).prodMk (hg.add (hsum _))
  have hG : ContDiff ℝ 1 (fun z : E×Marks E=>fittedG F hr hr1 u (raw z)) := hφ.snd
  have hW : ContDiff ℝ 1 (fun z : E×Marks E=>wClock terminal F hr hr1 z.1 u z.2) := by
    cases terminal
    · exact hφ.fst
    · exact hC
  have hΘ : ContDiff ℝ 1 (fun z : E×Marks E=>localClock terminal F hr hr1 z.1 u z.2) :=
    P.symm.contDiff.comp (hW.prodMk hG)
  have hΘw := contDiff_fst.comp (P.contDiff.comp hΘ)
  have hΘg := contDiff_snd.comp (P.contDiff.comp hΘ)
  have hOut : ContDiff ℝ 1 (fun z : E×Marks E=>outForce F r z.1 (fittedC F hr hr1 u (raw z))) := by
    have hq : 0<q := F.q_pos
    have hq2 : q^2≤1 := F.q_ceil.trans (by norm_num)
    exact (hForce (r*q^2) (mul_pos hr (sq_pos_of_pos hq))
      ((mul_le_mul_of_nonneg_left hq2 hr.le).trans (by simpa only [mul_one] using hr1))).comp (hx.add (hC.const_smul _))
  have hBase : ContDiff ℝ 1 (fun z : E×Marks E=>F.force r z.1) := (hForce r hr hr1).comp hx
  have hLY : ContDiff ℝ 1 (fun z : E×Marks E=>lagOutput terminal F hr hr1 z.1 u z.2) := by
    cases terminal
    · exact hBase
    · exact hOut
  have hvW : ContDiff ℝ 1 (fun z : E×Marks E=>deriv (fun t=>wClock terminal F hr hr1 z.1 t z.2) u) := by
    simp_rw [(actual_wClock_hasDerivAt terminal F hr hr1 _ u _).deriv]
    exact hsum _
  have hvG : ContDiff ℝ 1 (fun z : E×Marks E=>deriv (fun t=>fittedG F hr hr1 t (raw z)) u) := by
    simp_rw [(fittedG_hasDerivAt F hr hr1 u _).deriv]
    exact (hsum _).const_smul _
  refine ⟨?_,?_,?_⟩
  · exact Q.symm.contDiff.comp ((hLY.sub hBase).prodMk (P.symm.contDiff.comp
      ((((hΘw.sub hw).const_smul _).add (hLY.const_smul _)).prodMk ((hΘg.sub hg).const_smul _))))
  · have h : (fun z : E×Marks E=>deriv (fun t=>localClock terminal F hr hr1 z.1 t z.2) u)=
          fun z=>P.symm (deriv (fun t=>wClock terminal F hr hr1 z.1 t z.2) u,
            deriv (fun t=>fittedG F hr hr1 t (raw z)) u) := by
      funext z
      have h₁ := actual_wClock_hasDerivAt terminal F hr hr1 z.1 u z.2
      have h₂ := fittedG_hasDerivAt F hr hr1 u (raw z)
      exact (P.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u (h₁.prodMk h₂)).deriv.trans
        (congrArg₂ (fun v w : E=>P.symm (v,w)) h₁.deriv.symm h₂.deriv.symm)
    rw [h]
    exact P.symm.contDiff.comp (hvW.prodMk hvG)
  · exact ((hBase.sub hOut).const_smul _).sub hvG

#print axioms actual_three
end
end ColdStartV13.VisitCoefficientLocalBareSmooth
