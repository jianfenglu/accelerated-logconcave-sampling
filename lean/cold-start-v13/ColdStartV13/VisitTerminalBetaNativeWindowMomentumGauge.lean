import ColdStartV13.VisitPositionMixedScore

namespace ColdStartV13.VisitTerminalBetaNativeWindowMomentumGauge
open Real MeasureTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitPositionMixedScore (momScore momScore_eq_gradient)
noncomputable section
variable {I : Type*} [Fintype I]
local notation "X" => ColdStartV13.GaussianSobolev.V I

/-- The full actual joint log gives one continuous representative of the
original fixed-N momentum score. Its original N-mass normalization is
constant in both varying coordinates; neither a uniform estimate in N
nor differentiability of the N normalizer is needed. -/
theorem actual (F : (X×X)×X→ℝ) (hF : ContDiff ℝ 2 F) (hP : ∀x,0<F x)
    (J : X→ℝ) (hJ : ContDiff ℝ 2 J) (M : X→(X×X)→ℝ) (c q : X→ℝ)
    (hc : ∀N,0<c N) (h : ∀N y o,F ((y,N),o)=c N*M N (y,o)) :
    let L := fun N (z : X×X)=>log (M N z)+J z.1+‖z.2‖^2/2+q N
    let K := fun z : (X×X)×X=>log (F z)+J z.1.1+‖z.2‖^2/2
    let A := ContinuousLinearMap.inr ℝ (X×X) X
    let W := fun z=> (toDual ℝ X).symm ((fderiv ℝ K z).comp A)
    (∀N z,0<M N z) ∧ (∀N,ContDiff ℝ 2 (L N)) ∧ ContDiff ℝ 2 K ∧
      Continuous W ∧ ∀y N o,momScore (L N) (y,o)=W ((y,N),o) := by
  intro L K A W
  have hM (N : X) : M N=fun z=>F ((z.1,N),z.2)/c N := by
    funext z
    rw [h,mul_div_cancel_left₀ _ (hc N).ne']
  have hpos (N : X) (z : X×X) : 0<M N z := by
    rw [hM N]
    exact div_pos (hP _) (hc N)
  have hMc (N : X) : ContDiff ℝ 2 (M N) := by
    rw [hM N]
    exact (hF.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)).div_const _
  have hL (N : X) : ContDiff ℝ 2 (L N) := by
    dsimp only [L]
    exact (((((hMc N).log (fun x=>(hpos N x).ne')).add
      (hJ.comp contDiff_fst)).add ((contDiff_snd.norm_sq ℝ).div_const _)).add contDiff_const)
  have hK : ContDiff ℝ 2 K := by
    dsimp only [K]
    exact ((hF.log (fun x=>(hP x).ne')).add (hJ.comp (contDiff_fst.comp contDiff_fst))).add
      ((contDiff_snd.norm_sq ℝ).div_const _)
  have hW : Continuous W := (toDual ℝ X).symm.continuous.comp
    ((hK.continuous_fderiv (by norm_num)).clm_comp continuous_const)
  refine ⟨hpos,hL,hK,hW,?_⟩
  intro y N o
  rw [momScore_eq_gradient (L N) (y,o) ((hL N).differentiable (by norm_num) (y,o))]
  have hS : HasFDerivAt (fun u : X=>K ((y,N),u)) ((fderiv ℝ K ((y,N),o)).comp A) o := by
    have hI : (0 : X→L[ℝ](X×X)).prod (ContinuousLinearMap.id ℝ X)=A := by
      ext1 u
      rfl
    have hA : HasFDerivAt (fun u : X=>((y,N),u)) A o := by
      rw [←hI]
      exact (hasFDerivAt_const (y,N) o).prodMk (hasFDerivAt_id o)
    exact ((hK.differentiable (by norm_num) ((y,N),o)).hasFDerivAt.comp o hA)
  have hEq : (fun u : X=>L N (y,u))=fun u=>K ((y,N),u)+(q N-log (c N)) := by
    funext u
    dsimp only [L,K]
    rw [h,log_mul (hc N).ne' (hpos N (y,u)).ne']
    ring
  unfold gradient
  rw [hEq,(hS.add_const _).fderiv]

end
end ColdStartV13.VisitTerminalBetaNativeWindowMomentumGauge
#print axioms ColdStartV13.VisitTerminalBetaNativeWindowMomentumGauge.actual
