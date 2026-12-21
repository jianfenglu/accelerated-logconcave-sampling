import ColdStartV13.VisitTerminalOriginalVelocityCovariance
namespace ColdStartV13.VisitTerminalLowerCurrentContinuity
open Set Real MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitTerminalActualCompactGain (safeStd)
open ColdStartV13.VisitTerminalRowLikelihood (var dvar post w)
open ColdStartV13.VisitTerminalKernelContinuity (vel)
open ColdStartV13.VisitTerminalPaidPhysical (curr)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {X K:Type*}
 [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X]
 [NormedAddCommGroup K][InnerProductSpace ℝ K][FiniteDimensional ℝ K][MeasurableSpace K][BorelSpace K]

omit [FiniteDimensional ℝ X] in
/-- Every fixed-N affine nuisance mark admits the actual joint (Y,O)
continuous Gaussian numerator, with its original Gaussian density. -/
theorem integral_joint (g:X×K→ℝ){j:ℕ}(ht:TameRatio g j)
    (R:K→X×X)(hR:Continuous R){β χ p h:ℝ}(hv:0<var β χ p h)
    (F:K→ℝ)(hF:Continuous F){D:ℝ}(hD:0≤D)(hB:∀k,|F k|≤D*(1+‖k‖)):
    let B:=fun z:X×X=>fun k:K=>g (z.1,k)*(w β χ p h (R k) z.2*F k)
    (∀z,Integrable (B z) volume) ∧ Continuous (fun z=>∫k:K,B z k):=by
  intro B
  obtain ⟨hg,A,L,c,b,M,hA,hL,hc,hb,hM,hup,hlo,hder⟩:=ht
  obtain ⟨T,hT,hG⟩:=SourceGaussianTails.polynomial_absorbed_in_gaussian hc 1
  let U:=fun k:K=>(A*D*T)*exp (-(c/2)*‖k‖^2)
  have iU:Integrable U volume:=
    (PosteriorEntropyEnvelope.gaussian_volume_integrable (show 0<c/2 by positivity)).const_mul _
  have pp(z:X×K):0<g z:=(mul_pos hL (exp_pos _)).trans_le (hlo z)
  have mB(z:X×X):Continuous (B z):=by
    have cg:Continuous (fun k:K=>g (z.1,k)):=hg.continuous.comp (continuous_const.prodMk continuous_id)
    have cw:Continuous (fun k:K=>w β χ p h (R k) z.2):=by
      unfold w VisitTerminalRowLikelihood.residual
      fun_prop
    exact cg.mul (cw.mul hF)
  have cB(k:K):Continuous (fun z:X×X=>B z k):=by
    have cg:Continuous (fun z:X×X=>g (z.1,k)):=hg.continuous.comp (continuous_fst.prodMk continuous_const)
    have cw:Continuous (fun z:X×X=>w β χ p h (R k) z.2):=by
      unfold w VisitTerminalRowLikelihood.residual
      fun_prop
    exact cg.mul (cw.mul continuous_const)
  have cap(z:X×X)(k:K):‖B z k‖≤U k:=by
    have mle:‖k‖^2≤‖(z.1,k)‖^2:=pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (z.1,k)) 2
    have hp:g (z.1,k)≤A*exp (-c*‖k‖^2):=(hup _).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
        nlinarith [mul_le_mul_of_nonneg_left mle hc.le])) hA.le)
    have hw₀:0≤w β χ p h (R k) z.2:=(VisitTerminalRowLikelihood.pos _ _ _ _ _ _).le
    have hw₁:w β χ p h (R k) z.2≤1:=VisitTerminalRowLikelihood.le_one hv _ _
    change ‖g (z.1,k)*(w β χ p h (R k) z.2*F k)‖≤U k
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (pp _).le,Real.norm_of_nonneg hw₀,Real.norm_eq_abs]
    calc
      _ ≤ (A*exp (-c*‖k‖^2))*(D*(1+‖k‖)):=mul_le_mul hp
        ((mul_le_of_le_one_left (abs_nonneg _) hw₁).trans (hB k)) (mul_nonneg hw₀ (abs_nonneg _)) (by positivity)
      _ = (A*D)*((1+‖k‖)^1*exp (-c*‖k‖^2)):=by rw [pow_one];ring
      _ ≤ U k:=(mul_le_mul_of_nonneg_left (hG ‖k‖ (norm_nonneg _)) (mul_nonneg hA.le hD)).trans_eq
        (by dsimp [U];ring)
  refine ⟨fun z=>iU.mono' (mB z).aestronglyMeasurable (ae_of_all _ (cap z)),?_⟩
  exact continuous_of_dominated (fun z=>(mB z).aestronglyMeasurable) (fun z=>ae_of_all _ (cap z))
    iU (ae_of_all _ cB)

/-- The original current direction is continuous jointly in (Y,O) at fixed
N, as a literal ratio under its own positive normalized old Haar fibre.
No joint continuity of abstract conditional distributions is assumed. -/
theorem actual (g:X×K→ℝ){j:ℕ}(ht:TameRatio g j)(hg:∀z,0<g z)
    (RW RD:(X×K)→L[ℝ]X)(N q:X)(C:X×K→L[ℝ]X)
    {s β χ p h:ℝ}(hv:0<var β χ p h)(hs:(safeStd s)^2=var β χ p h)
    (hc:∀y k,s • C (y,k)=β • (RW (N,k)+h • RD (N,k))):
    let R:=fun k:K=>(RW (N,k),RD (N,k))
    let μ:=fun y:X=>densityLaw (volume:Measure K) (fun k=>g (y,k)/(∫u:K,g (y,u)))
    Continuous (fun z:X×X=>curr (b:=β) (χ:=χ) (p:=p) (h:=h)
      (μ z.1) R (fun _=>1) q z.2):=by
  intro R μ
  let c:=dvar β χ h/(2*var β χ p h)
  let L:=(β • RD)-c • (β • (RW+h • RD))
  let F:=fun k:K=>⟪L (N,k),q⟫_ℝ
  let t:=fun z:X×X=>c*⟪z.2,q⟫_ℝ
  let H:=fun z:X×X=>fun V:K→ℝ=>∫k:K,g (z.1,k)*(w β χ p h (R k) z.2*V k)
  have rC:Continuous R:=by dsimp [R];fun_prop
  have fC:Continuous F:=by dsimp [F];fun_prop
  have tC:Continuous t:=by dsimp [t];fun_prop
  obtain ⟨D,hD,hF⟩:=VisitTerminalMixedPhysicalFibre.affine_bound L N q 0
  have hFB(k:K):|F k|≤D*(1+‖k‖):=by
    simpa only [F,real_inner_comm (L (N,k)) q,add_zero,pow_one] using hF k
  obtain ⟨iA,cA⟩:=integral_joint g ht R rC hv F fC hD hFB
  obtain ⟨iB,cB⟩:=integral_joint g ht R rC hv (fun _=>1) continuous_const (D:=1) zero_le_one
    (fun k=>by simp)
  have den(z:X×X):0<H z (fun _=>1):=by
    have co:Continuous (fun k:K=>g (z.1,k)*(w β χ p h (R k) z.2*1)):=by
      have G:Continuous (fun k:K=>g (z.1,k)):=ht.1.continuous.comp (continuous_const.prodMk continuous_id)
      have W:Continuous (fun k:K=>w β χ p h (R k) z.2):=by
        unfold w VisitTerminalRowLikelihood.residual
        fun_prop
      exact G.mul (W.mul continuous_const)
    have hPos(k:K):0<g (z.1,k)*(w β χ p h (R k) z.2*1):=
      mul_pos (hg _) (mul_pos (VisitTerminalRowLikelihood.pos _ _ _ _ _ _) one_pos)
    exact integral_pos_of_integrable_nonneg_nonzero (x:=(0:K)) co (iB z)
      (fun k=>(hPos k).le) (hPos 0).ne'
  have eV(z:X×X)(k:K):⟪vel β χ p h (R k) z.2,q⟫_ℝ=F k+t z:=by
    change ⟪β • RD (N,k)+c • (z.2-β • (RW (N,k)+h • RD (N,k))),q⟫_ℝ=_
    simp only [F,L,t,sub_apply,smul_apply,add_apply,inner_add_left,inner_sub_left,real_inner_smul_left]
    ring
  have eq(z:X×X):curr (b:=β) (χ:=χ) (p:=p) (h:=h) (μ z.1) R (fun _=>1) q z.2=
      (H z F)/(H z (fun _=>1))+t z:=by
    have E:post (μ z.1) R β χ p h z.2 (fun k=>F k+t z)=
        H z (fun k=>F k+t z)/(H z (fun _=>1)):=
      (VisitTerminalPhysicalWindowMass.actual g ht hg C R z.1 hv hs (hc z.1)).2.1 _ _
    have eH:H z (fun k=>F k+t z)=H z F+t z*(H z (fun _=>1)):=by
      have iT:Integrable (fun k:K=>t z*(g (z.1,k)*(w β χ p h (R k) z.2*1))) volume:=
        (iB z).const_mul _
      rw [←integral_const_mul]
      change (∫k:K,g (z.1,k)*(w β χ p h (R k) z.2*(F k+t z)))=_
      rw [←integral_add (iA z) iT]
      exact integral_congr_ae (ae_of_all _ (fun k=>by dsimp only;ring))
    unfold curr
    simp only [one_mul,eV]
    rw [E,eH,add_div,mul_div_assoc,div_self (den z).ne',mul_one]
  have E:Continuous (fun z:X×X=>H z F/H z (fun _=>1)+t z):=
    (cA.div cB (fun z=>(den z).ne')).add tC
  exact E.congr (fun z=>(eq z).symm)
end
end ColdStartV13.VisitTerminalLowerCurrentContinuity
#print axioms ColdStartV13.VisitTerminalLowerCurrentContinuity.integral_joint
#print axioms ColdStartV13.VisitTerminalLowerCurrentContinuity.actual
