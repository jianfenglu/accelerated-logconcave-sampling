import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitTerminalNoisyRow
import ColdStartV13.VisitTerminalPaddedFrame
import ColdStartV13.VisitTerminalDiscardedFrame
import ColdStartV13.VisitTerminalBetaRowNormal

namespace ColdStartV13.V0903DiagonalFactor

open Real MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitTerminalPaddedFrame
open ColdStartV13.VisitTerminalRankLift
open ColdStartV13.VisitTerminalNoisyRow (Lmap Lmap_apply lift lift_apply lift_fixed)
open ColdStartV13.VisitTerminalBetaReadVelocity (row)
open ColdStartV13.VisitTerminalBetaRowNormal (betaPath)
open ColdStartV13.VisitTerminalJointFactor (gain_sq)
noncomputable section

variable {m : ℕ} {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- At the genuine diagonal, not the comparison p+2 window, the normalized
finite-p row lives entirely in the two-slot lift. In particular, the residual
Gaussian is exactly the same old G, not merely equal in distribution. -/
theorem physical (η : Fin m→ℝ) (i : Fin m) (hm : ∑j,(η j)^2≤1/128)
    {p : ℝ} (hp : 10≤p) (B : C m→L[ℝ]E) (G : E) :
    let χ := (rho η)⁻¹^2
    let l := ldir η
    let e := act η
    let n := ncol η i
    let b := gain p
    let v := b⁻¹ • L l p χ e
    let P := lift B l p χ G
    let a := betaPath e (e-l) b
    (P n,P v)=(B n,B a.1+a.2 • G) := by
  intro χ l e n b v P a
  obtain ⟨he,hl,hle,hln,hen,hn,hχ,hχ'⟩ := dirs η i hm
  have hlt : χ<p := by change (rho η)⁻¹^2<p; linarith
  have hp₀ : 0<p := by linarith
  have hD : 0<1+p := by linarith
  have hb : 0<b := Real.sqrt_pos.2 (div_pos hp₀ hD)
  have hbs : b^2=p/(1+p) := gain_sq hp₀
  have hb₂ : b^2*(1+p)=p := (eq_div_iff hD.ne').mp hbs
  have hCoef : b⁻¹*(1+p)⁻¹=b⁻¹-b := by
    field_simp [hb.ne',hD.ne']
    nlinarith only [hb₂]
  have hOld : L l p χ v=row e (e-l) b := by
    rw [←Lmap_apply]
    change Lmap l p χ (b⁻¹ • L l p χ e)=_
    rw [map_smul,Lmap_apply,sqrt_action hχ hlt l e hl,hle,mul_one,smul_sub,smul_smul,hCoef]
    unfold row
    module
  have hAxis := (VisitTerminalDiscardedFrame.actual_axes l e n hχ hlt hl he hn hle hln hen).2.1
  have hNorm : ‖v‖^2=1 := (real_inner_self_eq_norm_sq v).symm.trans hAxis
  have hEigen : 1+rk p χ*(1+χ)=eig p χ := by
    have hden : 1+χ≠0 := by linarith
    unfold rk
    field_simp
    ring
  have hPos : 0 < inner ℝ l v := by
    change 0 < inner ℝ l (b⁻¹ • L l p χ e)
    rw [real_inner_smul_right,L,left_coord,hl,hle,hEigen,mul_one]
    exact mul_pos (inv_pos.mpr hb) (eig_pos hχ hlt)
  let t := inner ℝ l v / sqrt (1+p)
  have hnoise : a.2=t := by
    change sqrt (1-inner ℝ (row e (e-l) b) (row e (e-l) b))=t
    rw [real_inner_self_eq_norm_sq,←hOld,norm_lift hχ hlt l v hl,hNorm]
    have hsq : t^2=(inner ℝ l v)^2/(1+p) := by dsimp only [t]; rw [div_pow,sq_sqrt hD.le]
    rw [show 1-(1-(inner ℝ l v)^2/(1+p))=t^2 by linarith only [hsq],
      sqrt_sq (div_nonneg hPos.le (sqrt_nonneg _))]
  change (lift B l p χ G n,lift B l p χ G v)=_
  rw [lift_fixed _ _ _ _ _ _ hln,lift_apply,hOld,hnoise]
  rfl

omit [NormedSpace ℝ S] in
/-- The true lower conditioning sigma algebra is included in that of the
lift, on the original time slice and for every choice of source measure. -/
theorem comap {A : Type*} [MeasurableSpace A] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology E] [SecondCountableTopology S]
    (η : Fin m→ℝ) (i : Fin m) (hm : ∑j,(η j)^2≤1/128) {p : ℝ} (hp : 10≤p)
    (Y : A→S) (B : A→C m→L[ℝ]E) (G : A→E) :
    let χ := (rho η)⁻¹^2
    let l := ldir η
    let e := act η
    let n := ncol η i
    let a := betaPath e (e-l) (gain p)
    let Q := fun z=>(Y z,lift (B z) l p χ (G z))
    let T := fun z=>((Y z,B z n),B z a.1+a.2 • G z)
    MeasurableSpace.comap T inferInstance ≤
      MeasurableSpace.comap Q (borel (S×(C m→L[ℝ]E))) := by
  intro χ l e n a Q T
  let v := (gain p)⁻¹ • L l p χ e
  let R := fun q : S×(C m→L[ℝ]E)=>((q.1,q.2 n),q.2 v)
  have cR : Continuous R := continuous_fst.prodMk ((apply ℝ E n).continuous.comp continuous_snd) |>.prodMk
    ((apply ℝ E v).continuous.comp continuous_snd)
  have hR : @Measurable _ _ (borel _) inferInstance R := by
    rw [@BorelSpace.measurable_eq ((S×E)×E) _ _ _]
    exact cR.borel_measurable
  have hT : T=R ∘ Q := by
    funext z
    have h := physical η i hm hp (B z) (G z)
    exact congrArg (fun x : E×E=>((Y z,x.1),x.2)) h.symm
  rw [hT,←MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hR.comap_le

end
end ColdStartV13.V0903DiagonalFactor
#print axioms ColdStartV13.V0903DiagonalFactor.comap

#assert_standard_axioms ColdStartV13.V0903DiagonalFactor.physical
#assert_standard_axioms ColdStartV13.V0903DiagonalFactor.comap
