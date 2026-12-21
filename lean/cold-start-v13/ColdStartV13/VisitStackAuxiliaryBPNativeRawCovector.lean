import ColdStartV13.VisitActualPhaseMomentumL2
import ColdStartV13.VisitCoefficientReadJets

namespace ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector
open Filter MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitActualPhaseMomentumL2 ColdStartV13.VisitFullMomentumHeatScore
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitAmbientGainPDE (raw mid)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => X×A

def rel (J : X→ℝ) (k : Joint X→ℝ) (b : Fin m→ℝ) (y : S) :=
  Real.log (raw k b y)+J y.1-Real.log (stdDensity y.2)

theorem form (J : X→ℝ) (k : Joint X→ℝ) (hk : ∀w,0<k w) (b : Fin m→ℝ) (y : S) :
    rel J k b y=
      Real.log (stdDensity y.1)+J y.1+mid k (y.1,(lift b).adjoint y.2) := by
  have hx := stdDensity_pos y.1
  have hy := stdDensity_pos y.2
  change Real.log ((stdDensity y.1*stdDensity y.2)*k (WithLp.toLp 2 (y.1,(lift b).adjoint y.2)))+
    J y.1-Real.log (stdDensity y.2)=_
  rw [Real.log_mul (mul_pos hx hy).ne' (hk _).ne',Real.log_mul hx.ne' hy.ne']
  unfold mid
  ring

theorem normalized_lift {β : ℝ} (hβ : β≠0) (b : Fin m→ℝ) (y : A) :
    normalizedRead β (fun j=>β*b j) y=(lift b).adjoint y := by
  ext i
  simp only [normalizedRead,smul_apply,PiLp.smul_apply,
    smul_eq_mul,adjoint_apply_coord]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [hβ]

theorem momentum_lift (β : ℝ) (b : Fin m→ℝ) :
    (β • lift (d:=d) b)=lift (fun j=>β*b j) := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  simp only [smul_apply,PiLp.smul_apply,smul_eq_mul,lift_apply]
  ring

/-- For the selected likelihood k behind the actual reconstructed
finite-p density, its full compact raw array derivative agrees with
the original normalized conditional velocity on the actual x
marginal. The equality holds for all y and v at each good x. -/
theorem actual (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (J : X→ℝ) (hJ : ContDiff ℝ 1 J) {p : ℝ} (hp : 10≤p)
    (b : Fin m→ℝ) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀w,0<k w)
    (hK : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian (Joint X)) k) :
    let β := precisionGain p
    let e := fun j=>β*b j
    ∀ᵐ x ∂Λ.fst,∀ (y v : A), fderiv ℝ (rel J k b) (x,y) (0,v)=
      inner ℝ (lift e (z (Λ.condKernel x) β (normalizedRead β e y))) v := by
  intro β e
  obtain ⟨hβ,_,_⟩ := precisionGain_bounds hp
  let Q := lift (d:=d) b
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  have hk₁ : ContDiff ℝ 1 k := hk.of_le (by norm_num)
  have hm : ContDiff ℝ 1 (mid k) := (hk₁.log (fun w=>(hkP w).ne')).comp T.contDiff
  have hD : Differentiable ℝ (rel J k b) := by
    have he := funext (form J k hkP b)
    rw [he]
    have hs₀ : ContDiff ℝ 1 (stdDensity : X→ℝ) := stdDensity_contDiff.of_le (by norm_num)
    have hs : ContDiff ℝ 1 (fun x : X=>Real.log (stdDensity x)) :=
      hs₀.log (fun x=>(stdDensity_pos x).ne')
    have hC : ContDiff ℝ 1 (fun w : S=>
        Real.log (stdDensity w.1)+J w.1+mid k (w.1,Q.adjoint w.2)) :=
      ((hs.comp contDiff_fst).add (hJ.comp contDiff_fst)).add
        (hm.comp (contDiff_fst.prodMk (Q.adjoint.contDiff.comp contDiff_snd)))
    exact hC.differentiable_one
  filter_upwards [fibre_score Λ hp k hk hkP hK] with x hx
  intro y v
  let o := Q.adjoint y
  let g := fun a : X=>mid k (x,a)
  let ell := RetainedWarmLikelihood.ell (Λ.condKernel x) β
  have hG : Differentiable ℝ g :=
    (hm.comp (contDiff_const.prodMk contDiff_id)).differentiable_one
  have hEq : fderiv ℝ g o=fderiv ℝ ell o := by
    have hs := hx o
    change β⁻¹ • fderiv ℝ g o=β⁻¹ • fderiv ℝ ell o at hs
    have hs' := congrArg (fun f : X→L[ℝ]ℝ=>β • f) hs
    have hb : β*β⁻¹=1 := mul_inv_cancel₀ hβ.ne'
    rw [smul_smul,smul_smul,hb,one_smul,one_smul] at hs'
    exact hs'
  let I := ContinuousLinearMap.inr ℝ X A
  have hi : HasFDerivAt (fun a : A=>(x,a)) I y := hasFDerivAt_prodMk_right x y
  have h2 := ((hD (x,y)).hasFDerivAt.comp y hi).fderiv
  have hf : (fun a : A=>rel J k b (x,a))=
      fun a => (Real.log (stdDensity x)+J x)+g (Q.adjoint a) :=
    funext (fun a=>form J k hkP b (x,a))
  change fderiv ℝ (fun a : A=>rel J k b (x,a)) y=(fderiv ℝ (rel J k b) (x,y)).comp I at h2
  rw [hf,fderiv_const_add] at h2
  change fderiv ℝ (g ∘ (Q.adjoint : A→X)) y=(fderiv ℝ (rel J k b) (x,y)).comp I at h2
  rw [fderiv_comp y (hG _) Q.adjoint.differentiableAt,ContinuousLinearMap.fderiv] at h2
  have hv := DFunLike.congr_fun h2 v
  change fderiv ℝ g o (Q.adjoint v)=fderiv ℝ (rel J k b) (x,y) (0,v) at hv
  rw [←hv,hEq,normalized_lift hβ.ne' b,←momentum_lift]
  change fderiv ℝ ell o (Q.adjoint v)=
    inner ℝ ((β • Q) (β⁻¹ • (toDual ℝ X).symm (fderiv ℝ ell o))) v
  rw [smul_apply,map_smul,smul_smul,mul_inv_cancel₀ hβ.ne',one_smul,
    ←ContinuousLinearMap.adjoint_inner_right,←toDual_apply_apply,
    (toDual ℝ X).apply_symm_apply]

end
end ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector
#print axioms ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector.form
#print axioms ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector.actual
