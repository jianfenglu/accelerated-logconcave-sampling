import ColdStartV13.VisitTerminalPaddedFrame
import ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector

namespace ColdStartV13.VisitStackAuxiliaryBPTransverseColumn
open ContinuousLinearMap InnerProductSpace Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitTerminalPaddedFrame (rho rho_price)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitAmbientGainPDE (mid)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel form)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped BigOperators
noncomputable section
variable {n d : ℕ}
local notation "X" => Space d

def transverse (η : Fin n→ℝ) (R : ℝ) : Fin (n+1)→ℝ :=
  Fin.snoc η (-(∑i,η i^2)/R)

/-- The physical transverse array direction tests exactly the η bank
with the one true compensating spare coefficient. -/
theorem read (η : Fin n→ℝ) (R : ℝ) (i : Fin n) (q : X) :
    readBlock i.castSucc (lift (transverse η R) q)=η i • q := by
  apply PiLp.ext
  intro j
  change lift (transverse η R) q (i.castSucc,j)=η i*q j
  rw [lift_apply,transverse,Fin.snoc_castSucc]

theorem adjoint_zero (b w : Fin (n+1)→ℝ) (h : ∑i,b i*w i=0) :
    (lift (d:=d) b).adjoint.comp (lift w)=0 := by
  apply ContinuousLinearMap.ext
  intro q
  apply PiLp.ext
  intro j
  rw [ContinuousLinearMap.comp_apply,adjoint_apply_coord]
  simp only [lift_apply,zero_apply,PiLp.zero_apply]
  calc
    _=(∑ i,b i*w i)*q j := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _=>by ring)
    _=0 := by rw [h,zero_mul]

theorem lift_norm_one (w : Fin (n+1)→ℝ) (h : ∑i,(w i)^2≤1) :
    ‖lift (d:=d) w‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro q
  have hs : ‖lift w q‖^2=(∑i,(w i)^2)*‖q‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,Finset.sum_mul]
    simp only [lift_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _=>by ring)
  rw [one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (hs.trans_le ((mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq (one_mul _)))

/-- The selected raw relative likelihood has zero derivative on
the exact transverse direction. This is pointwise because the
likelihood reads only the retained row, not a conditional version. -/
theorem raw_zero (J : X→ℝ) (b w : Fin (n+1)→ℝ)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 1 k) (hkP : ∀x,0<k x)
    (hb : (lift (d:=d) b).adjoint.comp (lift w)=0)
    (x q : X) (y : ArraySpace (n+1) d)
    (hRaw : DifferentiableAt ℝ (rel J k b) (x,y)) :
    fderiv ℝ (rel J k b) (x,y) (0,lift w q)=0 := by
  let Y := ArraySpace (n+1) d
  let Q := (lift (d:=d) b).adjoint
  let g := fun o : X=>mid k (x,o)
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  have hG : Differentiable ℝ g :=
    ((hk.log (fun z=>(hkP z).ne')).comp
      (L.contDiff.comp (contDiff_const.prodMk contDiff_id))).differentiable_one
  let I := ContinuousLinearMap.inr ℝ X Y
  have hI : HasFDerivAt (fun a : Y=>(x,a)) I y := hasFDerivAt_prodMk_right x y
  have h := (hRaw.hasFDerivAt.comp y hI).fderiv
  have hf : (fun a : Y=>rel J k b (x,a))=
      fun a => (Real.log (stdDensity x)+J x)+g (Q a) :=
    funext (fun a=>form J k hkP b (x,a))
  change fderiv ℝ (fun a : Y=>rel J k b (x,a)) y=(fderiv ℝ (rel J k b) (x,y)).comp I at h
  rw [hf,fderiv_const_add] at h
  change fderiv ℝ (g ∘ (Q : Y→X)) y=(fderiv ℝ (rel J k b) (x,y)).comp I at h
  rw [fderiv_comp y (hG _) Q.differentiableAt,ContinuousLinearMap.fderiv] at h
  have hq := DFunLike.congr_fun h (lift w q)
  have hv : Q (lift w q)=0 := DFunLike.congr_fun hb q
  change fderiv ℝ g (Q y) (Q (lift w q))=fderiv ℝ (rel J k b) (x,y) (0,lift w q) at hq
  rw [hv,map_zero] at hq
  exact hq.symm

/-- The original η and finite-p spare set the exact transverse
direction. It kills the true retained-column derivative and has
ordinary product test norm at most one. -/
theorem actual (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128) {p : ℝ} (hp : 10≤p) :
    let β := precisionGain p
    let e := spareCompletion η
    let σ := spareGain e (Fin.last n) β
    let R := rho η*σ
    let b := observedColumn e (Fin.last n) β
    let W := lift (d:=d) (transverse η R)
    (lift (d:=d) b).adjoint.comp W=0 ∧ ‖W‖≤1 := by
  intro β e σ R b W
  have hβ := precisionGain_bounds hp
  have hρ := rho_price η hη
  have hρ₂ : (rho η)^2=1-∑i,(η i)^2 := by
    simp only [rho,spareCompletion,Fin.snoc_last]
    rw [Real.sq_sqrt (by linarith)]
  let H := ∑i,(η i)^2
  have hH : 0≤H := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hH₁ : H≤1/128 := hη
  have hG : 0<β^2-H := by linarith only [hβ.2.1,hH₁]
  have hR : R=Real.sqrt (β^2-H) := by
    change (rho η)*(Real.sqrt (β^2-(1-(rho η)^2))/rho η)=_
    rw [hρ₂,show 1-(1-∑i,η i^2)=H by dsimp [H]; ring]
    field_simp [hρ.1.ne']
  have hR0 : 0<R := hR.symm ▸ Real.sqrt_pos.mpr hG
  have hR₂ : R^2=β^2-H := by rw [hR,Real.sq_sqrt hG.le]
  have hBody (i : Fin n) : b i.castSucc=η i/β := by
    change scaledSpare e (Fin.last n) σ i.castSucc/β=η i/β
    simp only [scaledSpare,ite_eq_right i.castSucc_ne_last,e,spareCompletion,Fin.snoc_castSucc]
  have hSpare : b (Fin.last n)=R/β := by
    change scaledSpare e (Fin.last n) σ (Fin.last n)/β=_
    rw [scaledSpare,ite_eq_left rfl]
    change σ*rho η/β=(rho η*σ)/β
    rw [mul_comm σ]
  refine ⟨adjoint_zero _ _ ?_,lift_norm_one _ ?_⟩
  · rw [Fin.sum_univ_castSucc,hSpare,transverse,Fin.snoc_last]
    have hSum : (∑ i : Fin n,b i.castSucc*Fin.snoc (α:=fun _ : Fin (n+1)=>ℝ) η (-H/R) i.castSucc)=H/β := by
      change _=(∑i : Fin n,(η i)^2)/β
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun i _=>by rw [hBody,Fin.snoc_castSucc]; ring)
    change (∑ i : Fin n,b i.castSucc*Fin.snoc (α:=fun _ : Fin (n+1)=>ℝ) η (-H/R) i.castSucc)+(R/β)*(-H/R)=0
    rw [hSum]
    (field_simp [hβ.1.ne',hR0.ne']; ring)
  · have hRhalf : (1/2:ℝ)≤R^2 := by linarith only [hR₂,hβ.2.1,hH₁]
    rw [Fin.sum_univ_castSucc,transverse,Fin.snoc_last]
    simp only [Fin.snoc_castSucc]
    change H+(-H/R)^2≤1
    rw [div_pow,neg_sq]
    have hH₂ : H^2≤(1/128:ℝ)^2 := pow_le_pow_left₀ hH hH₁ 2
    have hBound : H^2/R^2≤1/2 :=
      (div_le_iff₀ (sq_pos_of_pos hR0)).mpr (by nlinarith only [hRhalf,hH₂])
    linarith only [hBound,hH₁]

end
end ColdStartV13.VisitStackAuxiliaryBPTransverseColumn
#print axioms ColdStartV13.VisitStackAuxiliaryBPTransverseColumn.raw_zero
#print axioms ColdStartV13.VisitStackAuxiliaryBPTransverseColumn.actual
