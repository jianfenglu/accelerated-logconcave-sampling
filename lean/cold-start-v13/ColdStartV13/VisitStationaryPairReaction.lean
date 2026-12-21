import ColdStartV13.VisitMovingPairMaterial
namespace ColdStartV13.VisitStationaryPairReaction
open Filter Set
open ColdStartV13.VisitCovectorPairTransport (spaceRead)
open ColdStartV13.VisitEulerianDensityPair ColdStartV13.VisitStationaryMaterialScore
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitChartDivergence
open ColdStartV13.VisitJointPairAdjoint ColdStartV13.VisitMovingPairMaterial
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 750000
/-- Original stationary-reference material formula for a scalar factor pair,
including both moving-direction terms. It uses only the strong density
equation and continuously differentiable divergence of the velocity. -/
theorem local_formula (p : ℝ×E→ℝ) (q : E→ℝ) (u v : ℝ→E) (t : ℝ)
    (hp : ∀ z,0<p z) (hq : ContDiff ℝ 2 q) (hqpos : ∀ z,0<q z)
    (hρ : ∀ z,ContDiffAt ℝ 2 (Real.log ∘ p) (t,z))
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t)
    (W : E→E) (hW : Differentiable ℝ W) (hD : Differentiable ℝ (div W))
    (hPDE : ∀ z, HasDerivAt (fun s=>Real.log (p (s,z))) (-div W z -
      fderiv ℝ (Real.log ∘ slice p t) z (W z)) t) (x : E) :
    let L := fun s : ℝ×E=>Real.log (p s/q s.2)
    let f := slice L t
    let M := fun z=>purePart f q W (u t) (deriv u t) (v t) (deriv v t) z +
      dir f (v t) z*reaction (slice p t) W (u t) z + dir f (u t) z*reaction (slice p t) W (v t) z
    DifferentiableAt ℝ (test L u v) (t,x) ∧
      HasDerivAt (fun s=>test L u v (s,tangent t x (W x) s)) (M x) t := by
  intro L f M
  let ρ := Real.log ∘ p
  let l := Real.log ∘ q
  let J := fun z=>-l z
  have hqL : ContDiff ℝ 2 l := hq.log (fun z=>(hqpos z).ne')
  have hJ : ContDiff ℝ 2 J := hqL.neg
  have eL : L=fun z=>ρ z+J z.2 := funext (fun z=>by
    change Real.log (p z/q z.2) = Real.log (p z)+ -Real.log (q z.2)
    rw [Real.log_div (hp z).ne' (hqpos _).ne',sub_eq_add_neg])
  have hL : ContDiffAt ℝ 2 L (t,x) := eL ▸ ((hρ x).add (hJ.comp contDiff_snd).contDiffAt)
  refine ⟨test_diff L u v t x hL hu hv,?_⟩
  let Y := tangent t x (W x)
  have hy : Y t=x := by simp [Y,tangent]
  have hY : HasDerivAt Y (W x) t := by
    change HasDerivAt (fun s=>x+(s-t) • W x) (W x) t
    simpa using (((hasDerivAt_id t).sub_const t).smul_const (W x)).const_add x
  have eJ : fderiv ℝ J = fun z=>-fderiv ℝ l z := funext (fun z=>
    ((hqL.differentiable (by norm_num) z).hasFDerivAt.neg).fderiv)
  have ehess (a : E) : fderiv ℝ (fderiv ℝ J) x a (W x) = -fderiv ℝ (fderiv ℝ l) x a (W x) := by
    rw [eJ]
    have h := (((hqL.fderiv_right (m:=1) (by norm_num)).differentiable_one x).hasFDerivAt.neg).fderiv
    change fderiv ℝ (-(fderiv ℝ l)) x a (W x)=_
    rw [h]; rfl
  let R := fun a => -fderiv ℝ (fderiv ℝ l) x a (W x) + reaction (slice p t) W a x
  have hR (a : E) : HasDerivAt (fun s=>spaceRead L a (s,Y s)) (R a) t := by
    have h := stationary_material ρ J t hρ hJ W hW hD hPDE Y (hy.symm ▸ hY) a
    dsimp only at h
    rw [hy,ehess] at h
    rw [eL]
    apply h.congr_deriv
    dsimp only [R,reaction,ColdStartV13.VisitCovectorPairTransport.dir,dir,ρ,slice,Function.comp_apply]
    ring_nf; rfl
  apply (test_material L u v t x (W x) (deriv u t) (deriv v t) hL hu.hasDerivAt hv.hasDerivAt R hR).congr_deriv
  dsimp only [M,R,purePart,l,f]
  ring
end
end ColdStartV13.VisitStationaryPairReaction
#print axioms ColdStartV13.VisitStationaryPairReaction.local_formula
