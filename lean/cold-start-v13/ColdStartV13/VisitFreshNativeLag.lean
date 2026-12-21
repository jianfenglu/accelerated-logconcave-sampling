import ColdStartV13.VisitFreshPiola
namespace ColdStartV13.VisitFreshNativeLag
open Set MeasureTheory ProbabilityTheory Real InnerProductSpace
open ColdStartV13.VisitFreshPiola ColdStartV13.VisitFreshJointScore ColdStartV13.VisitFreshPairScore ColdStartV13.VisitFreshPullback
open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo ColdStartV13.GaussianPosterior ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open scoped NNReal ContDiff
noncomputable section
section
variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
def divCorrection (ψ : X×F→F) (p v : X×F) :=
  LinearMap.trace ℝ F (fderiv ℝ (fun a=> (lift ψ (p.1,a) v).2-v.2) p.2).toLinearMap
theorem row_divergence (ψ : X×F→F) (hψ : ContDiff ℝ 2 ψ)
    (hp : ∀ z, (jac ψ z).det≠0) (z v : X×F) :
    divCorrection ψ z v =
      -LinearMap.trace ℝ F (((Ring.inverse (jac ψ z)).comp (fderiv ℝ (jac ψ) z (lift ψ z v))).toLinearMap) := by
  unfold divCorrection
  rw [fderiv_sub_const,divergence_lift ψ hψ hp]
  exact (LinearMap.trace ℝ F).map_neg _
def unitJac (A : F→L[ℝ]F) (hp : 0<A.det) : F ≃L[ℝ] F :=
  (A.toLinearMap.equivOfDetNeZero hp.ne').toContinuousLinearEquiv
theorem unitJac_inverse (A : F→L[ℝ]F) (hp : 0<A.det) : Ring.inverse A=((unitJac A hp).symm : F→L[ℝ]F) := by
  let B := unitJac A hp
  let e : (F→L[ℝ]F)ˣ := ⟨B,B.symm,by apply ContinuousLinearMap.ext;intro x;exact B.apply_symm_apply x,
    by apply ContinuousLinearMap.ext;intro x;exact B.symm_apply_apply x⟩
  have he : (↑e : F→L[ℝ]F)=A := rfl
  calc Ring.inverse A=Ring.inverse (e : F→L[ℝ]F) := congrArg Ring.inverse he.symm
       _ = _ := Ring.inverse_unit e
end
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
/-- Fresh Eq. (lag), scalar tape, in an arbitrary output direction v:
the adjoint subtracted from the preadjoint vector is the Gaussian
multiplication term minus the actual tape divergence, not an extra premise. -/
theorem scalar_lag {F : E→ℝ} (hF : ContDiff ℝ 1 F) {L : NNReal} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a=>exp (-F a)) (volume : Measure E)) {r s : ℝ} (g : ℝ)
    (hr : 0<r) (hs : 0<s) (θ : E→E≃ᵐE)
    (hψ : ContDiff ℝ 2 (fun z : (E×E)=>θ z.1 z.2))
    (hpos : ∀ z,0<(jac (fun p : (E×E)=>θ p.1 p.2) z).det) (z v : (E×E)) :
    let μ := gibbs F
    let ψ := fun z : (E×E)=>θ z.1 z.2
    let J := jac ψ
    let j := fun p : (E×E)=>chartLog gaussianPDF' (fun y=>gaussianPDF' y*forceWeight μ p.1 r g s y) (θ p.1) (fun u=>J (p.1,u)) p.2
    let Y := ψ z
    let Q := meanForce μ F (r*s) (shiftedCenter z.1 r g Y)
    let Q₀ := meanForce μ F r z.1
    let w := lift ψ z v
    fderiv ℝ j z w = inner ℝ (Q-Q₀) v.1 + inner ℝ (Y-z.2+(r*g) • Q) v.2 -
      (inner ℝ z.2 (w.2-v.2) - divCorrection ψ z v) := by
  intro μ ψ J j Y Q Q₀ w
  let e := unitJac (J z) (hpos z)
  have hj : Differentiable ℝ J := (hψ.fderiv_right (m:=1) (by norm_num)).differentiable_one.clm_comp
    (differentiable_const (c:=ContinuousLinearMap.inr ℝ E E))
  have h := joint_log_direction hF hL hZ g hr hs θ J hpos z _
    (hψ.differentiable (by norm_num : (2:ℕ∞ω)≠0) z).hasFDerivAt _ (hj z).hasFDerivAt e rfl w
  change fderiv ℝ j z w = inner ℝ (Q-Q₀) w.1+inner ℝ (Y+(r*g) • Q) (fderiv ℝ ψ z w)-inner ℝ z.2 w.2-
    LinearMap.trace ℝ E (((e.symm : E→L[ℝ]E).comp (fderiv ℝ J z w)).toLinearMap) at h
  have hwp : w.1=v.1 := rfl
  have hl : fderiv ℝ ψ z w=v.2 := lift_right ψ z v (hpos z).ne'
  rw [hwp,hl,←unitJac_inverse (J z) (hpos z)] at h
  have htr := row_divergence ψ hψ (fun y=>(hpos y).ne') z v
  rw [htr,h]
  simp only [inner_sub_left,inner_add_left,inner_sub_right]
  ring
#print axioms scalar_lag
/-- Fresh Eq. (lag), pair tape, in an arbitrary output direction v:
the adjoint subtracted from the preadjoint vector is the Gaussian
multiplication term minus the actual tape divergence, not an extra premise. -/
theorem pair_lag {F : E→ℝ} (hF : ContDiff ℝ 1 F) {L : NNReal} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a=>exp (-F a)) (volume : Measure E)) {r : ℝ} (g₁ g₂ : ℝ)
    (hr : 0<r) (hs : 0<noiseScale g₁ g₂) (θ : E→(E×E)≃ᵐ(E×E))
    (hψ : ContDiff ℝ 2 (fun z : (E×(E×E))=>θ z.1 z.2))
    (hpos : ∀ z,0<(jac (fun p : (E×(E×E))=>θ p.1 p.2) z).det) (z v : (E×(E×E))) :
    let μ := gibbs F
    let ψ := fun z : (E×(E×E))=>θ z.1 z.2
    let J := jac ψ
    let j := fun p : (E×(E×E))=>chartLog gaussianPairPDF (fun y=>gaussianPairPDF y*pairForceWeight μ p.1 r g₁ g₂ y) (θ p.1) (fun u=>J (p.1,u)) p.2
    let Y := ψ z
    let Q := meanForce μ F (r*noiseScale g₁ g₂) (z.1+r • (g₁ • Y.1+g₂ • Y.2))
    let Q₀ := meanForce μ F r z.1
    let w := lift ψ z v
    fderiv ℝ j z w = inner ℝ (Q-Q₀) v.1 + inner ℝ (Y.1-z.2.1+(r*g₁) • Q) v.2.1+inner ℝ (Y.2-z.2.2+(r*g₂) • Q) v.2.2 -
      (inner ℝ z.2.1 (w.2.1-v.2.1)+inner ℝ z.2.2 (w.2.2-v.2.2) - divCorrection ψ z v) := by
  intro μ ψ J j Y Q Q₀ w
  let e := unitJac (J z) (hpos z)
  have hj : Differentiable ℝ J := (hψ.fderiv_right (m:=1) (by norm_num)).differentiable_one.clm_comp
    (differentiable_const (c:=ContinuousLinearMap.inr ℝ E (E×E)))
  have h := pair_direction hF hL hZ g₁ g₂ hr hs θ J hpos z _
    (hψ.differentiable (by norm_num : (2:ℕ∞ω)≠0) z).hasFDerivAt _ (hj z).hasFDerivAt e rfl w
  change fderiv ℝ j z w = inner ℝ (Q-Q₀) w.1+inner ℝ (Y.1+(r*g₁) • Q) ((fderiv ℝ ψ z) w).1+inner ℝ (Y.2+(r*g₂) • Q) ((fderiv ℝ ψ z) w).2-inner ℝ z.2.1 w.2.1-inner ℝ z.2.2 w.2.2-
    LinearMap.trace ℝ (E×E) (((e.symm : (E×E)→L[ℝ](E×E)).comp (fderiv ℝ J z w)).toLinearMap) at h
  have hwp : w.1=v.1 := rfl
  have hl : fderiv ℝ ψ z w=v.2 := lift_right ψ z v (hpos z).ne'
  rw [hwp,hl,←unitJac_inverse (J z) (hpos z)] at h
  have htr := row_divergence ψ hψ (fun y=>(hpos y).ne') z v
  rw [htr,h]
  simp only [inner_sub_left,inner_add_left,inner_sub_right]
  ring
#print axioms pair_lag
#print axioms row_divergence
end
end ColdStartV13.VisitFreshNativeLag

