import ColdStartV13.VisitFreshCenteredSkew
import ColdStartV13.VisitFreshGrowthJets
open Set MeasureTheory ProbabilityTheory Real
open scoped ContDiff NNReal
namespace ColdStartV13.VisitFreshPhysicalSkewCaps
open ColdStartV13.GaussianSobolev ColdStartV13.GainSkewScalar
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.ClockActualIdealJointBanks ColdStartV13.ClockActualAxisWeightedEndpoints ColdStartV13.GainAxisSharpGeometry
open ColdStartV13.ClockActualAxisWeightedWitness ColdStartV13.ClockActualAxisReadout
open ColdStartV13.ClockFittedAllSlots ColdStartV13.ClockAllSlotMatrixProduct ColdStartV13.GainAxisNativeJacobian
open ColdStartV13.VisitFreshSkewOrbit ColdStartV13.VisitFreshSkewBounds
open ColdStartV13.VisitFreshCenteredSkew ColdStartV13.VisitFreshGrowthJets
noncomputable section
private local instance {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    NormedAddCommGroup (F→L[ℝ]G) := ContinuousLinearMap.toNormedAddCommGroup
private local instance {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    NormedSpace ℝ (F→L[ℝ]G) := ContinuousLinearMap.toNormedSpace

def dmCap (d : ℕ) (a r s : ℝ) : ℝ :=
  let j := exp (a*r^2*s)
  let aP := axisPrice a r s (some ())
  let cP := axisPrice a r s none
  let e : Price := (j+1,j*(aP 0).2)
  d^3*(sv1 e (aP 1) (cP 0) (cP 1)).1
def fieldPrice (d : ℕ) (a r s c : ℝ) : ℝ :=
  let m := exp (a*r^2*s)*(r*a*s)
  let l := a*exp (r*a*s)
  c*(m+l*(1+∫ z : V (Fin d),‖z‖ ∂stdGaussian (V (Fin d))))
def derivPrice (d : ℕ) (a r s c : ℝ) : ℝ :=
  c*(exp (a*r^2*s)*(r*a*s)+dmCap d a r s+a*exp (r*a*s))

/-- The same selected orbit, exactly Gaussian invariant with a completely
explicit uniform-in-x M and DM price; all local skew moments are consequences.
There is no unspecified center-dependent linear growth parameter. -/
theorem actual {d : ℕ} {U : V (Fin d)→ℝ} {κ a r s c : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1) (hc : 0<c)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (hs : 0<s) (hs1 : s<1) (hsmall : a*(r*s)^2≤1/8) (x : V (Fin d)) :
    let E := V (Fin d)
    let F := scaledPotential U a
    let μ := gibbs F
    let γ := stdGaussian E
    let Γ := γ.prod γ
    ∃ S : E×E→ℝ→E, ∃ φ : E≃E, (∀ w,φ w=S (x,w) s) ∧
      (∀ p,S p 0=p.2 ∧ ∀ t∈Icc 0 s,HasDerivWithinAt (S p)
        (-r • axisForce μ F r p.1 t (S p t)) (Icc 0 s) t) ∧
      let M := fun w=>-((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b=>S (b,w) s) x))
      let Q := fun w=>axisForce μ F r x s (φ w)
      let V := fun z : E×E=>c • (M z.1 z.2,meanForce μ F r x-Q z.1)
      ContDiff ℝ 2 φ ∧ ContDiff ℝ 1 V ∧
      (∀ z : E×E,‖V z‖≤fieldPrice d a r s c*(1+‖z‖)) ∧
      (∀ z : E×E,‖fderiv ℝ V z‖≤derivPrice d a r s c*(1+‖z‖)) ∧
      ∃ Ψ : ℝ→(E×E)→E×E, (∀ z,Ψ 0 z=z) ∧
        ContinuousOn (fun p : ℝ×(E×E)=>Ψ p.1 p.2) (Icc (0:ℝ) 1 ×ˢ univ) ∧
        ∀ t∈Icc (0:ℝ) 1, (Γ.map (Ψ t)=Γ) ∧ ContDiff ℝ 1 (Ψ t) ∧
          ∀ z, HasDerivAt (fun u=>Ψ u z) (V (Ψ t z)) t ∧ fderiv ℝ (Ψ t) z (V z)=V (Ψ t z) := by
  intro E F μ γ Γ
  obtain ⟨S,φ,hφ,hS,hφC,hV,_,Ψ,h0,hJ,ht⟩ := physical_orbit hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 x c
  refine ⟨S,φ,hφ,hS,?_⟩
  intro M Q V
  let m := exp (a*r^2*s)*(r*a*s)
  let l : ℝ≥0 := NNReal.mk a ha.le * NNReal.mk (exp (r*a*s)) (exp_pos _).le
  have hCaps := native hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 S hS x φ hφ
  have hm : ∀ w,‖M w‖≤m := hCaps.1
  have hl : LipschitzWith l Q := hCaps.2.2
  have hDM (w : E) := VisitFreshActualDM.actual_derivative hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hsmall S hS x w φ hφ
  have hM : ContDiff ℝ 2 M := (hDM 0).1
  have hdm (w : E) : ‖fderiv ℝ M w‖≤dmCap d a r s := by
    simpa only [M,E,centerJac,dmCap,Fintype.card_fin] using (hDM w).2
  have hpres (t : ℝ) (hu : t∈Icc (0:ℝ) 1) : MeasurePreserving (Ψ t) Γ Γ := ⟨(ht t hu).2.1.continuous.measurable,(ht t hu).1⟩
  have hcenter := centered (meanForce μ F r x) Q hl M c hc m hm hV.continuous Ψ h0 hJ hpres (fun t hu z=>((ht t hu).2.2 z).1)
  have hmd : 0≤dmCap d a r s := (ContinuousLinearMap.opNorm_nonneg (fderiv ℝ M 0)).trans (hdm 0)
  have hm0 : 0≤m := by dsimp [m];positivity
  have hq : Differentiable ℝ Q := by
    let i := ContinuousLinearMap.inl ℝ E E
    let pr2 := ContinuousLinearMap.snd ℝ E E
    have he : Q = fun w=>meanForce μ F r x-c⁻¹ • pr2 (V (i w)) := by
      funext w;dsimp [pr2,i,V];rw [smul_smul,inv_mul_cancel₀ hc.ne',one_smul];abel
    rw [he]
    have hconst : Differentiable ℝ (fun _ : E=>meanForce μ F r x) := by fun_prop
    have hpart : Differentiable ℝ (fun w : E=>pr2 (V (i w))) := pr2.differentiable.comp ((hV.differentiable one_ne_zero).comp i.differentiable)
    exact hconst.sub (hpart.const_smul (c⁻¹ : ℝ))
  refine ⟨hφC,hV,fun z=>?_,fun z=>?_,Ψ,h0,hJ,ht⟩
  · apply (hcenter.2.2 z).trans
    let b := ∫ y : E,‖y‖ ∂γ
    have hB : 0≤b := integral_nonneg (fun _=>norm_nonneg _)
    change c*(m*‖z‖+(l:ℝ)*(b+‖z‖)) ≤ c*(m+(l:ℝ)*(1+b))*(1+‖z‖)
    conv_rhs=>rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc.le
    nlinarith only [hm0,l.coe_nonneg,mul_nonneg (mul_nonneg l.coe_nonneg hB) (norm_nonneg z)]
  · apply (skew_derivative M Q _ c hc.le (hM.differentiable (by norm_num)) hq m _ l hm hdm hl z).trans
    change c*(m+dmCap d a r s*‖z‖+(l:ℝ)) ≤ c*(m+dmCap d a r s+(l:ℝ))*(1+‖z‖)
    conv_rhs=>rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc.le
    nlinarith only [hmd,mul_nonneg hm0 (norm_nonneg z),mul_nonneg l.coe_nonneg (norm_nonneg z)]
#print axioms actual
end
end ColdStartV13.VisitFreshPhysicalSkewCaps
