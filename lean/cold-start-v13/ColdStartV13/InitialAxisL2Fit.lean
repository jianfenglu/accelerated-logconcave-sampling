import ColdStartV13.FreshClockPrecision
import ColdStartV13.FreshBanachPrimitive
import ColdStartV13.FreshHalfContraction
import ColdStartV13.GainActualAxisVolterra
import ColdStartV13.ImplicitRowsL2

/-! Correct source tape and normalized interval for the initial fit.
The exact pointwise gain ODE is lifted to the L² Fejér solve. Only the
univariate analytic L² certificate remains a premise in the scheduled
estimate, not the sampled-force or primitive identity. -/
namespace ColdStartV13.InitialAxisL2Fit
open MeasureTheory Set Filter Function Finset
open ColdStartV13.Quadrature ColdStartV13.QuadratureError ColdStartV13.QuadratureTensor
open ColdStartV13.InitialClockResidual ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitGrid ColdStartV13.Precision
open ColdStartV13.FreshHalfContraction ColdStartV13.FreshClockPrecision
open ColdStartV13.GainActualAxisVolterra ColdStartV13.GainActualForwardClock
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.FreshBanachPrimitive ColdStartV13.ImplicitRowsL2
open scoped NNReal
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def axisCenter (A : ℝ→ℝ→E→E→E) (x z : Ω→E) (v : ℝ) (ω : Ω) : E :=
  x ω+(v/2) • A (v/2) 0 (x ω) (z ω)

def axisForceRead (U : E→ℝ) (a : ℝ) (A : ℝ→ℝ→E→E→E)
    (x z : Ω→E) (v : ℝ) (ω : Ω) : E :=
  let F := scaledPotential U a
  meanForce (gibbs F) F (Real.sqrt (1-(v/2)^2)) (axisCenter A x z v ω)

/-- Semantics of the univariate fit: exact half-time gain and exact
physical initial radius, at every original node including padding. -/
theorem actual_initial_nodal_samples (H : Measure Ω) [IsProbabilityMeasure H]
    {U : E→ℝ} {κ a b e : ℝ} (hk : 1≤κ) (ha : 0<a)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (hb : 1/2<b) (he : 0<e)
    (A : ℝ→ℝ→E→E→E) (hA₀ : ∀ θ y w,A 0 θ y w=w)
    (hDt : ∀ t∈Ioo (-b) b,∀ θ,|θ|≤e → ∀ y w,
      HasDerivAt (fun v=>A v θ y w)
        (-(1:ℝ) • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
          (1*Real.sqrt (1-t^2-θ^2)) (y+(1*t) • A t θ y w)) t)
    (X Z : Lp E 2 H) (x z : Ω→E) (hx : ⇑X=ᵐ[H] x) (hz : ⇑Z=ᵐ[H] z)
    (P : ℝ→Lp E 2 H) (hP : ContinuousOn P (Icc (0:ℝ) 1))
    (hMeas : StronglyMeasurable (uncurry (axisForceRead U a A x z)))
    (hRep : ∀ v∈Icc (0:ℝ) 1, ⇑(P v)=ᵐ[H] axisForceRead U a A x z v)
    (p : ℕ) :
    let f := meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
    let hf := fun i : Clock p => actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode
      (rootRadius p i) (rootRadius_bounds p i).1 (rootRadius_bounds p i).2
    ∀ i : Clock p, let v := node ((2^p)^2) i
      P v=lift (f:=f (rootRadius p i)) (hf i) (idealRoot X Z P v) := by
  intro f hf i v
  have hv : v∈Icc (0:ℝ) 1 := node_mem_unitInterval _ _
  let Q := axisForceRead U a A x z
  have hI : ⇑(∫ w in (0:ℝ)..v,P w)=ᵐ[H] fun ω => ∫ w in (0:ℝ)..v,Q w ω := by
    apply coe_interval_ae H 0 v P Q
    · exact (hP.mono (by
        rw [uIcc_of_le hv.1]
        exact Icc_subset_Icc_right hv.2)).intervalIntegrable
    · exact hMeas.aestronglyMeasurable
    · filter_upwards [self_mem_ae_restrict (μ:=volume) measurableSet_uIoc] with w hw
      rw [uIoc_of_le hv.1] at hw
      exact hRep w ⟨hw.1.le,hw.2.trans hv.2⟩
  have hRead (ω : Ω) : axisCenter A x z v ω =
      x ω+(v/2) • z ω-(v/4) • ∫ w in (0:ℝ)..v,Q w ω := by
    have hA := actual_forward_axis_center_volterra hk ha (r:=1) (by norm_num)
      hU hsc hLip x₀ hmode (s:=1/2) (by norm_num) (by norm_num) hb he
      A hA₀ hDt (x ω) (z ω) v hv
    simp only [one_mul] at hA
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hv.1] at hA
    have heq : (fun w : ℝ => f (Real.sqrt (1-(1/2*w)^2))
        (x ω+(1/2*w) • A (1/2*w) 0 (x ω) (z ω))) = fun w => Q w ω := by
      funext w
      simp only [Q,axisForceRead,axisCenter,f,show (1/2:ℝ)*w=w/2 by ring]
    rw [heq,show -(1/2:ℝ)^2*v= -(v/4) by ring,neg_smul] at hA
    have hCenter : x ω+(1/2*v) • A (1/2*v) 0 (x ω) (z ω)=axisCenter A x z v ω := by
      unfold axisCenter
      rw [show (1/2:ℝ)*v=v/2 by ring]
    rw [hCenter,show (1/2:ℝ)*v=v/2 by ring] at hA
    exact sub_eq_iff_eq_add.mp hA |>.trans (by abel)
  have hY : ⇑(idealRoot X Z P v)=ᵐ[H] axisCenter A x z v := by
    filter_upwards [Lp.coeFn_sub (X+(v/2) • Z) ((v/4) • ∫ w in (0:ℝ)..v,P w),
      Lp.coeFn_add X ((v/2) • Z),Lp.coeFn_smul (v/2) Z,
      Lp.coeFn_smul (v/4) (∫ w in (0:ℝ)..v,P w),hx,hz,hI]
      with ω h₁ h₂ h₃ h₄ hx hz hI
    change (X+(v/2) • Z-(v/4) • (∫ w in (0:ℝ)..v,P w)) ω=_
    rw [h₁]
    change (X+(v/2) • Z) ω-((v/4) • (∫ w in (0:ℝ)..v,P w)) ω=_
    rw [h₂,h₄]
    change X ω+((v/2) • Z) ω-(v/4) • (∫ w in (0:ℝ)..v,P w) ω=_
    change ((v/2) • Z) ω=(v/2) • Z ω at h₃
    rw [h₃,hx,hz,hI,←hRead]
  apply Lp.ext
  filter_upwards [hRep v hv, lift_ae (hf i) (idealRoot X Z P v), hY] with ω hp hl hy
  rw [hp,hl,hy]
  rfl

set_option maxHeartbeats 610000 in
/-- Apply the checked source numeric fit budget to the literal initial
axis on any original probability tape. The force is the paper's
posterior mean, and the contraction is the actual dyadic root row. -/
theorem scheduled_actual_initial_fit (H : Measure Ω) [IsProbabilityMeasure H]
    {A K s C d k : ℕ} {B κ b e : ℝ} {U : E→ℝ}
    (hA : 90≤A) (hK : 84≤K) (hdy : K=2^s) (hCut : A^2≤K)
    (hPrec : 1+2*(3+3*C+k)≤A) (hd : (d:ℝ)≤W K)
    (hB : 0≤B) (hB' : B≤Real.sqrt (d:ℝ)*(bits A K s:ℝ)^(C*bits A K s))
    (hk : 1≤κ) (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (hb : 1/2<b) (he : 0<e)
    (T : ℝ→ℝ→E→E→E) (hT₀ : ∀ θ y w,T 0 θ y w=w)
    (hDt : ∀ t∈Ioo (-b) b,∀ θ,|θ|≤e → ∀ y w,
      HasDerivAt (fun v=>T v θ y w)
        (-(1:ℝ) • meanForce (gibbs (scaledPotential U (a A K))) (scaledPotential U (a A K))
          (1*Real.sqrt (1-t^2-θ^2)) (y+(1*t) • T t θ y w)) t)
    (X Z : Lp E 2 H) (x z : Ω→E) (hx : ⇑X=ᵐ[H] x) (hz : ⇑Z=ᵐ[H] z)
    (P : ℝ→Lp E 2 H) (cert : SliceCertificate (bits A K s-4) P B)
    (hMeas : StronglyMeasurable (uncurry (axisForceRead U (a A K) T x z)))
    (hRep : ∀ v∈Icc (0:ℝ) 1, ⇑(P v)=ᵐ[H] axisForceRead U (a A K) T x z v) :
    let ha : 0<a A K := a_pos (by omega)
    let aa : NNReal := ⟨a A K,ha.le⟩
    let f := meanForce (gibbs (scaledPotential U (a A K))) (scaledPotential U (a A K))
    let hf := fun i : Clock (s*A) => actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode
      (rootRadius (s*A) i) (rootRadius_bounds (s*A) i).1 (rootRadius_bounds (s*A) i).2
    let fl := fun i => lift (f:=f (rootRadius (s*A) i)) (hf i)
    ∃ (row : NNReal) (hrow : ∀ i, (∑ j,|rootMatrix (s*A) i j|)≤(row:ℝ))
      (hc : aa*row<1),
      let rhs := fun i : Clock (s*A) => X+(node ((2^(s*A))^2) i/2) • Z
      let Y := fun i : Clock (s*A) => idealRoot X Z P (node ((2^(s*A))^2) i)
      ‖ColdStartV13.ImplicitRowMap.solve (rootMatrix (s*A)) fl
        (fun j => lift_lipschitz (hf j)) hrow hc rhs-Y‖≤ε₀ A K^k := by
  intro ha aa f hf fl
  obtain ⟨hp,hq,hqH,_,_,_,_⟩ := scheduled_row_inputs hA (by omega : 16≤K) hdy hCut
  let m : NNReal := ⟨rowBound (s*A) (q A K),by unfold rowBound; positivity⟩
  have hrow (i : Clock (s*A)) : (∑ j,|rootMatrix (s*A) i j|)≤(m:ℝ) :=
    rootMatrix_row_bound hp hq (hqH.trans (by norm_num)) i
  have hc : a A K*(m:ℝ)≤1/2 := physical_row_contraction_half hA (by omega) hdy hCut
  have hcn : aa*m<1 := by
    exact_mod_cast (show (aa:ℝ)*(m:ℝ)<1 by change a A K*(m:ℝ)<1; linarith)
  have hCont : ContinuousOn P (Icc (0:ℝ) 1) := by
    rw [←cert.value_eq]
    exact cert.continuous 0 (by omega)
  have hSamples := actual_initial_nodal_samples H hk ha hU hsc hLip x₀ hmode hb he
    T hT₀ hDt X Z x z hx hz P hCont hMeas hRep (s*A)
  refine ⟨m,hrow,hcn,?_⟩
  exact scheduled_initial_center hK hdy hCut hPrec hd hB hB' X Z cert fl
    (fun j => lift_lipschitz (hf j)) hrow hc hSamples

end
end ColdStartV13.InitialAxisL2Fit

#print axioms ColdStartV13.InitialAxisL2Fit.actual_initial_nodal_samples
#print axioms ColdStartV13.InitialAxisL2Fit.scheduled_actual_initial_fit
