import ColdStartV13.GainScalarWeakColumn
import ColdStartV13.GainClockPointwiseColumn
import ColdStartV13.ClockAxisInverseMatrix
import ColdStartV13.GainClockNativeMark

/-! Pointwise native force-column relation for the actual axis
witness. Testing the actual weak Gaussian divergence does not
introduce a new regularity or comparison identity. -/
namespace ColdStartV13.ClockActualColumn
open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.GainClockSecondEnergy ColdStartV13.GainClockNativeMark
open ColdStartV13.GainClockPointwiseColumn ColdStartV13.GainScalarWeakColumn
open ColdStartV13.GainSkewScalar ColdStartV13.GainForwardClock ColdStartV13.GainActualForwardClock
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.ClockAxisInverseMatrix ColdStartV13.ClockMatrixInverse
open private ColdStartV13.ImplicitRowStarCML.basisDir_sum from ColdStartV13.ImplicitRowStarCML
open scoped NNReal
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι

set_option maxHeartbeats 600000 in
theorem actual_column_divergence {U : W→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (x : W) (A : W×W→ℝ→W) (φ : W≃W) (hφ : ∀ w,φ w=A (x,w) s)
    (hA : ∀ p,A p 0=p.2 ∧ ∀ t∈Icc 0 s,HasDerivWithinAt (A p)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r p.1 t (A p t))
      (Icc 0 s) t) :
    let F := scaledPotential U a
    let μ := gibbs F
    let M := fun w=> -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b=>A (b,w) s) x))
    let Q := fun w=>axisForce μ F r x s (A (x,w) s)
    Continuous Q → (∀ i j,ContDiff ℝ 1 (ofOp M i j)) →
      ∀ w j, (Q w - meanForce μ F r x) j = skewColDivergence (ofOp M) j w := by
  intro F μ M Q hQ hm
  let Γ := stdGaussian W
  obtain ⟨P,hP,_,hW⟩ := v13_scalar_weak_col_divergence hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
  have hsS : s∈Icc 0 s := right_mem_Icc.mpr hs.le
  obtain ⟨φ',hφ',_,_,hWeak⟩ := hW s hsS x
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hK (q : ℝ) (hq : 0<q) (hqr : q≤r) : LipschitzWith K (meanForce μ F q) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hqr.trans hr1)
  have hPA (p : W×W) : P p s=A p s :=
    axis_paths_agree P A (meanForce μ F) hr hs hs1 K hK hP hA p s hsS
  have hEq : φ'=φ := Equiv.ext (fun w=>(hφ' w).trans ((hPA (x,w)).trans (hφ w).symm))
  have hDer (w : W) : (fun b=> P (b,w) s) = fun b=> A (b,w) s := funext (fun b=>hPA (b,w))
  simp_rw [hEq,hDer] at hWeak
  let S := fun w=>Q w - meanForce μ F r x
  intro w j
  have hSc : Continuous (fun v=>S v j) :=
    (EuclideanSpace.proj j).continuous.comp (hQ.sub continuous_const)
  have hColWeak (ψ : W→ℝ) (hψ : ContDiff ℝ 1 ψ) (hψs : HasCompactSupport ψ) :
      (∫ w, ψ w*S w j ∂Γ)=∫ w, ∑ i, ofOp M i j w*partialD i ψ w ∂Γ := by
    have h := hWeak ψ hψ hψs (basisDir j)
    have hInner (v : W) : inner ℝ (axisForce μ F r x s (φ v)-meanForce μ F r x)
        (basisDir j)=S v j := by
      rw [hφ]
      simp [S,Q,basisDir,EuclideanSpace.inner_single_right]
    change (∫ w, ψ w * inner ℝ (axisForce μ F r x s (φ w)-meanForce μ F r x)
      (basisDir j) ∂Γ)=∫ w,fderiv ℝ ψ w (M w (basisDir j)) ∂Γ at h
    simp_rw [hInner] at h
    rw [h]
    apply integral_congr_ae
    refine ae_of_all _ fun v=>?_
    change fderiv ℝ ψ v (M v (basisDir j))=_
    nth_rw 1 [← ColdStartV13.ImplicitRowStarCML.basisDir_sum (M v (basisDir j))]
    simp only [map_sum,map_smul,smul_eq_mul,ofOp,partialD]
  exact congrFun (column_pointwise_of_weak (fun i=>ofOp M i j) (fun v=>S v j)
    (fun i=>hm i j) hSc hColWeak) w

end
end ColdStartV13.ClockActualColumn
#print axioms ColdStartV13.ClockActualColumn.actual_column_divergence
