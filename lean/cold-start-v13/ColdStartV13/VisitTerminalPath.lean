import ColdStartV13.VisitTerminalCurvature
import ColdStartV13.VisitActualPathHessianPrice
import ColdStartV13.VisitActualPathPriceExternal

/-! The curvature matrix here is the literal Hessian at a rendered path
row. Its frame bound is proved from the manuscript's input H≼a I, not
assumed. The entropy on the right is the one true joint excess. -/
namespace ColdStartV13.VisitTerminalPath
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Filter Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualPathHessianPrice ColdStartV13.VisitActualPriceFrame
open ColdStartV13.VisitActualSpareFibreEntropy ColdStartV13.VisitActualSpareHistoryInterval
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitTerminalCurvature
open ColdStartV13.VisitPositionHessianRoot
open ColdStartV13.KineticPhaseEntropyBudget ColdStartV13.TauCetiPort

open scoped ENNReal
noncomputable section
variable {I T Y : Type*} [Fintype I] [Fintype T]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]
local notation "X" => V I
local notation "γ" => stdGaussian X

theorem actual_path_terminal (μ : Measure X) [IsProbabilityMeasure μ] (hKL : klDiv μ γ≠⊤)
    (J : X→L[ℝ]Y) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X)
    {r a κ p₀ : ℝ} (hr : r^2≤1/128) (hκ : 1≤κ) (ha : 0<a) (hp : 10≤p₀)
    {U : X→ℝ} (hU : ContDiff ℝ 1 U) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hMode : ∀ x,U x₀≤U x)
    (x : X) (d : T→ℝ) (hd : (∑ i,(d i)^2)<1) (A' : Y→T→X)
    (hA' : ∀i,Measurable (fun y=>A' y i)) :
    let W := (path_potential_regular hκ ha hd hU hSC hLip x₀ hMode).1
    let B := pathFrame U a d W x A'
    let ρ := (sourceRetainedJoint μ J r).fst
    let K := standardizedBayes μ J r
    let Q := fun p : ℝ=>∫⁻ z,∑ i,directionalCurvaturePrice K (r^2) (adjointFrame B i) p z ∂ρ
    let Z := fun p : ℝ=>∫⁻ z,∑ i,directionalMarkPrice K (r^2) (adjointFrame B i) p z ∂ρ
    (∫⁻ p in Icc p₀ (p₀+1), Z p+Q p)≤ENNReal.ofReal (5*a*(p₀+2)+40*a*(p₀+2)^3)*klDiv μ γ := by
  let : MeasurableSpace (X→L[ℝ]X) := borel _
  let : BorelSpace (X→L[ℝ]X) := ⟨rfl⟩
  intro W B ρ K Q Z
  have hB := path_frame_actual_facts hκ ha hd hU hSC hLip x₀ hMode x A' hA'
  apply actual_frame_window μ hKL J hJ hr ha.le hp (adjointFrame B) (adjoint_frame_measurable B hB.1)
  intro y F
  rw [adjoint_frame_parseval B y F]
  let x' := (toDual ℝ X).symm F
  have hX : ‖x'‖=‖F‖ := (toDual ℝ X).symm.norm_map F
  have hN := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ((B y).le_opNorm x')
  rw [mul_pow,hX] at hN
  exact hN.trans (mul_le_mul_of_nonneg_right (hB.2.1 y) (sq_nonneg _))

def window (μ : Measure X) [SFinite μ] (J : X→L[ℝ]Y) (r p₀ : ℝ)
    {U : X→ℝ} {a : ℝ} {d : T→ℝ} (W : ContDiff ℝ 2 (pathPotential U a d))
    (x : X) (A' : Y→T→X) : ℝ≥0∞ :=
  let B := pathFrame U a d W x A'
  let ρ := (sourceRetainedJoint μ J r).fst
  let K := standardizedBayes μ J r
  let Q := fun p : ℝ=>∫⁻ z,∑ i,directionalCurvaturePrice K (r^2) (adjointFrame B i) p z ∂ρ
  let Z := fun p : ℝ=>∫⁻ z,∑ i,directionalMarkPrice K (r^2) (adjointFrame B i) p z ∂ρ
  ∫⁻ p in Icc p₀ (p₀+1),Z p+Q p

theorem actual_phase_path
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hPhase : klDiv Λ (ν.prod γ)≠⊤)
    (J : X→L[ℝ]Y) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X)
    {r a κ p₀ : ℝ} (hr : r^2≤1/128) (hκ : 1≤κ) (ha : 0<a) (hp : 10≤p₀)
    {U : X→ℝ} (hU : ContDiff ℝ 1 U) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hMode : ∀ x,U x₀≤U x)
    (d : T→ℝ) (hd : (∑ i,(d i)^2)<1) (A' : X→Y→T→X)
    (hA' : ∀ x i,Measurable (fun y=>A' x y i)) :
    let W := (path_potential_regular hκ ha hd hU hSC hLip x₀ hMode).1
    (∫⁻ x,window (Λ.condKernel x) J r p₀ W x (A' x) ∂Λ.fst) ≤
      ENNReal.ofReal (5*a*(p₀+2)+40*a*(p₀+2)^3)*
        ENNReal.ofReal ((klDiv Λ (ν.prod γ)).toReal-(klDiv Λ.fst ν).toReal) := by
  intro W
  let K := fun x=>klDiv (Λ.condKernel x) γ
  let D := klDiv Λ (Λ.fst.prod γ)
  have hPhaseD := phase_conditional_entropy_eq Λ ν γ hPhase
  have hDfin : D≠⊤ := hPhaseD.2.1
  have hC : D = ENNReal.ofReal ((klDiv Λ (ν.prod γ)).toReal-(klDiv Λ.fst ν).toReal) := by
    rw [←hPhaseD.2.2,ENNReal.ofReal_toReal hDfin]
  have hI : (∫⁻ x,K x ∂Λ.fst)=D := by
    have h := klDiv_compProd_right (μ:=Λ.fst) (κ:=Λ.condKernel) (η:=Kernel.const X γ)
    rw [Λ.disintegrate Λ.condKernel,Measure.compProd_const] at h
    simpa only [K,D,Kernel.const_apply] using h.symm
  have hKM : Measurable K := by simpa only [K,Kernel.const_apply] using Kernel.measurable_klDiv Λ.condKernel (Kernel.const X γ)
  rw [←hC,←hI,←lintegral_const_mul _ hKM]
  apply lintegral_mono_ae
  filter_upwards [ae_lt_top hKM (hI.symm ▸ hDfin)] with x hx
  exact actual_path_terminal (Λ.condKernel x) hx.ne J hJ hr hκ ha hp hU hSC hLip x₀ hMode x d hd (A' x) (hA' x)

end
end ColdStartV13.VisitTerminalPath
#print axioms ColdStartV13.VisitTerminalPath.actual_phase_path
#print axioms ColdStartV13.VisitTerminalPath.actual_path_terminal
