import ColdStartV13.V13GainCSecondPrefix
import ColdStartV13.V13GainCSecondMeasurable
import ColdStartV13.V13GainCFirstEnvelope
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Exact twice differentiated signed Bochner integrals used for C₂.
The time family need only be strongly measurable in value. Its
actual spatial derivatives are measurable by finite-basis
difference quotients, not by a false time-continuity assumption.
-/
namespace ColdStartV13.V13GainCSecondIntegral

open Finset Set Filter MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowLinearSplit ColdStartV13.V13GainCFirstCalculus
open ColdStartV13.V13GainCRankFourCross ColdStartV13.V13GainCSecondInverseCuts
open ColdStartV13.V13GainCFirstEnvelope ColdStartV13.V13GainCSecondPrefix
open private ColdStartV13.ImplicitRowStarCML.basisDir_sum from ColdStartV13.ImplicitRowStarCML
open private ColdStartV13.V13GainCSecondPrefix.testedIntegral from ColdStartV13.V13GainCSecondPrefix
open scoped ContDiff Topology

noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev DMap₂ (I : Type*) [Fintype I] := V I→L[ℝ]DMap I

private local instance : NormedAddCommGroup (Endo I) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Endo I) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (DMap I) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (DMap I) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (DMap₂ I) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (DMap₂ I) := ContinuousLinearMap.toNormedSpace

open ColdStartV13.V13GainCSecondMeasurable

set_option maxHeartbeats 560000 in
private theorem opNorm_le_of_rankFour (D : DMap₂ I) {c : ℝ} (hc : 0≤c)
    (h : splitBound (outputSplit₂ (coeff₂ (fun v w=>D v w))) c) : ‖D‖≤c := by
  apply opNorm_le_bound _ hc
  intro v
  apply opNorm_le_bound _ (by positivity)
  intro w
  apply opNorm_le_bound _ (by positivity)
  intro z
  let p := fun q : DerivColumn2 I=>w q.1.1*v q.1.2*z q.2
  have ep : energy p = ‖w‖^2*‖v‖^2*‖z‖^2 := by
    have e0 (y : V I) : energy (fun i=>y i)=‖y‖^2 := by
      rw [← sqrt_energy_eq_norm,Real.sq_sqrt (energy_nonneg _)]
    rw [← e0 w,← e0 v,← e0 z]
    simp only [energy,p,Fintype.sum_prod_type,mul_pow]
    calc
      _ = (∑ k,∑ l,(w k)^2*(v l)^2)*(∑ j,(z j)^2) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro k _
        rw [sum_mul]
        apply sum_congr rfl
        intro l _
        rw [mul_sum]
      _ = _ := by
        simp only [sum_mul,mul_sum]
        apply sum_congr rfl
        intro j _
        rw [sum_comm]
  have he (i : I) : action (outputSplit₂ (coeff₂ (fun v w=>D v w))) p i=D v w z i := by
    let q := PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) i
    have hv : D v w z i=∑ l,v l*D (basisDir l) w z i := by
      let L := q.comp ((ContinuousLinearMap.apply ℝ (V I) z).comp
        ((ContinuousLinearMap.apply ℝ (Endo I) w).comp D))
      have h := congrArg L (ColdStartV13.ImplicitRowStarCML.basisDir_sum v)
      simpa only [L,q,comp_apply,ContinuousLinearMap.apply_apply,map_sum,map_smul,
        PiLp.proj_apply,smul_eq_mul] using h.symm
    have hw (l : I) : D (basisDir l) w z i=∑ k,w k*D (basisDir l) (basisDir k) z i := by
      let L := q.comp ((ContinuousLinearMap.apply ℝ (V I) z).comp (D (basisDir l)))
      have h := congrArg L (ColdStartV13.ImplicitRowStarCML.basisDir_sum w)
      simpa only [L,q,comp_apply,ContinuousLinearMap.apply_apply,map_sum,map_smul,
        PiLp.proj_apply,smul_eq_mul] using h.symm
    have hz (l k : I) : D (basisDir l) (basisDir k) z i=
        ∑ j,z j*D (basisDir l) (basisDir k) (basisDir j) i := by
      let L := q.comp (D (basisDir l) (basisDir k))
      have h := congrArg L (ColdStartV13.ImplicitRowStarCML.basisDir_sum z)
      simpa only [L,q,comp_apply,map_sum,map_smul,PiLp.proj_apply,smul_eq_mul] using h.symm
    simp only [hv,hw,hz,mul_sum]
    unfold action outputSplit₂ coeff₂ p
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro j _
    ring
  have hE := energyBound_of_splitBound hc h p
  change energy (action (outputSplit₂ (coeff₂ (fun v w=>D v w))) p)≤c^2*energy p at hE
  rw [show action (outputSplit₂ (coeff₂ (fun v w=>D v w))) p = (fun i=>D v w z i) from funext he,ep] at hE
  rw [← sqrt_energy_eq_norm]
  have hS := Real.sqrt_le_sqrt hE
  rw [Real.sqrt_mul (sq_nonneg c),Real.sqrt_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    Real.sqrt_mul (sq_nonneg ‖w‖),Real.sqrt_sq hc,Real.sqrt_sq (norm_nonneg w),
    Real.sqrt_sq (norm_nonneg v),Real.sqrt_sq (norm_nonneg z)] at hS
  exact hS.trans_eq (by ring)

theorem second_derivative_norm_of_cuts {F : V I→Endo I} {ρ c : ℝ}
    (hρ : 0<ρ) (hc : 0≤c) (x : V I) (h : secondCuts ρ F x c) :
    ‖fderiv ℝ (fderiv ℝ F) x‖≤c/ρ^2 := by
  let D := fderiv ℝ (fderiv ℝ F) x
  have he : coeff₂ (fun v w=>(ρ^2 • D) v w)=
      coeff₂ (fun v w=>ρ^2 • inverseD₂ F x v w) := by
    funext i j k l
    simp only [coeff₂,smul_apply,inverseD₂_nested,D]
  have hN := opNorm_le_of_rankFour (ρ^2 • D) hc (he.symm ▸ h.1)
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg ρ)] at hN
  exact (le_div_iff₀ (sq_pos_of_pos hρ)).mpr (by simpa only [mul_comm] using hN)

set_option maxHeartbeats 1550000 in
theorem signed_secondIntegral {μ : Measure ℝ} {ρ : ℝ} (hρ : 0<ρ)
    (F : ℝ→V I→Endo I) (hF : ∀ t,ContDiff ℝ ω (F t))
    (hm : ∀ y,StronglyMeasurable (fun t=>F t y))
    (b₀ b₁ b₂ : ℝ→ℝ) (hi₀ : Integrable b₀ μ) (hi₁ : Integrable b₁ μ)
    (hi₂ : Integrable b₂ μ) (hb₁ : ∀ t,0≤b₁ t) (hb₂ : ∀ t,0≤b₂ t)
    (h₀ : ∀ t y,‖F t y‖≤b₀ t)
    (h₁ : ∀ t y,firstCuts ρ (F t) y (b₁ t))
    (h₂ : ∀ t y,secondCuts ρ (F t) y (b₂ t)) (x : V I) :
    let P := fun y=>∫ t,F t y ∂μ
    Differentiable ℝ P ∧ Differentiable ℝ (fderiv ℝ P) ∧ secondCuts ρ P x (∫ t,b₂ t ∂μ) := by
  intro P
  let D := fun t=>fderiv ℝ (F t)
  let E := fun t=>fderiv ℝ (D t)
  have hd (t : ℝ) : ContDiff ℝ ω (D t) := (hF t).fderiv_right (m:=ω) (by simp)
  have hDm (y : V I) : StronglyMeasurable (fun t=>D t y) :=
    fderiv_time_stronglyMeasurable F (fun t=>(hF t).differentiable (by simp)) hm y
  have hEm (y : V I) : StronglyMeasurable (fun t=>E t y) :=
    fderiv_time_stronglyMeasurable D (fun t=>(hd t).differentiable (by simp)) hDm y
  have hF₀ (y : V I) : Integrable (fun t=>F t y) μ :=
    hi₀.mono' (hm y).aestronglyMeasurable (Eventually.of_forall fun t=>h₀ t y)
  have hDn (t : ℝ) (y : V I) : ‖D t y‖≤b₁ t/ρ :=
    derivative_norm_le_div_of_firstCuts hρ (hb₁ t) (h₁ t y)
  have hEn (t : ℝ) (y : V I) : ‖E t y‖≤b₂ t/ρ^2 :=
    second_derivative_norm_of_cuts hρ (hb₂ t) y (h₂ t y)
  have hiD := hi₁.div_const ρ
  have hiE := hi₂.div_const (ρ^2)
  have hDi (y : V I) : Integrable (fun t=>D t y) μ :=
    hiD.mono' (hDm y).aestronglyMeasurable (Eventually.of_forall fun t=>hDn t y)
  have hEi (y : V I) : Integrable (fun t=>E t y) μ :=
    hiE.mono' (hEm y).aestronglyMeasurable (Eventually.of_forall fun t=>hEn t y)
  have hP₁ (y : V I) : HasFDerivAt P (∫ t,D t y ∂μ) y :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (s:=univ) univ_mem
      (Eventually.of_forall fun z=>(hm z).aestronglyMeasurable) (hF₀ y)
      (hDm y).aestronglyMeasurable (Eventually.of_forall fun t z _=>hDn t z) hiD
      (Eventually.of_forall fun t z _=>((hF t).differentiable (by simp) z).hasFDerivAt)
  have hP₂ (y : V I) : HasFDerivAt (fderiv ℝ P) (∫ t,E t y ∂μ) y := by
    have he : fderiv ℝ P = fun z=>∫ t,D t z ∂μ := funext (fun z=>(hP₁ z).fderiv)
    rw [he]
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s:=univ) univ_mem
      (Eventually.of_forall fun z=>(hDm z).aestronglyMeasurable) (hDi y)
      (hEm y).aestronglyMeasurable (Eventually.of_forall fun t z _=>hEn t z) hiE
      (Eventually.of_forall fun t z _=>((hd t).differentiable (by simp) z).hasFDerivAt)
  refine ⟨(fun y=>(hP₁ y).differentiableAt),(fun y=>(hP₂ y).differentiableAt),?_⟩
  let G := fun t=>coeff₂ (fun v w=>ρ^2 • inverseD₂ (F t) x v w)
  let H := coeff₂ (fun v w=>ρ^2 • inverseD₂ P x v w)
  let D₂ := fun t=>ρ^2 • E t x
  have hD₂ : Integrable D₂ μ := (hEi x).smul (ρ^2)
  have hG (t : ℝ) (i j k l : I) :
      G t i j k l=D₂ t (basisDir l) (basisDir k) (basisDir j) i := by
    simp only [G,D₂,E,D,coeff₂,inverseD₂_nested,smul_apply]
  have hf (i j k l : I) : Integrable (fun t=>G t i j k l) μ := by
    let B := (PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) i).comp
      ((ContinuousLinearMap.apply ℝ (V I) (basisDir j)).comp
      ((ContinuousLinearMap.apply ℝ (Endo I) (basisDir k)).comp
      (ContinuousLinearMap.apply ℝ (DMap I) (basisDir l))))
    simpa only [B,hG,Function.comp_apply,comp_apply,ContinuousLinearMap.apply_apply,PiLp.proj_apply]
      using B.integrable_comp hD₂
  have he (i j k l : I) : H i j k l=∫ t,G t i j k l ∂μ := by
    have hi' := hD₂
    rw [show H i j k l=(∫ t,D₂ t ∂μ) (basisDir l) (basisDir k) (basisDir j) i by
      simp only [H,coeff₂,inverseD₂_nested,(hP₂ x).fderiv, D₂,integral_smul,smul_apply]]
    rw [integral_apply hi']
    have hk : Integrable (fun t=>D₂ t (basisDir l)) μ :=
      (ContinuousLinearMap.apply ℝ (DMap I) (basisDir l)).integrable_comp hi'
    rw [integral_apply hk]
    have hj : Integrable (fun t=>D₂ t (basisDir l) (basisDir k)) μ :=
      (ContinuousLinearMap.apply ℝ (Endo I) (basisDir k)).integrable_comp hk
    rw [integral_apply hj]
    let π := PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) i
    have hπ : Integrable (fun t=>D₂ t (basisDir l) (basisDir k) (basisDir j)) μ :=
      (ContinuousLinearMap.apply ℝ (V I) (basisDir j)).integrable_comp hj
    change π (∫ t,D₂ t (basisDir l) (basisDir k) (basisDir j) ∂μ)=_
    rw [← π.integral_comp_comm hπ]
    apply integral_congr_ae
    exact Eventually.of_forall fun t=>(hG t i j k l).symm
  change twoCuts₂ H _
  constructor
  · rw [show outputSplit₂ H = fun i q=>∫ t,outputSplit₂ (G t) i q ∂μ from
       funext fun i=>funext fun q=>he i q.2 q.1.1 q.1.2]
    exact ColdStartV13.V13GainCSecondPrefix.testedIntegral _ b₂ hi₂ (fun i q=>hf i q.2 q.1.1 q.1.2) (fun t=>(h₂ t x).1)
  · rw [show inputSplit₂ H = fun i q=>∫ t,inputSplit₂ (G t) i q ∂μ from
       funext fun i=>funext fun q=>he q.2 i q.1.1 q.1.2]
    exact ColdStartV13.V13GainCSecondPrefix.testedIntegral _ b₂ hi₂ (fun i q=>hf q.2 i q.1.1 q.1.2) (fun t=>(h₂ t x).2)

end
end ColdStartV13.V13GainCSecondIntegral
