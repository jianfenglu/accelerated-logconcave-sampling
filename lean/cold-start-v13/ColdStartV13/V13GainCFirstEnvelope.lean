import ColdStartV13.V13GainCFirstCalculus

/-!
# Tensor first cut is an actual derivative-norm envelope

An operator bound in the output-versus-two-inputs cut controls
the ordinary Fréchet derivative norm. The reverse is not used:
a bound for each supplied direction is insufficient for the
Gaussian C₁ split. This direction supplies Bochner domination.
-/
namespace ColdStartV13.V13GainCFirstEnvelope

open ContinuousLinearMap Finset
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowLinearSplit
open ColdStartV13.V13GainCFirstTensor ColdStartV13.V13GainCFirstCalculus
open private ColdStartV13.ImplicitRowStarCML.basisDir_sum from ColdStartV13.ImplicitRowStarCML

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev DMap (I : Type*) [Fintype I] := V I→L[ℝ]Endo I

private local instance : NormedAddCommGroup (Endo I) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Endo I) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (DMap I) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (DMap I) := ContinuousLinearMap.toNormedSpace

theorem opNorm_le_of_twoCuts (D : DMap I) {c : ℝ} (hc : 0≤c)
    (h : twoCuts (jacobianCoeff D) c) : ‖D‖≤c := by
  apply opNorm_le_bound _ hc
  intro v
  apply opNorm_le_bound _ (by positivity)
  intro w
  let p := fun (q : I×I)=>v q.1*w q.2
  have hp : energy p=‖v‖^2*‖w‖^2 := by
    have hv : energy (fun i=>v i)=‖v‖^2 := by
      rw [← sqrt_energy_eq_norm,Real.sq_sqrt (energy_nonneg _)]
    have hw : energy (fun i=>w i)=‖w‖^2 := by
      rw [← sqrt_energy_eq_norm,Real.sq_sqrt (energy_nonneg _)]
    rw [← hv,← hw]
    unfold energy p
    rw [Fintype.sum_prod_type,mul_sum]
    simp only [mul_pow]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_mul]
  have he (i : I) : action (outputSplit (jacobianCoeff D)) p i=D v w i := by
    let q := PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) i
    have hv : D v w i=∑ k,v k*D (basisDir k) w i := by
      let E := q.comp ((ContinuousLinearMap.apply ℝ (V I) w).comp D)
      have hh := congrArg E (ColdStartV13.ImplicitRowStarCML.basisDir_sum v)
      simpa only [E,q,comp_apply,map_sum,map_smul,ContinuousLinearMap.apply_apply,
        PiLp.proj_apply,smul_eq_mul] using hh.symm
    have hw (k : I) : D (basisDir k) w i=∑ j,w j*D (basisDir k) (basisDir j) i := by
      let E := q.comp (D (basisDir k))
      have hh := congrArg E (ColdStartV13.ImplicitRowStarCML.basisDir_sum w)
      simpa only [E,q,comp_apply,map_sum,map_smul,PiLp.proj_apply,smul_eq_mul] using hh.symm
    rw [hv]
    unfold action p outputSplit jacobianCoeff
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro k _
    rw [hw,mul_sum]
    exact sum_congr rfl (fun j _=>by ring)
  have hE := energyBound_of_splitBound hc h.1 p
  change energy (action (outputSplit (jacobianCoeff D)) p)≤c^2*energy p at hE
  rw [show action (outputSplit (jacobianCoeff D)) p = (fun i=>D v w i) from funext he,hp] at hE
  rw [← sqrt_energy_eq_norm]
  have hS := Real.sqrt_le_sqrt hE
  rw [Real.sqrt_mul (sq_nonneg c),Real.sqrt_mul (sq_nonneg ‖v‖),
    Real.sqrt_sq hc,Real.sqrt_sq (norm_nonneg v),Real.sqrt_sq (norm_nonneg w)] at hS
  exact hS.trans_eq (by ring)

/-- Uniform cut control of a genuine positive-scale derivative gives
the integrable unscaled norm envelope used under the Bochner sign. -/
theorem derivative_norm_le_div_of_firstCuts
    {F : V I→Endo I} {x : V I} {ρ c : ℝ} (hρ : 0<ρ) (hc : 0≤c)
    (h : firstCuts ρ F x c) : ‖fderiv ℝ F x‖≤c/ρ := by
  have hn := opNorm_le_of_twoCuts (ρ • fderiv ℝ F x) hc h
  rw [norm_smul,Real.norm_of_nonneg hρ.le] at hn
  exact (le_div_iff₀ hρ).mpr (by simpa only [mul_comm] using hn)

end
end ColdStartV13.V13GainCFirstEnvelope
