import ColdStartV13.V13GainCSecondPrefix
import ColdStartV13.V13GainCFirstEnvelope
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Exact twice differentiated signed Bochner integrals used for C₂.
The time family need only be strongly measurable in value. Its
actual spatial derivatives are measurable by finite-basis
difference quotients, not by a false time-continuity assumption.
-/
namespace ColdStartV13.V13GainCSecondMeasurable

open Finset Set Filter MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowLinearSplit ColdStartV13.V13GainCFirstCalculus
open ColdStartV13.V13GainCRankFourCross ColdStartV13.V13GainCSecondInverseCuts
open ColdStartV13.V13GainCFirstEnvelope ColdStartV13.V13GainCSecondPrefix
open private ColdStartV13.ImplicitRowStarCML.basisDir_sum from ColdStartV13.ImplicitRowStarCML
open private ColdStartV13.V13GainCSecondPrefix.testedIntegral from ColdStartV13.V13GainCSecondPrefix
open scoped ContDiff Topology

noncomputable section
variable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]

abbrev DMap₂ (I : Type*) [Fintype I] := V I→L[ℝ]DMap I

private local instance : NormedAddCommGroup (Endo I) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Endo I) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (DMap I) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (DMap I) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (DMap₂ I) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (DMap₂ I) := ContinuousLinearMap.toNormedSpace

omit [MeasurableSpace Ω] [DecidableEq I] in
theorem inverseD₂_nested (F : V I→Endo I) (x v w : V I) :
    inverseD₂ F x v w=(fderiv ℝ (fderiv ℝ F) x v) w := by
  simp only [inverseD₂,iteratedFDeriv_succ_apply_right (n:=1),Fin.init_snoc,
    Fin.snoc_last,iteratedFDeriv_one_apply]

set_option maxHeartbeats 500000 in
theorem fderiv_time_stronglyMeasurable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : Ω→V I→G) (hF : ∀ t,Differentiable ℝ (F t))
    (hm : ∀ y,StronglyMeasurable (fun t=>F t y)) (x : V I) :
    StronglyMeasurable (fun t=>fderiv ℝ (F t) x) := by
  let ε := fun n : ℕ=>(1:ℝ)/((n:ℝ)+1)
  have hε : Tendsto ε atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall (fun n=>by
        simpa only [mem_compl_iff,mem_singleton_iff] using (ne_of_gt (by dsimp [ε]; positivity : 0<ε n)))⟩
  let L (j : I) : G→L[ℝ](V I→L[ℝ]G) :=
    smulRightL ℝ (V I) G (PiLp.proj (𝕜:=ℝ) 2 (fun _ : I=>ℝ) j)
  let f (n : ℕ) (t : Ω) (j : I) : G :=
    (ε n)⁻¹ • (F t (x+(ε n) • basisDir j)-F t x)
  let Q (n : ℕ) (t : Ω) : V I→L[ℝ]G := ∑ j,L j (f n t j)
  have hQ (n : ℕ) : StronglyMeasurable (Q n) :=
    Finset.stronglyMeasurable_fun_sum _ (fun j _=>
      (L j).continuous.comp_stronglyMeasurable (((hm (x+(ε n) • basisDir j)).sub (hm x)).const_smul _))
  have hEq (t : Ω) : (∑ j,L j (fderiv ℝ (F t) x (basisDir j)))=fderiv ℝ (F t) x := by
    ext1 y
    have he (j : I) : L j (fderiv ℝ (F t) x (basisDir j)) y =
        y j • fderiv ℝ (F t) x (basisDir j) := rfl
    have h := congrArg (fderiv ℝ (F t) x) (ColdStartV13.ImplicitRowStarCML.basisDir_sum y)
    simpa only [_root_.sum_apply,he,map_sum,map_smul] using h
  have hLim : Tendsto Q atTop (𝓝 fun t=>fderiv ℝ (F t) x) := by
    rw [tendsto_pi_nhds]
    intro t
    rw [← hEq t]
    apply tendsto_finsetSum _ (fun j _=>?_)
    exact ((L j).continuous.tendsto _).comp
      (((hF t x).hasFDerivAt.hasLineDerivAt (basisDir j)).tendsto_slope_zero.comp hε)
  exact stronglyMeasurable_of_tendsto _ hQ hLim


end
end ColdStartV13.V13GainCSecondMeasurable
