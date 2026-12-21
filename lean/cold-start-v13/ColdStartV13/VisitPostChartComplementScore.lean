import ColdStartV13.VisitPostChartFourthUtilities
import ColdStartV13.VisitTerminalUnitSource
namespace ColdStartV13.VisitPostChartComplementScore
open MeasureTheory ProbabilityTheory InnerProductSpace WithLp Set
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitRawFullDensity ColdStartV13.VisitPostChartFourthTransport
open scoped ENNReal NNReal
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]
local notation "S" => X×E
def readPair (Q : X→L[ℝ]E) : S→L[ℝ](X×X) :=
  (ContinuousLinearMap.fst ℝ X E).prod (Q.adjoint.comp (ContinuousLinearMap.snd ℝ X E))
def productLift (Q : X→L[ℝ]E) (f : X×X→ℝ) (z : S) :=
  pairDensity stdDensity z * (f (readPair Q z) /stdDensity (WithLp.toLp 2 (readPair Q z)))
def c (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ((Real.sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ V
theorem c_pos (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : 0<c V := by
  unfold c
  positivity
theorem log_std (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (v : V) :
    Real.log (stdDensity v)=Real.log (c V)-‖v‖^2/2 := by
  rw [show stdDensity v=c V*Real.exp (-‖v‖^2/2) from rfl,Real.log_mul (c_pos _).ne' (Real.exp_pos _).ne',Real.log_exp]
  ring

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem log_lift (Q : X→L[ℝ]E) (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X)
    (f : X×X→ℝ) (hf : ∀z,0<f z) :
    Real.log ∘ productLift Q f = fun z=>
      Real.log (f (readPair Q z))+
      (Real.log (c X)+Real.log (c E)-Real.log (c (Joint X)))-
      ‖remComp Q hQ z.2‖^2/2 := by
  funext z
  dsimp only [Function.comp_apply,productLift,pairDensity]
  rw [Real.log_mul (mul_pos (stdDensity_pos _) (stdDensity_pos _)).ne'
      (div_pos (hf _) (stdDensity_pos _)).ne',Real.log_mul (stdDensity_pos _).ne' (stdDensity_pos _).ne',
      Real.log_div (hf _).ne' (stdDensity_pos _).ne',log_std,log_std,log_std,
      WithLp.prod_norm_sq_eq_of_L2]
  have hh : ‖remComp Q hQ z.2‖^2=‖z.2‖^2-‖Q.adjoint z.2‖^2 := remainder_normSq Q hQ _
  change _+(_- (Real.log (c (Joint X))-(‖z.1‖^2+‖Q.adjoint z.2‖^2)/2))=_
  rw [hh]
  ring

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem read_bound (Q : X→L[ℝ]E) (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X) :
    ‖readPair Q‖≤1 ∧ ‖remComp Q hQ‖≤1 := by
  have hh (y : E) : ‖remComp Q hQ y‖^2=‖y‖^2-‖Q.adjoint y‖^2 := remainder_normSq Q hQ _
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change max ‖z.1‖ ‖Q.adjoint z.2‖≤1*max ‖z.1‖ ‖z.2‖
    rw [one_mul]
    apply max_le_max le_rfl
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith only [hh z.2,sq_nonneg ‖remComp Q hQ z.2‖]
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith only [hh y,sq_nonneg ‖Q.adjoint y‖]

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem differential (Q : X→L[ℝ]E) (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X)
    (f : X×X→ℝ) (hf : ∀z,0<f z) (hd : Differentiable ℝ f) (z : S) :
    ‖absScore (productLift Q f) z‖ ≤ ‖absScore f (readPair Q z)‖+‖remComp Q hQ z.2‖ := by
  let R := (remComp Q hQ).comp (ContinuousLinearMap.snd ℝ X E)
  have hR : ‖R‖≤1 := ((remComp Q hQ).opNorm_comp_le _).trans
    ((mul_le_mul (read_bound Q hQ).2 (ContinuousLinearMap.norm_snd_le ..) (ContinuousLinearMap.snd ℝ X E).opNorm_nonneg zero_le_one).trans_eq (one_mul _))
  have hA := (hd.log (fun z=>(hf z).ne') (readPair Q z)).hasFDerivAt.comp z (readPair Q).hasFDerivAt
  have hB := (R.hasFDerivAt (x:=z)).norm_sq
  let c₀ := Real.log (c X)+Real.log (c E)-Real.log (c (Joint X))
  have hB' : HasFDerivAt (fun w=>‖R w‖^2/2) ((innerSL ℝ (R z)).comp R) z := by
    let A := (innerSL ℝ (R z)).comp R
    have he : ((2:ℝ)⁻¹) • ((2:ℕ) • A)=A := by
      apply ContinuousLinearMap.ext
      intro w
      change ((2:ℝ)⁻¹) * ((2:ℕ) • (A w))=A w
      rw [two_smul]
      ring
    have ht := hB.const_smul ((2:ℝ)⁻¹)
    change HasFDerivAt ((2:ℝ)⁻¹ • fun w=>‖R w‖^2) ((2:ℝ)⁻¹ • ((2:ℕ) • A)) z at ht
    rw [he] at ht
    have heq : (fun w=>‖R w‖^2/2)=((2:ℝ)⁻¹ • fun w=>‖R w‖^2) := by
      funext w
      change ‖R w‖^2/2=(2:ℝ)⁻¹*‖R w‖^2
      ring
    rw [heq]
    exact ht
  have hF := (hA.add_const c₀).sub hB'
  have hId := hF.fderiv
  rw [show absScore (productLift Q f) z=fderiv ℝ (Real.log ∘ productLift Q f) z from rfl,log_lift Q hQ f hf]
  change ‖fderiv ℝ (fun w=>Real.log (f (readPair Q w))+c₀-‖R w‖^2/2) z‖≤_
  have heq : fderiv ℝ (fun w=>Real.log (f (readPair Q w))+c₀-‖R w‖^2/2) z =
      (absScore f (readPair Q z)).comp (readPair Q) - (innerSL ℝ (R z)).comp R := hId
  rw [heq]
  refine (norm_sub_le ((absScore f (readPair Q z)).comp (readPair Q)) ((innerSL ℝ (R z)).comp R)).trans (add_le_add ?_ ?_)
  · exact ((absScore f (readPair Q z)).opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) (read_bound Q hQ).1)
  · have hh := (innerSL ℝ (R z)).opNorm_comp_le R
    rw [innerSL_apply_norm] at hh
    have hle := hh.trans (mul_le_of_le_one_right (norm_nonneg _) hR)
    exact hle
end
end ColdStartV13.VisitPostChartComplementScore
