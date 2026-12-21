import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticVariancePlan
import Mathlib.MeasureTheory.Function.L2Space

/-! Exact cost continuity in a shared pair of square-integrable seed realizations. -/
namespace ColdStartV13.KineticSeedCost
open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open ColdStartV13.TransportFromLSI ColdStartV13.KineticVariancePlan
open scoped ENNReal ProbabilityTheory MeasureTheory RealInnerProductSpace
noncomputable section
variable {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem square_L2 {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {f : D→E} (hf : MemLp f 2 μ) :
      ‖hf.toLp f‖^2 = ∫ z, ‖f z‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae <| hf.coeFn_toLp.mono fun z hz => by
    change inner ℝ (hf.toLp f z) (hf.toLp f z) = _
    rw [hz,real_inner_self_eq_norm_sq]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem pull_L2 {D T : Type*} [MeasurableSpace D] [MeasurableSpace T]
    {μ : Measure D} {ν : Measure T} [IsFiniteMeasure ν] {θ : D→T} (hθ : MeasurePreserving θ μ ν)
    {f : T→E} (hf : MemLp f 2 ν) :
    ‖(hf.comp_measurePreserving hθ).toLp (f ∘ θ)‖ =
      Real.sqrt (∫ z, ‖f z‖^2 ∂ν) := by
  rw [← Real.sqrt_sq (norm_nonneg _),square_L2]
  have hA : AEStronglyMeasurable (fun z => ‖f z‖^2) (μ.map θ) := by
    rw [hθ.map_eq]
    exact (hf.integrable_norm_pow' (p:=2)).aestronglyMeasurable
  congr 1
  calc
    _ = ∫ x, ‖f x‖^2 ∂(μ.map θ) := (integral_map hθ.measurable.aemeasurable hA).symm
    _ = _ := by rw [hθ.map_eq]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem pull_L2_sub {D T : Type*} [MeasurableSpace D] [MeasurableSpace T]
    {μ : Measure D} {ν : Measure T} [IsFiniteMeasure ν] {θ : D→T} (hθ : MeasurePreserving θ μ ν)
    {f g : T→E} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ‖(hf.comp_measurePreserving hθ).toLp (f ∘ θ) -
      (hg.comp_measurePreserving hθ).toLp (g ∘ θ)‖ =
      Real.sqrt (∫ z, ‖f z-g z‖^2 ∂ν) := by
  have he := MemLp.toLp_sub (hf.comp_measurePreserving hθ) (hg.comp_measurePreserving hθ)
  have h := pull_L2 hθ (hf.sub hg)
  exact (congrArg norm he.symm).trans h

set_option maxHeartbeats 500000 in
omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The little positive tolerance works with a pointwise seed L² size
and needs no common uniform bound over the parameter space. -/
theorem seed_cost_stability (μ : Measure A) (ν : Measure B) (π : Measure (A×B))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure π]
    (hπX : π.fst = μ) (hπY : π.snd = ν)
    {X X' : A→E} {Y Y' : B→E}
    (hX : MemLp X 2 μ) (hX' : MemLp X' 2 μ)
    (hY : MemLp Y 2 ν) (hY' : MemLp Y' 2 ν)
    {η : ℝ} (hη : 0 ≤ η) :
    let M := Real.sqrt (∫ a, ‖X a‖^2 ∂μ)+Real.sqrt (∫ b, ‖Y b‖^2 ∂ν)
    let δ := min 1 (η/(8*(1+M)))
    (∫ a, ‖X a-X' a‖^2 ∂μ) ≤ δ^2 →
    (∫ b, ‖Y b-Y' b‖^2 ∂ν) ≤ δ^2 →
    |(∫ z : A×B, halfQuadraticCost (X z.1) (Y z.2) ∂π)-
     (∫ z : A×B, halfQuadraticCost (X' z.1) (Y' z.2) ∂π)| ≤ η/4 := by
  dsimp only
  let M := Real.sqrt (∫ a, ‖X a‖^2 ∂μ)+Real.sqrt (∫ b, ‖Y b‖^2 ∂ν)
  let δ := min 1 (η/(8*(1+M)))
  change (∫ a, ‖X a-X' a‖^2 ∂μ) ≤ δ^2 →
    (∫ b, ‖Y b-Y' b‖^2 ∂ν) ≤ δ^2 → _
  intro hDX hDY
  let F : MeasurePreserving (Prod.fst : A×B→A) π μ := ⟨measurable_fst,hπX⟩
  let G : MeasurePreserving (Prod.snd : A×B→B) π ν := ⟨measurable_snd,hπY⟩
  let x := hX.comp_measurePreserving F
  let x' := hX'.comp_measurePreserving F
  let y := hY.comp_measurePreserving G
  let y' := hY'.comp_measurePreserving G
  let A0 := x.toLp _
  let A1 := x'.toLp _
  let B0 := y.toLp _
  let B1 := y'.toLp _
  let D0 := A0-B0
  let D1 := A1-B1
  have hM : 0 ≤ M := by unfold M; positivity
  have hδ : 0 ≤ δ := le_min zero_le_one (div_nonneg hη (by positivity))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδη : δ*(8*(1+M)) ≤ η := (le_div_iff₀ (by positivity : 0 < 8*(1+M))).mp (min_le_right _ _)
  have hNorm0 : ‖D0‖ ≤ M := by
    have hx := pull_L2 F hX
    have hy := pull_L2 G hY
    exact (norm_sub_le _ _).trans_eq (by change ‖A0‖+‖B0‖ = M; unfold M; rw [hx,hy])
  have hxD : ‖A0-A1‖ ≤ δ := by
    calc
      ‖A0-A1‖ = Real.sqrt (∫ z, ‖X z-X' z‖^2 ∂μ) := pull_L2_sub F hX hX'
      _ ≤ Real.sqrt (δ^2) := Real.sqrt_le_sqrt hDX
      _ = δ := Real.sqrt_sq hδ
  have hyD : ‖B0-B1‖ ≤ δ := by
    calc
      ‖B0-B1‖ = Real.sqrt (∫ z, ‖Y z-Y' z‖^2 ∂ν) := pull_L2_sub G hY hY'
      _ ≤ Real.sqrt (δ^2) := Real.sqrt_le_sqrt hDY
      _ = δ := Real.sqrt_sq hδ
  have hDiff : ‖D0-D1‖ ≤ 2*δ := by
    have hE : D0-D1 = (A0-A1)-(B0-B1) := by unfold D0 D1; abel
    rw [hE]
    linarith only [(norm_sub_le (A0-A1) (B0-B1)),hxD,hyD]
  have hDiffA := (abs_norm_sub_norm_le D0 D1).trans hDiff
  have hNorm1 : ‖D1‖ ≤ M+2*δ := by
    have h := (abs_le.mp hDiffA).1
    linarith only [h,hNorm0]
  have hE0 : (∫ z : A×B, halfQuadraticCost (X z.1) (Y z.2) ∂π) = ‖D0‖^2/2 := by
    have hE : ‖D0‖^2 = ∫ z : A×B, ‖X z.1-Y z.2‖^2 ∂π := by
      have hxy := MemLp.toLp_sub x y
      exact (congrArg (fun f : Lp E 2 π => ‖f‖^2) hxy.symm).trans (square_L2 (x.sub y))
    rw [hE,← integral_div]
    rfl
  have hE1 : (∫ z : A×B, halfQuadraticCost (X' z.1) (Y' z.2) ∂π) = ‖D1‖^2/2 := by
    have hE : ‖D1‖^2 = ∫ z : A×B, ‖X' z.1-Y' z.2‖^2 ∂π := by
      have hxy := MemLp.toLp_sub x' y'
      exact (congrArg (fun f : Lp E 2 π => ‖f‖^2) hxy.symm).trans (square_L2 (x'.sub y'))
    rw [hE,← integral_div]
    rfl
  rw [hE0,hE1,← sub_div,abs_div,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),
    show ‖D0‖^2-‖D1‖^2 = (‖D0‖-‖D1‖)*(‖D0‖+‖D1‖) by ring,
    abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hSum : ‖D0‖+‖D1‖ ≤ 2*(M+1) := by linarith only [hNorm0,hNorm1,hδ₁]
  have hProd := mul_le_mul hDiffA hSum
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (by norm_num) hδ)
  linarith only [hProd,hδη]

omit [InnerProductSpace ℝ E] in
/-- Relate the real seed cost to the exact cost on the pushed positions. -/
theorem planCost_map_real (μ : Measure A) (ν : Measure B) (π : Measure (A×B))
    [IsFiniteMeasure π]
    (hπX : π.fst = μ) (hπY : π.snd = ν)
    {X : A→E} {Y : B→E} (hX : Measurable X) (hY : Measurable Y)
    (hXL : MemLp X 2 μ) (hYL : MemLp Y 2 ν) :
    planCost (π.map (fun z : A×B => (X z.1,Y z.2))) =
      ENNReal.ofReal (∫ z : A×B, halfQuadraticCost (X z.1) (Y z.2) ∂π) := by
  have hLp := (hXL.comp_measurePreserving
      (show MeasurePreserving (Prod.fst : A×B→A) π μ from ⟨measurable_fst,hπX⟩)).sub
      (hYL.comp_measurePreserving
      (show MeasurePreserving (Prod.snd : A×B→B) π ν from ⟨measurable_snd,hπY⟩))
  have hi : Integrable (fun z : A×B => halfQuadraticCost (X z.1) (Y z.2)) π :=
    (hLp.integrable_norm_pow' (p:=2)).div_const 2
  unfold planCost
  have hF : Measurable (fun z : E×E => ENNReal.ofReal (halfQuadraticCost z.1 z.2)) := by
    unfold halfQuadraticCost; fun_prop
  have hMap : Measurable (fun z : A×B => (X z.1,Y z.2)) :=
    (hX.comp measurable_fst).prodMk (hY.comp measurable_snd)
  rw [lintegral_map hF hMap]
  exact (ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => by unfold halfQuadraticCost; positivity)).symm

end
end ColdStartV13.KineticSeedCost

#print axioms ColdStartV13.KineticSeedCost.seed_cost_stability
#print axioms ColdStartV13.KineticSeedCost.planCost_map_real

#assert_standard_axioms ColdStartV13.KineticSeedCost.seed_cost_stability
#assert_standard_axioms ColdStartV13.KineticSeedCost.planCost_map_real
