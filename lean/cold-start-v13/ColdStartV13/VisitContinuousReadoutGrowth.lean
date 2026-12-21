import ColdStartV13.VisitFiniteRayEnvelope
import ColdStartV13.ComparisonTableBounds

/-! Uniform noncompact growth of the exact continuous-time root readout.
The nodal force table is unchanged; `rootCoeff` is read at its literal
continuous argument and its uniform row bound is used before summing. -/
namespace ColdStartV13.VisitContinuousReadoutGrowth
open MeasureTheory Set
open ColdStartV13.VisitActualArrayEnvelope ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.InitialRow
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonMomentStep
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitRankOneGaussian
open scoped NNReal BigOperators
set_option maxHeartbeats 1500000

noncomputable section

variable {D E I T : Type*} [NormedAddCommGroup D] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [Fintype I]

theorem weighted_chart_lipschitz (F : I → D → E) (w : T → I → ℝ)
    {K C : NNReal} (hF : ∀ i, LipschitzWith K (F i))
    (hW : ∀ t i, |w t i| ≤ C) (t : T) :
    LipschitzWith ((Fintype.card I : NNReal)*C*K) (fun z => ∑ i, w t i • F i z) := by
  classical
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm,dist_eq_norm,← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, NNReal.coe_mul, NNReal.coe_natCast]
  calc
    _ ≤ ∑ _ : I, (C:ℝ)*((K:ℝ)*‖x-y‖) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul (hW t i) ((hF i).norm_sub_le x y) (norm_nonneg _) C.coe_nonneg
    _ = _ := by simp [mul_assoc]

theorem weighted_chart_origin (F : I → D → E) (w : T → I → ℝ)
    {B C : ℝ} (_hB : 0 ≤ B) (hC : 0 ≤ C)
    (hF : ∀ i, ‖F i 0‖ ≤ B) (hW : ∀ t i, |w t i| ≤ C) (t : T) :
    ‖∑ i, w t i • F i 0‖ ≤ (Fintype.card I : ℝ)*C*B := by
  classical
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ ∑ _ : I, C*B := Finset.sum_le_sum fun i _ =>
      mul_le_mul (hW t i) (hF i) (norm_nonneg _) hC
    _ = _ := by simp [mul_assoc]

theorem rootCoeff_continuous_bound {p : ℕ} (hp : 1 ≤ p) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) 1) (j : Clock p) : |rootCoeff p v j| ≤ 1 := by
  let M := 2^p
  have hM : 2 ≤ M := by simpa only [M,pow_one] using Nat.pow_le_pow_right (by decide : 0<2) hp
  have ho : Quadrature.order (gridN p) = M^2 := order_gridN p hp
  rw [rootCoeff_exact hp]
  exact (abs_coordinate_le_row _ _).trans ((coeff_bound hM ho hv.1 hv.2).trans (by
    apply (div_le_one (by positivity)).mpr
    have h : (2:ℝ) ≤ M := by exact_mod_cast hM
    linarith))

variable {p depth d : ℕ} {q L : ℝ}

def rootRayIndex (i : Clock p) : Ray p depth :=
  ⟨⟨0,by omega⟩,(i,fun t => Fin.elim0 t)⟩

/-- The exact continuous position (X + (v/2) B_{v/2}) written directly
using the padded initial coefficient and the fixed actual force table. -/
def rootReadout (F : Frame p q L (Space d)) (g₁ g₂ v : ℝ)
    (z : Input p (depth+1) d) : Space d :=
  z.1.1 + (v/2) • comparisonZ g₁ g₂ z +
    ∑ i : Clock p, rootCoeff p v i • forceRay F g₁ g₂ (rootRayIndex i) z

theorem rootReadout_node (F : Frame p q L (Space d)) (g₁ g₂ : ℝ)
    (i : Clock p) (z : Input p (depth+1) d) :
    rootReadout F g₁ g₂ (Quadrature.node ((2^p)^2) i) z =
      centerRay F g₁ g₂ (rootRayIndex i) z := by
  simpa [rootReadout, centerRay, forceRay, rootRayIndex, rootRight, rootMatrix,
    Frame.physicalCenter, Frame.physicalForce, radius] using
    (F.rootSolve_eq z.1.1 (comparisonZ g₁ g₂ z) i).symm

theorem rootReadout_uniform (F : Frame p q L (Space d)) (hp : 1 ≤ p) (g₁ g₂ : ℝ) :
    ∃ K : NNReal, ∃ B ≥ (0:ℝ),
      (∀ v ∈ Icc (0:ℝ) 1, LipschitzWith K (rootReadout (depth:=depth) F g₁ g₂ v)) ∧
      (∀ v ∈ Icc (0:ℝ) 1, ‖rootReadout (depth:=depth) F g₁ g₂ v 0‖ ≤ B) := by
  let R := ArraySpace (actualCount p (depth+1)) d
  let V := Space d
  have hIn := (projection_lipschitz (E:=V×V) (R×R)).1
  have hX : LipschitzWith 1 (fun z : Input p (depth+1) d => z.1.1) := by
    simpa only [one_mul, Function.comp_def] using (projection_lipschitz (E:=V) V).1.comp hIn
  obtain ⟨kZ,hZ⟩ := comparisonZ_lipschitz (p:=p) (H:=depth+1) (d:=d) g₁ g₂
  obtain ⟨kT,B,hB,hChart,hOrig⟩ := finiteRayChart_uniform (depth:=depth) F g₁ g₂
  let f := fun i : Clock p => forceRay (depth:=depth) F g₁ g₂ (rootRayIndex i)
  have hRead := (projection_lipschitz (E:=V) V).2.comp
    (projection_lipschitz (E:=V×V) (V×V)).2
  have hf (i : Clock p) : LipschitzWith kT (f i) := by
    simpa [f,finiteRayChart, Function.comp_def] using (hRead.comp (hChart (rootRayIndex i)))
  have hF0 (i : Clock p) : ‖f i 0‖ ≤ B := by
    have hNorm : ‖f i 0‖ ≤ ‖finiteRayChart (depth:=depth) F g₁ g₂ (rootRayIndex i) 0‖ := by
      simp [finiteRayChart, f]
    exact hNorm.trans (hOrig (rootRayIndex i))
  let coeff := fun (s : Set.Icc (0:ℝ) 1) (i : Clock p) => rootCoeff p s i
  have hCoeff (s : Set.Icc (0:ℝ) 1) (i : Clock p) : |coeff s i| ≤ ((1:NNReal):ℝ) := by
    simpa using rootCoeff_continuous_bound hp s.2 i
  refine ⟨1+kZ+((Fintype.card (Clock p) : NNReal)*1*kT),
    (Fintype.card (Clock p):ℝ)*1*B, by positivity,?_,?_⟩
  · intro v hv
    have hvb : ‖v/2‖₊ ≤ (1:NNReal) := by
      change ‖v/2‖ ≤ (1:ℝ)
      rw [Real.norm_of_nonneg (by linarith [hv.1])]
      linarith [hv.2]
    have hk : ‖v/2‖₊ * kZ ≤ kZ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hvb (show 0 ≤ kZ from bot_le)
    have hV := (smul_lipschitz hZ (v/2)).weaken hk
    exact (hX.add hV).add (weighted_chart_lipschitz f coeff hf hCoeff ⟨v,hv⟩)
  · intro v hv
    have hZ0 : comparisonZ (p:=p) (H:=depth+1) (d:=d) g₁ g₂ 0 = 0 := by
      simp [comparisonZ,replaceProjection_split]
    simpa [rootReadout,hZ0, f,coeff] using
      weighted_chart_origin f coeff hB (by norm_num : 0 ≤ (1:ℝ)) hF0
        (fun u i => by simpa using hCoeff u i) ⟨v,hv⟩

theorem rootReadout_fixed_law_envelope (F : Frame p q L (Space d)) (hp : 1 ≤ p)
    (ξ g₁ g₂ : ℝ) (history : ℕ → ℝ × ℝ) (j : ℕ)
    (D : (Set.Icc (0:ℝ) 1) → Input p (depth+1) d → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (n : ℕ)
    (hD : ∀ v z, ‖D v z‖ ≤ C*(1+‖rootReadout F g₁ g₂ v z‖)^n) :
    ∃ dom, Integrable dom ((phaseLaw F depth ξ history j).prod (baseLaw p (depth+1) d)) ∧
      ∀ z v, ‖D v z‖ ≤ dom z := by
  obtain ⟨K,B,hB,hLip,h0⟩ := rootReadout_uniform (depth:=depth) F hp g₁ g₂
  exact scheduled_finite_array_pullback_envelope F depth ξ history j
    (fun v : Set.Icc (0:ℝ) 1 => rootReadout F g₁ g₂ (v:ℝ)) D (by positivity) hC n
    (uniform_linear_growth_of_lipschitz _ hB (fun v => hLip v v.2) (fun v => h0 v v.2)) hD

end
end ColdStartV13.VisitContinuousReadoutGrowth
