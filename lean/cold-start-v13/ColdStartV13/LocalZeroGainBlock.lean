import ColdStartV13.ComparisonTableBounds


/-! The zero-gain clock of a source local block, using the same padded tensor
forces as the comparison descendants. Each component is a readout of the
one already solved table, not a fresh implicit equation. -/
open private ColdStartV13.VisitCoefficients.prim ColdStartV13.VisitCoefficients.ones from ColdStartV13.VisitCoefficients

namespace ColdStartV13.LocalZeroGainBlock
open Set Finset
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitCoefficients ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonImpulseGrowth
open ColdStartV13.ImplicitRowMap
open scoped NNReal ContDiff BigOperators

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : ℕ} {q L r : ℝ}

def zeroRowW (p : ℕ) (q L r u : ℝ) : Cube p → ℝ :=
  r • (dRow p (q^2) u 1 (1/2) - dRow p (q^2) 0 1 (1/2)) -
    ((1/2)/((q^2)^2/L):ℝ) • zdRow p (q^2) u

def zeroRowG (p : ℕ) (u : ℝ) : Cube p → ℝ := (1/2:ℝ) • gRow p u

theorem zeroRowW_eq (p : ℕ) (q L r u : ℝ) :
    zeroRowW p q L r u = thetaW p r (1/2) (q^2) L u 0 (1/2) := by
  have h0 : dRow p (q^2) u 0 (1/2) = 0 := by
    ext j
    simp [dRow, tensor, integ, readRow, datumWeight, moments]
  rw [zeroRowW,thetaW,h0,sub_zero]

theorem zeroRowG_eq (p : ℕ) (q L r u : ℝ) :
    zeroRowG p u = thetaG p r (1/2) (q^2) L u (1/2) := by
  simp [zeroRowG, thetaG, zRow]

/-- The force tensor from the actual implicit centre table of this node. -/
def actualForce (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1) (z : E×(E×E))
    (j : Cube p) : E :=
  F.force (r*scale p (q^2) L j) (F.localSolve r hr hr1 z.1 z.2.1 z.2.2 j)

/-- The negative drift readout; subtracting it from the incoming W,G
makes the near-identity formula literal. -/
def correction (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1) (u : ℝ) (z : E×(E×E)) : E×E :=
  (-(∑ j, zeroRowW p q L r u j • actualForce F hr hr1 z j),
   -(∑ j, zeroRowG p u j • actualForce F hr hr1 z j))

def phi0 (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1) (u : ℝ) (z : E×(E×E)) : E×E :=
  z.2-correction F hr hr1 u z

theorem phi0_eq (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1) (u : ℝ) (z : E×(E×E)) :
    phi0 F hr hr1 u z =
      (z.2.1+(∑ j, zeroRowW p q L r u j • actualForce F hr hr1 z j),
       z.2.2+(∑ j, zeroRowG p u j • actualForce F hr hr1 z j)) := by
  apply Prod.ext <;> exact sub_neg_eq_add _ _

theorem phi0_zero (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1) (z : E×(E×E)) :
    phi0 F hr hr1 0 z = z.2 := by
  have hz (m : ℕ) : integ m ColdStartV13.VisitCoefficients.ones 0 = 0 := by
    ext j
    simp [integ,readRow,datumWeight,moments]
  have hW : zeroRowW p q L r 0 = 0 := by
    ext j
    simp [zeroRowW, zdRow, ColdStartV13.VisitCoefficients.prim, hz, tensor]
  have hG : zeroRowG p 0 = 0 := by
    ext j
    simp [zeroRowG, gRow, ColdStartV13.VisitCoefficients.prim, hz, tensor]
  rw [phi0_eq,hW,hG]
  simp

theorem actualForce_contDiff (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1) {n : ℕ∞ω}
    (hF : ∀ t : ℝ, 0<t → t≤1 → ContDiff ℝ n (F.force t)) (hn : n≠0)
    (i : Cube p) : ContDiff ℝ n (fun z : E×(E×E) => actualForce F hr hr1 z i) := by
  have hRight : ContDiff ℝ n (fun z : E×(E×E) => localRight p q L r z.1 z.2.1 z.2.2) := by
    apply contDiff_pi.mpr
    intro i
    exact (contDiff_fst.add ((contDiff_fst.comp contDiff_snd).const_smul _)).add
      ((contDiff_snd.comp contDiff_snd).const_smul _)
  have hFS (j : Cube p) : ContDiff ℝ n (F.force (r*scale p (q^2) L j)) := by
    have hs := scale_bounds (p:=p) (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor j
    exact hF _ (mul_pos hr hs.1) ((mul_le_of_le_one_right hr.le hs.2).trans hr1)
  have hS := solve_contDiff (localMatrix p q L r) (fun j => F.force (r*scale p (q^2) L j))
    (F.local_force_lip hr hr1) hFS hn (F.local_row r hr hr1) F.local_contract
  exact (hFS i).comp (((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Cube p => E) i).contDiff).comp
    (hS.comp hRight))

theorem correction_contDiff (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1) (u : ℝ) {n : ℕ∞ω}
    (hF : ∀ t : ℝ, 0<t → t≤1 → ContDiff ℝ n (F.force t)) (hn : n≠0) :
    ContDiff ℝ n (correction F hr hr1 u) := by
  refine (ContDiff.neg (ContDiff.sum fun j _ => ?_)).prodMk
    (ContDiff.neg (ContDiff.sum fun j _ => ?_))
  · exact (actualForce_contDiff F hr hr1 hF hn j).const_smul _
  · exact (actualForce_contDiff F hr hr1 hF hn j).const_smul _

theorem actualForce_lipschitz (F : Frame p q L E) (hr : 0<r) (hr1 : r≤1) (i : Cube p) :
    let k := F.lip*((1-F.lip*F.localBound)⁻¹*3)
    LipschitzWith k (fun z : E×(E×E) => actualForce F hr hr1 z i) := by
  intro k
  have hp := ColdStartV13.ComparisonMomentStep.projection_lipschitz (E:=E) E
  have hW : LipschitzWith 1 (fun z : E×(E×E) => z.2.1) :=
    by simpa only [Function.comp_def, one_mul] using hp.1.comp (ColdStartV13.ComparisonMomentStep.projection_lipschitz (E×E)).2
  have hG : LipschitzWith 1 (fun z : E×(E×E) => z.2.2) :=
    by simpa only [Function.comp_def, one_mul] using hp.2.comp (ColdStartV13.ComparisonMomentStep.projection_lipschitz (E×E)).2
  have hX : LipschitzWith 1 (Prod.fst : E×(E×E)→E) := (ColdStartV13.ComparisonMomentStep.projection_lipschitz (E×E)).1
  have hRight : LipschitzWith 3 (fun z : E×(E×E) => localRight p q L r z.1 z.2.1 z.2.2) := by
    apply pi_lipschitz
    intro j
    have hd := geometry (p:=p) (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor j
    have hT : ‖r*tAt p (q^2) j‖₊ ≤ 1 := by
      change ‖r*tAt p (q^2) j‖ ≤ (1:ℝ)
      rw [Real.norm_of_nonneg (mul_nonneg hr.le hd.time_lo)]
      exact (mul_le_of_le_one_left hd.time_lo hr1).trans (hd.time_hi.trans (endpoint_le_one _))
    have hA : ‖r*θAt p (q^2) L j‖₊ ≤ 1 := by
      change ‖r*θAt p (q^2) L j‖ ≤ (1:ℝ)
      rw [norm_mul,Real.norm_of_nonneg hr.le,Real.norm_eq_abs]
      apply (mul_le_of_le_one_left (abs_nonneg _) hr1).trans (hd.angle.trans ?_)
      rw [div_le_one (show 0<L by linarith [F.L_floor])]
      have hs : (q^2)^2 ≤ 1/4 := by nlinarith [F.q_ceil,sq_nonneg q]
      linarith [F.L_floor]
    refine ((hX.add (ColdStartV13.ComparisonMomentStep.smul_lipschitz hW _)).add (ColdStartV13.ComparisonMomentStep.smul_lipschitz hG _)).weaken ?_
    calc
      _ ≤ (1:NNReal)+1*1+1*1 := by gcongr
      _ = _ := by norm_num
  have hS := (solve_lipschitz (localMatrix p q L r) (fun j => F.force (r*scale p (q^2) L j))
    (F.local_force_lip hr hr1) (F.local_row r hr hr1) F.local_contract).comp hRight
  change LipschitzWith k (F.force (r*scale p (q^2) L i) ∘
    (fun v => v i) ∘ (fun z : E×(E×E) => F.localSolve r hr hr1 z.1 z.2.1 z.2.2))
  simpa only [k,one_mul, localSolve, Function.comp_def] using (F.local_force_lip hr hr1 i).comp ((pi_eval_lipschitz i).comp hS)

end
end ColdStartV13.LocalZeroGainBlock
