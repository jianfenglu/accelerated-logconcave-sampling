import ColdStartV13.VisitImpulseSkewPhysicalRead
import ColdStartV13.VisitCoefficientLocalBareReadback
import ColdStartV13.VisitCoefficientWeightedTable
/-! Price the original output-side adjoint g Df* z in the continuous
clock output row of the same physical Hessian table. -/
namespace ColdStartV13.VisitImpulseLocalOutputTableBill
open Set MeasureTheory ProbabilityTheory Real Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientNativeChartData
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientJointFramePrice
open ColdStartV13.VisitCoefficientSourceAddresses ColdStartV13.VisitCoefficientWeightedTable
open ColdStartV13.VisitTerminalSourceTable ColdStartV13.VisitCoefficientLocalBareReadback
open ColdStartV13.VisitCoefficientLocalBareDirection ColdStartV13.VisitCoefficientQuietDirections
open ColdStartV13.VisitImpulseLocalLeadingClock ColdStartV13.VisitImpulseSkewPhysicalRead
open ColdStartV13.VisitLocalOutputTableEnergy ColdStartV13.VisitLocalAugmentedClockRows
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution
open ColdStartV13.ForceMixing
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)

theorem actual (C:Data d) {t:ℝ} (ht:t∈Set.Icc (0:ℝ) (1/2)) (u:C.ClockChoice)
    (μ:Measure E) (x:E) (i:Root C.p) (a:Prefix C.p C.H)
    (ζ:Reduction C.p C.H) {s p:ℝ} (hs:s∈Set.Icc (0:ℝ) (1/16)) (hp:10≤p):
    let l:=List.ofFn a.2
    let r:=radius C.q i.val l
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j:=nodeSlot C i a
    let β:=gain p
    let e:=full β (retained C.p C.H ζ s)
    let law:=(sourceRetainedJoint μ (axis β e) β).fst
    let xₐ:=center C.frame x i.val l
    let W:=fun y=>marksCLM d (chart C.frame r x i.val l j y)
    let Z:=fun y=>z μ β (normalizedRead β e y)
    let g:=s*reduced C.p C.H ζ j
    let D:=fun y=>g • (fderiv ℝ (out C r (xₐ y))
      (clockRow C hr.1 hr.2 (xₐ y) false (u i a) (WithLp.ofLp (W y)))).adjoint (Z y)
    (∫⁻y,ENNReal.ofReal (‖D y‖^2) ∂law)≤
      ENNReal.ofReal C.a*rowCost C t u μ x ζ s p (output C i a):=by
  intro l r hr j β e law xₐ W Z g D
  let n:=output C i a
  let Vb:=fun y k=>column μ β (normalizedRead β e y) k
  let G:=fun y=>row C t u x n y (Z y)
  have H(y:ArraySpace (Total C.p C.H+1) d):‖D y‖^2≤(g^2*(C.a*r^2))*G y:=by
    obtain ⟨_,hRead⟩:=local_readbacks C t u i a x y (Z y)
    have hB:=output_square C hr.1 hr.2 (xₐ y)
      (clockRow C hr.1 hr.2 (xₐ y) false (u i a) (WithLp.ofLp (W y))) (Z y)
    change ‖(fderiv ℝ (out C r (xₐ y))
      (clockRow C hr.1 hr.2 (xₐ y) false (u i a) (WithLp.ofLp (W y)))).adjoint (Z y)‖^2≤
        C.a*r^2*outputEnergy (gibbs (scaledPotential C.U C.a)) C.frame hr.1 hr.2
          (xₐ y) (u i a) (W y) (Z y) at hB
    rw [show outputEnergy (gibbs (scaledPotential C.U C.a)) C.frame hr.1 hr.2
          (xₐ y) (u i a) (W y) (Z y)=G y from hRead] at hB
    change ‖g • _‖^2≤_
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left hB (sq_nonneg _)
  have hgsq:g^2≤1:=by
    have hg₀:g=localDirection ζ j s (active j):=by
      simp [g,localDirection,retained,active_read]
    rw [hg₀]
    apply (Finset.single_le_sum (f:=fun k=>(localDirection ζ j s k)^2) (s:=univ)
      (fun _ _=>sq_nonneg _) (mem_univ (active j))).trans
    have hOne:s≤(1:ℝ):=hs.2.trans (by norm_num)
    exact (direction_mass C.p1 ζ j s).trans
      ((pow_le_pow_left₀ hs.1 hOne 2).trans_eq (one_pow _))
  have hr₂:r^2≤1:=(pow_le_pow_left₀ hr.1.le hr.2 2).trans_eq (one_pow _)
  have hcoef:g^2*(C.a*r^2)≤C.a:=
    (mul_le_of_le_one_left (mul_nonneg C.pars.1.le (sq_nonneg _)) hgsq).trans
      (mul_le_of_le_one_right C.pars.1.le hr₂)
  calc
    _ ≤ ∫⁻y,ENNReal.ofReal (C.a*G y) ∂law:=by
      apply lintegral_mono
      intro y
      apply ENNReal.ofReal_le_ofReal
      exact (H y).trans (mul_le_mul_of_nonneg_right hcoef (VisitCoefficientRetainedRows.nonneg C ht u x n y _))
    _ = ENNReal.ofReal C.a*(∫⁻y,ENNReal.ofReal (G y) ∂law):=by
      simp_rw [ENNReal.ofReal_mul C.pars.1.le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _:=by
      apply mul_le_mul_right
      refine (lintegral_mono (g:=fun y=>∑k,ENNReal.ofReal (row C t u x n y (Vb y k))) ?_).trans
        (native_cost C t u μ x ζ hs hp n).le
      intro y
      change ENNReal.ofReal (G y) ≤ ∑k:Option (Fin (Module.finrank ℝ E)),ENNReal.ofReal (row C t u x n y (Vb y k))
      rw [Fintype.sum_option]
      change ENNReal.ofReal (G y) ≤ ENNReal.ofReal (G y)+_
      exact le_add_of_nonneg_right zero_le
end
end ColdStartV13.VisitImpulseLocalOutputTableBill
#print axioms ColdStartV13.VisitImpulseLocalOutputTableBill.actual

