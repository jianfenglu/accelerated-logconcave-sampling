import ColdStartV13.VisitImpulseLocalInputSquareLaw
import ColdStartV13.VisitCoefficientWeightedTable
/-! Price the original input-side g² Q V_G by the already selected
prefix Hessian entry of the exact manuscript table. -/
namespace ColdStartV13.VisitImpulseLocalInputTableBill
open Set MeasureTheory ProbabilityTheory Real Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientJointFramePrice
open ColdStartV13.VisitCoefficientSourceAddresses ColdStartV13.VisitCoefficientWeightedTable
open ColdStartV13.VisitTerminalSourceTable ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution
open ColdStartV13.ForceMixing
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)

theorem row_le_bill (C:Data d) (t:ℝ) (u:C.ClockChoice) (μ:Measure E) (x:E)
    (ζ:Reduction C.p C.H) (s p:ℝ) (n:Discrete C.p C.H):
    rowCost C t u μ x ζ s p (some n)≤billRows C t u μ x ζ s p:=by
  have hh:rowCost C t u μ x ζ s p (some n)≤∑ j:Discrete C.p C.H,rowCost C t u μ x ζ s p (some j):=
    Finset.single_le_sum (f:=fun j:Discrete C.p C.H=>rowCost C t u μ x ζ s p (some j))
      (fun _ _=>zero_le) (Finset.mem_univ n)
  exact hh.trans (le_add_of_nonneg_right zero_le)

theorem prefix_columns (C:Data d) {t:ℝ} (ht:t∈Set.Icc (0:ℝ) (1/2)) (u:C.ClockChoice)
    (μ:Measure E) (x:E) (i:Root C.p) (a:Prefix C.p C.H) (ζ:Reduction C.p C.H) {s p:ℝ}
    (hs:s∈Set.Icc (0:ℝ) (1/16)) (hp:10≤p):
    let l:=List.ofFn a.2
    let r:=radius C.q i.val l
    let β:=gain p
    let e:=full β (retained C.p C.H ζ s)
    let law:=(sourceRetainedJoint μ (axis β e) β).fst
    let xₐ:=center C.frame x i.val l
    let S:=fun y=>Q μ β (normalizedRead β e y)
    let M:=gibbs (scaledPotential C.U C.a)
    let b:=stdOrthonormalBasis ℝ E
    (∫⁻ y,ENNReal.ofReal (∑k,smoothHessian M r (xₐ y) (S y (b k)) (S y (b k))) ∂law)≤
      rowCost C t u μ x ζ s p (prefixAddr C i a):=by
  intro l r β e law xₐ S M b
  let j:=prefixAddr C i a
  let R:=fun y (k:Option (Fin (Module.finrank ℝ E)))=>
    row C t u x j y (column μ β (normalizedRead β e y) k)
  calc
    _≤∫⁻y,∑k,ENNReal.ofReal (R y k) ∂law:=by
      apply lintegral_mono
      intro y
      have hr(k:Fin (Module.finrank ℝ E)):smoothHessian M r (xₐ y) (S y (b k)) (S y (b k))=R y (some k):=
        (prefix_row C t u i a x y (S y (b k))).symm
      simp_rw [hr]
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _=>VisitCoefficientRetainedRows.nonneg C ht u x j y _),Fintype.sum_option]
      exact le_add_of_nonneg_left zero_le
    _ = _:=native_cost C t u μ x ζ hs hp j

theorem actual (C:Data d) {t:ℝ} (ht:t∈Set.Icc (0:ℝ) (1/2)) (u:C.ClockChoice)
    (μ:Measure E) [IsProbabilityMeasure μ] (x:E) (i:Root C.p) (a:Prefix C.p C.H)
    (ζ:Reduction C.p C.H) {s p:ℝ} (hs:s∈Set.Icc (0:ℝ) (1/16)) (hp:10≤p):
    let l:=List.ofFn a.2
    let _r:=radius C.q i.val l
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j:=nodeSlot C i a
    let β:=gain p
    let e:=full β (retained C.p C.H ζ s)
    let law:=(sourceRetainedJoint μ (axis β e) β).fst
    let xₐ:=center C.frame x i.val l
    let W:=readBlock (d:=d) (noise j).castSucc
    let S:=fun y=>Q μ β (normalizedRead β e y)
    let g:=s*reduced C.p C.H ζ j
    (∫⁻y,ENNReal.ofReal (‖g^2 • S y ((1/2:ℝ) • driftV C (xₐ y) hr.1 hr.2 (W y))‖^2) ∂law)≤
      ENNReal.ofReal C.a*rowCost C t u μ x ζ s p (prefixAddr C i a):=by
  intro l r hr j β e law xₐ W S g
  have he:localRetained ζ j s 1=retained C.p C.H ζ s:=by
    funext k
    simp [localRetained]
  have hI:=VisitImpulseLocalInputSquareLaw.actual C μ x i a ζ hs hp
  change (∫⁻y,ENNReal.ofReal (‖g^2 • Q μ β (normalizedRead β (full β (localRetained ζ j s 1)) y)
      ((1/2:ℝ) • driftV C (xₐ y) hr.1 hr.2 (W y))‖^2) ∂
        (sourceRetainedJoint μ (axis β (full β (localRetained ζ j s 1))) β).fst)≤_ at hI
  rw [he] at hI
  refine hI.trans ?_
  have hg:g^2≤1:=by
    have hg₀:g=localDirection ζ j s (active j):=by
      simp [g,localDirection,retained,active_read]
    rw [hg₀]
    apply (Finset.single_le_sum (f:=fun k=>(localDirection ζ j s k)^2) (s:=univ)
      (fun _ _=>sq_nonneg _) (mem_univ (active j))).trans
    have hOne:s≤(1:ℝ):=hs.2.trans (by norm_num)
    exact (direction_mass C.p1 ζ j s).trans ((pow_le_pow_left₀ hs.1 hOne 2).trans_eq (one_pow _))
  have hg₄:g^4≤1:=by
    have h: (g^2)^2≤(1:ℝ)^2:=pow_le_pow_left₀ (sq_nonneg g) hg 2
    simpa only [←pow_mul,show 2*2=4 by decide,one_pow] using h
  have hR:r^2≤1:=by exact (pow_le_pow_left₀ hr.1.le hr.2 2).trans_eq (one_pow _)
  have hW:g^4/4≤1:=by linarith only [hg₄]
  have hcoef:(g^4/4)*(C.a*r^2)≤C.a:=
    (mul_le_of_le_one_left (mul_nonneg C.pars.1.le (sq_nonneg _)) hW).trans
      (mul_le_of_le_one_right C.pars.1.le hR)
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) (prefix_columns C ht u μ x i a ζ hs hp)
end
end ColdStartV13.VisitImpulseLocalInputTableBill
#print axioms ColdStartV13.VisitImpulseLocalInputTableBill.row_le_bill
#print axioms ColdStartV13.VisitImpulseLocalInputTableBill.prefix_columns
#print axioms ColdStartV13.VisitImpulseLocalInputTableBill.actual

