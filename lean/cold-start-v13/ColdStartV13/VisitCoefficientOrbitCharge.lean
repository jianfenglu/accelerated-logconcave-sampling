import ColdStartV13.VisitCoefficientCanonicalSkew
import ColdStartV13.VisitCoefficientRetainedRows
import ColdStartV13.VisitCoefficientFreshAxisPrice
/-! At a fixed history and precision, the original integrated ideal scalar
axis cost is controlled by exactly the scheduled prefix address. The scalar
ODE, its momentum inverse, the fresh W and the material row are the same. -/
namespace ColdStartV13.VisitCoefficientOrbitCharge
open Finset Set MeasureTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitCoefficientSourceAddresses ColdStartV13.VisitCoefficientQuietDirections
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientCanonicalSkew
open ColdStartV13.VisitCoefficientConcreteMatrices ColdStartV13.VisitCoefficientFreshAxisPrice
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientJointFramePrice ColdStartV13.VisitCoefficientBlockExtraction
open ColdStartV13.ClockPhysicalAxisIntegralPrice ColdStartV13.VisitTerminalSourceTable
open ColdStartV13.ClockActualAxisWeightedWitness ColdStartV13.VisitCoefficientNativeSpeeds
open ColdStartV13.VisitShift ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "N" => Fin (Module.finrank ℝ X)

theorem fixed (C : Data d) (t : ℝ) (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (θ : Icc (0:ℝ) 1)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let S := flow C hr.1 hr.2
    let j := nodeSlot C i a
    let T := chart C.frame r x i.val l j
    let β := gain p
    let e := full β (localRetained ζ j s θ)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let Vb := fun y k=>column μ β (normalizedRead β e y) k
    ENNReal.ofReal C.a*(∫⁻ y,∑ k : Option N,ENNReal.ofReal (axisRef C r S (T y) (Vb y k)) ∂law)≤
      4*rowCost C t u μ x (atReduction ζ j θ) s p (prefixAddr C i a) := by
  intro l r hr S j T β e law Vb
  let g := endpoint (C.q^2)
  have hβ₀ : 0<β := Real.sqrt_pos.mpr (by apply div_pos <;> linarith)
  have hβ : β^2=p/(1+p) := Real.sq_sqrt (by apply div_nonneg <;> linarith)
  have hβ1 : β^2<1 := by rw [hβ];apply (div_lt_one₀ (by linarith)).mpr;linarith
  have hmin : 1/2≤β^2 := by rw [hβ];apply (le_div_iff₀ (by linarith)).mpr;linarith
  have he := (local_vectors (d:=d) C.p1 ζ j hs θ.property hmin).1
  have hsmall : C.a*r^2≤1 := (mul_le_of_le_one_right C.pars.1.le (pow_le_one₀ hr.1.le hr.2)).trans C.pars.2.1
  have hg0 : 0<g := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (gain_range C).1
  have ha := skew_axis μ hβ₀ hβ1 ζ j s θ he C.frame x i.val l (slot_at C i a)
    C.hk C.pars.1 hr.1 hr.2 hsmall C.hU C.hsc C.hlip C.x₀ C.hmode hg0 (gain_range C).2 S (genuine C hr.1 hr.2)
  let c := center (H:=C.H) C.frame x i.val l
  let W := readBlock (d:=d) (noise j).castSucc
  have hstate (y : ArraySpace (Total C.p C.H+1) d) : r • projectBlock none (T y)=c y ∧ projectBlock (some false) (T y)=W y := by
    obtain ⟨hz,hW,_⟩ := VisitCoefficientNativeChartData.state C.frame r x i.val l j y
    exact ⟨by rw [hz,smul_smul,mul_inv_cancel₀ hr.1.ne',one_smul],hW⟩
  let E := ∫⁻ y,∑ k : Option N,ENNReal.ofReal (axisRef C r S (T y) (Vb y k)) ∂law
  let R := rowCost C t u μ x (atReduction ζ j θ) s p (prefixAddr C i a)
  have hrow : (∫⁻ y,∑ k : Option N,ENNReal.ofReal (smoothHessian (gibbs (scaledPotential C.U C.a)) r (c y)
      (Vb y k) (Vb y k)) ∂law)=R := by
    have hd := native_cost C t u μ x (atReduction ζ j θ) hs hp (prefixAddr C i a)
    simp only [←local_is_reduction ζ j θ s,prefix_row] at hd
    exact hd
  have hbase : ENNReal.ofReal (C.a*g)*E≤2*R := by
    refine le_trans (le_of_eq ?_) (ha.trans_eq (congrArg (fun b : ℝ≥0∞=>2*b) hrow))
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr;intro y
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro k _
    rw [integrated_actual_axis_eq C.pars.1,ENNReal.ofReal_mul (mul_nonneg C.pars.1.le hg0.le)]
    rw [axisRef,(hstate y).1,(hstate y).2]
  have hmult : ENNReal.ofReal C.a≤2*ENNReal.ofReal (C.a*g) := by
    rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by have := mul_le_mul_of_nonneg_left (gain_range C).1 C.pars.1.le; nlinarith)
  calc
    ENNReal.ofReal C.a*E ≤ (2*ENNReal.ofReal (C.a*g))*E := mul_le_mul_left hmult _
    _ = 2*(ENNReal.ofReal (C.a*g)*E) := by ring
    _ ≤ 2*(2*R) := mul_le_mul_right hbase _
    _ = 4*R := by ring
end
end ColdStartV13.VisitCoefficientOrbitCharge
#print axioms ColdStartV13.VisitCoefficientOrbitCharge.fixed
