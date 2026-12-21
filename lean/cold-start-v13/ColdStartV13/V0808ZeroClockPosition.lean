import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808SharpPositionDensity
import ColdStartV13.VisitAmbientGainPDE
import ColdStartV13.VisitInitialPositionCotangent
import ColdStartV13.VisitRawFullDensity

/-! Exact position coordinate at the real native t=0: the spare
and every other standardized array coordinate cancel from the
position log-density ratio. The old Vβ remains the original read. -/
namespace ColdStartV13.V0808ZeroClockPosition
open MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace WithLp
open scoped Gradient RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitComplementDensity (stdDensity pairDensity stdDensity_pos)
open ColdStartV13.VisitInitialReferencePDE (rdens)
open ColdStartV13.VisitInitialPositionCotangent (posScore reference_position)
open ColdStartV13.FisherHeatPointwise
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => State d n
local notation "A" => ArraySpace n d

def positionRead (b : Fin n→ℝ) (y : S) : X×X := (y.1,(lift b).adjoint y.2)

def compact (k : Joint X→ℝ) (z : X×X) : ℝ :=
  pairDensity stdDensity z*k (WithLp.toLp 2 z)

theorem actual (P : Measure X) [IsProbabilityMeasure P] (J : X→L[ℝ]A)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z)
    (b : Fin n→ℝ) (y : S) (v : X) :
    posScore (raw k b) (rdens P J 0) y v =
      inner ℝ (V0808SharpPositionDensity.position (compact k) (fun x=>-logDensity P 1 x)
        (positionRead b y)) v := by
  let z : X×X := positionRead b y
  let a := compact k
  let V := fun x : X=>-logDensity P 1 x
  let Y := fun x : X=>(x,y.2)
  let Z := fun x : X=>(x,z.2)
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  have hY := hasFDerivAt_prodMk_left (𝕜:=ℝ) y.1 y.2
  have hZ := hasFDerivAt_prodMk_left (𝕜:=ℝ) z.1 z.2
  obtain ⟨_,ha,haP⟩ := VisitRawFullDensity.fixed_ambient_density
    (fun w : X×X=>k (WithLp.toLp 2 w)) (hk.comp T.contDiff) (fun w=>hkP _)
  have he : (fun x : X=>Real.log (raw k b (Y x))) =
      (fun x=>Real.log (a (Z x))+(Real.log (stdDensity y.2)-Real.log (stdDensity z.2))) := by
    funext x
    change Real.log (stdDensity x*stdDensity y.2*k (WithLp.toLp 2 (x,z.2))) =
      Real.log (stdDensity x*stdDensity z.2*k (WithLp.toLp 2 (x,z.2)))+
        (Real.log (stdDensity y.2)-Real.log (stdDensity z.2))
    rw [Real.log_mul (mul_pos (stdDensity_pos _) (stdDensity_pos _)).ne' (hkP _).ne',
      Real.log_mul (mul_pos (stdDensity_pos _) (stdDensity_pos _)).ne' (hkP _).ne',
      Real.log_mul (stdDensity_pos _).ne' (stdDensity_pos _).ne',
      Real.log_mul (stdDensity_pos _).ne' (stdDensity_pos _).ne']
    ring
  have hraw := raw_jets k hk hkP b
  have hd₁ := (((hraw.1.log (fun w=>(hraw.2 w).ne')).differentiable (by norm_num) y).hasFDerivAt.comp
    y.1 hY).fderiv
  have hd₂ := ((((ha.log (fun w=>(haP w).ne')).differentiable (by norm_num) z).hasFDerivAt.comp
    z.1 hZ).add_const (Real.log (stdDensity y.2)-Real.log (stdDensity z.2))).fderiv
  change fderiv ℝ (fun x=>Real.log (raw k b (Y x))) y.1 =
    (fderiv ℝ (Real.log ∘ raw k b) y).comp (inl ℝ X A) at hd₁
  change fderiv ℝ (fun x=>Real.log (a (Z x))+(Real.log (stdDensity y.2)-Real.log (stdDensity z.2))) y.1 =
    (fderiv ℝ (fun w=>Real.log (a w)) z).comp (inl ℝ X X) at hd₂
  rw [he,hd₂] at hd₁
  have hPos : fderiv ℝ (Real.log ∘ raw k b) y (v,0)=
      fderiv ℝ (fun w=>Real.log (a w)) z (v,0) :=
    (congrArg (fun D : X→L[ℝ]ℝ=>D v) hd₁).symm
  have hRef := reference_position P J 0 (by norm_num) y v
  change fderiv ℝ (Real.log ∘ rdens P J 0) y (v,0) =
    -(-(fderiv ℝ (logDensity P (1-(0:ℝ)^2)) (VisitInitialReferencePDE.center J 0 y) v)) at hRef
  simp only [zero_pow (by decide : (2:ℕ)≠0),sub_zero,VisitInitialReferencePDE.center,zero_smul,add_zero,neg_neg] at hRef
  unfold posScore
  rw [hPos,hRef]
  change _ = inner ℝ ((toDual ℝ X).symm ((fderiv ℝ (fun w=>Real.log (a w)) z).comp (inl ℝ X X))+
    gradient V z.1) v
  rw [inner_add_left,toDual_symm_apply,inner_gradient_left]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply]
  rw [show fderiv ℝ V z.1 = -fderiv ℝ (logDensity P 1) y.1 from
    (((logDensity_contDiff P (by norm_num : (0:ℝ)<1) 2).differentiable (by norm_num) y.1).hasFDerivAt.neg).fderiv]
  simp only [neg_apply,sub_eq_add_neg]

end
end ColdStartV13.V0808ZeroClockPosition

#assert_standard_axioms ColdStartV13.V0808ZeroClockPosition.actual
#print axioms ColdStartV13.V0808ZeroClockPosition.actual
