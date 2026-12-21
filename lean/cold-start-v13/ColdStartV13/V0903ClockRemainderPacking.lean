import ColdStartV13.V0903ClockRemainderSpare
import ColdStartV13.VisitTerminalBPPaddedMomentum

/-! Transport from the real retained bank to the physical row space adds
only the zero perturbation on the independent last Gaussian, exactly
preserving both conditional norms and the tested physical reads. -/
namespace ColdStartV13.V0903ClockRemainderPacking
open MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.VisitTerminalPaddedFrame (C)
open ColdStartV13.VisitTerminalComplementLift (vec)
open ColdStartV13.VisitTerminalBPPaddedMomentum (pack)
open ColdStartV13.VisitTerminalProjectedLaw (cost)
open ColdStartV13.V0903ClockRemainderSpare (read)
noncomputable section
variable {d n:ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (n+1) d
local notation "W" => vec (Option (Fin (n+1))×Fin d)

def pad:A→L[ℝ]W:=
  (pack n d).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ A X).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ A X))

theorem norm_pad (x:A):‖pad x‖=‖x‖:=by
  change ‖(pack n d) (toLp 2 (x,(0:X)))‖=_
  rw [(pack n d).norm_map]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp

theorem read_pad (r:C n)(x:A):
    read r (pad x)=(ColdStartV13.VisitArrayConditioning.lift (fun i=>r (some i))).adjoint x:=by
  apply ext_inner_right ℝ
  intro q
  change inner ℝ ((ColdStartV13.VisitTerminalComplementLift.lift r).adjoint (pad x)) q=_
  rw [adjoint_inner_left,adjoint_inner_left]
  simp only [PiLp.inner_apply,Fintype.sum_prod_type,Fintype.sum_option]
  change (∑j:Fin d,inner ℝ (0:ℝ) (r none*q j))+
    (∑i:Fin (n+1),∑j:Fin d,inner ℝ (x (i,j)) (r (some i)*q j))=_
  simp only [inner_zero_left,Finset.sum_const_zero,zero_add]
  rfl

theorem cost_pad {Ω B:Type*}[MeasurableSpace Ω][mB:MeasurableSpace B]
    (μ:Measure Ω)[IsFiniteMeasure μ](O:Ω→B)(f:Ω→A)(hf:Integrable f μ):
    cost μ O (pad ∘ f)=cost μ O f:=by
  have e:pad ∘ μ[f|mB.comap O]=ᵐ[μ] μ[pad ∘ f|mB.comap O]:=pad.comp_condExp_comm hf
  apply integral_congr_ae
  filter_upwards [e] with z hz
  change ‖μ[pad ∘ f|mB.comap O] z‖^2=‖μ[f|mB.comap O] z‖^2
  rw [←hz];exact congrArg (fun w:ℝ=>w^2) (norm_pad _)

end
end ColdStartV13.V0903ClockRemainderPacking
#assert_standard_axioms ColdStartV13.V0903ClockRemainderPacking.cost_pad
