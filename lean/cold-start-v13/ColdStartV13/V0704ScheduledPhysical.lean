import ColdStartV13.V0704ConditionedFibre
import ColdStartV13.V0704ProjectedPhase
import ColdStartV13.V0704CanonicalPhysical
import ColdStartV13.V0704PhysicalFibreLaw

/-! The fixed-scalar-length transition of the real arithmetic program and the
frozen scheduled phase transition, including both fresh independent Gaussian
output slots. No alternate definition of the executable is used in the bound. -/
namespace ColdStartV13.V0704ScheduledPhysical
open MeasureTheory ProbabilityTheory WithLp
open ClockScheduledHstarPrice VisitController VisitArrayConditioning VisitRankOneGaussian
open VisitDriverTape VisitPhysicalFibreReadout VisitProjectionCache VisitScheduledDriver
open VisitOuterArithmetic VisitCacheController ComparisonPhysicalDraws ComparisonTableTree
open VisitGaussianSupply
open VisitGaussianV0704Step09Chronology (A rootDraw)
open VisitGaussianV0704Step14CoupledImpulse (executable CArray)
open VisitGaussianV0704Step70LiteralLeafPrice (grad grad_lip)
open V0704PhaseArithmetic (phaseRead)
open TVTransfer
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

private theorem executable_fibre (C : Data d) (g : Vec d→Vec d) (X P : E) (t : ℕ)
    (u v : ℝ) (w : Realization d) :
    let s := sampleLength (1/16) u v
    executable C g X P (s/2) t u v w =
      fixedImpulse (p:=C.p) C.q C.L (C.k/2-1) g t (X,P) (s,w) := by
  intro s
  exact (VisitGaussianV0704Step14CoupledImpulse.executable_eq C g X P (s/2) t u v w).trans
    (V0704ConditionedFibre.actual C g X P t u v w)

theorem actual :
    ∃ A₀ : ℕ,∀ {d : ℕ} (C : Data d), A₀≤C.A → (∀ y,C.U 0≤C.U y) →
    ∀ (X P : Space d) (t : ℕ) (u v : ℝ),
      let s := sampleLength (1/16) u v
      let ξ := Precision.ξ C.A C.k C.κ
      let n := C.k/2-1
      eventTV (blockKernel (fixedRead (p:=C.p) C.q C.L ξ n (grad C) t (X,P)) s)
        (phaseRead X (s/2) ξ ((ScheduledComparisonLaw.baseLaw C.p (n+1) d).map
          (fun z=>frozenImpulse C.frame n u v ((X,P),z))))≤
          (Precision.ε₀ C.A C.k)^2*(1+‖X‖+‖P‖) := by
  obtain ⟨A₀,HB⟩ := V0704CanonicalPhysical.fixed_input
  refine ⟨A₀,?_⟩
  intro d C hA hmode X P t u v s ξ n
  have hg : Measurable (grad C) := V0704NativeCacheRead.vectorMeasurable (grad_lip C)
  have hξ : 0<ξ := by
    change 0<(1/32:ℝ)*Real.sqrt (Precision.m C.A C.k C.κ)
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (Precision.m_pos (by have := C.k16;omega)
      (zero_le_one.trans C.hk)))
  have hstep := HB C hA hmode X P t u v
  have hb : (1/2)*sampleLength (1/16) u v=s/2 := by dsimp only [s];ring
  rw [hb] at hstep
  let f := fun w=>fixedImpulse (p:=C.p) C.q C.L n (grad C) t (X,P) (s,w)
  have he : executable C (grad C) X P (s/2) t u v=f := funext (executable_fibre C (grad C) X P t u v)
  have hRaw : blockKernel (fixedRead (p:=C.p) C.q C.L ξ n (grad C) t (X,P)) s=
      V0704PhysicalPrice.tapeRead (baseMeasure d) f X (s/2) ξ :=
    V0704PhysicalFibreLaw.actual C.q C.L ξ hξ n hg t (X,P) s
  have hh : n+1=C.k/2 := by have := C.k16;dsimp only [n];omega
  have hLaw := V0704ProjectedPhase.recondition C.frame n (C.k/2) hh X P u v
  dsimp only at hLaw
  rw [hb] at hLaw
  rw [hRaw,←he,←hLaw]
  exact hstep

end
end ColdStartV13.V0704ScheduledPhysical
#print axioms ColdStartV13.V0704ScheduledPhysical.actual
