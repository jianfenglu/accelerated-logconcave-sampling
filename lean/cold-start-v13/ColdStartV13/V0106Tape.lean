import ColdStartV13.VisitDriverReadout
import ColdStartV13.StandardAxiomAudit

/-! Borel measurability of the actual single-tape scheduled output. We reuse
the exact physical replay and decoder from the readout proof; this standalone
result lets us map the output law through a different coordinate basis. -/
namespace ColdStartV13.V0106Tape
open ColdStartV13.VisitDriverReadout
open Real MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitDriverTape ColdStartV13.VisitGaussianSupply ColdStartV13.VisitScheduledDriver
open ColdStartV13.VisitModerateRunBudget ColdStartV13.VisitScheduleArithmetic
open ColdStartV13.VisitFullArithmeticCore ColdStartV13.VisitDecoderArithmeticCore
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitArithmetic
open ColdStartV13.VisitVectorArithmetic ColdStartV13.VisitController ColdStartV13.VisitRoutingArithmetic
open ColdStartV13.VisitProjectionCache ColdStartV13.VisitArrayConditioning
open ColdStartV13.Precision
open scoped ENNReal ProbabilityTheory
noncomputable section

set_option maxHeartbeats 30000
set_option maxRecDepth 350

variable {p d : ℕ}

set_option maxHeartbeats 500000 in
theorem scheduled_output_measurable (A : ℕ) (ε κ LU : ℝ) (xstar : Vec d) (raw : Vec d→Vec d) :
    let s := depthExponent A (size d ε)
    let K := 2^s
    let p := s*A
    let k := K/2-1
    let q' := q A K
    let L := bits A K s
    let θ := ξ A K κ
    let e := ε₀ A K
    let g := fun x => (normalizedOracleRun xstar (sqrt (a A K/LU)) raw x).value
    let T := implementedStep (p:=p) q' L θ k g
    let R := decoderMap (p:=p) q' L e k g
    1≤p →
    (∀ j, Measurable (T j)) → Measurable R →
    Measurable (fun ω : Realization d =>
      toLp 2 ((scheduledRun A ε κ LU xstar raw (source ω)).value.1)) := by
  intro s K p k q' L θ e g T R hp hT hR
  have hF : Measurable (fun z : Space d => toLp 2 xstar+sqrt (a A K/LU) • z) := by fun_prop
  have hPath (ω : Blocks d) :
      toLp 2 ((scheduledRun A ε κ LU xstar raw (source (mergeTape ω))).value.1) =
        toLp 2 xstar+sqrt (a A K/LU) •
          R (foldDriver seed T (steps A K s κ) ω,ω decoderBlock) := by
    rw [show foldDriver seed T (steps A K s κ) ω =
      phaseFromCoords ((runPhysicalList q' L θ k g
        (frames (k+1) (steps A K s κ) ((source (mergeTape ω)).step p))
        ((source (mergeTape ω)).firstX,(source (mergeTape ω)).firstP)).value.1) from fold_actual ..]
    have hh : k+1=K/2 := by
      have h1 : 2≤K := by
        have hs : 0<s := Nat.pos_of_ne_zero (by intro hs; simp [p,hs] at hp)
        exact (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤s by omega))
      dsimp [k]
      omega
    have hParams : (completeScheduleRun A d ε κ).value =
        (K,s,⟨q A K,a A K,e,bits A K s,θ,steps A K s κ⟩) :=
      completeScheduleRun_exact A d ε κ
    simp only [scheduledRun,Exec.thenDo,hParams]
    unfold runWithParameters
    dsimp only
    change toLp 2 ((moderateScaledRun q' L θ (a A K) LU e k raw
        (frames (K/2) (steps A K s κ) ((source (mergeTape ω)).step p))
        (source (mergeTape ω)).firstX (source (mergeTape ω)).firstP xstar
        (decoderFrame k ((source (mergeTape ω)).finish p))).value.1) = _
    rw [← hh]
    simp only [moderateScaledRun,Exec.thenDo,opDiv,opSqrt,moderateRun,loadVector_exact,Exec.pure,
      decoderCoreRun_exact hp,merge_finish,R,decoderMap,bareLeaf,phaseFromCoords]
    rfl
  have hR' := hR.comp ((foldDriver_measurable (seed_measurable d) hT (steps A K s κ)).prodMk
      (measurable_pi_apply decoderBlock))
  have hm : Measurable (fun ω : Realization d => toLp 2
      ((scheduledRun A ε κ LU xstar raw (source ω)).value.1)) := by
    let C : Realization d→Blocks d := fun ω _ => ω
    have hC : Measurable C := measurable_pi_iff.mpr (fun _ => measurable_id)
    have hEq : (fun ω : Realization d => toLp 2 ((scheduledRun A ε κ LU xstar raw
        (source ω)).value.1)) =
        (fun ω : Blocks d => toLp 2 xstar+sqrt (a A K/LU) •
          R (foldDriver seed T (steps A K s κ) ω,ω decoderBlock)) ∘ C := by
      funext ω
      exact hPath (C ω)
    rw [hEq]
    exact (hF.comp hR').comp hC
  exact hm

/-- Positive schedule depth for the same arithmetic schedule used by the driver. -/
theorem scheduled_depth_pos (A : ℕ) (hA : 3 ≤ A) (d : ℕ) (ε : ℝ) :
    1 ≤ depthExponent A (size d ε) * A := by
  let s := depthExponent A (size d ε)
  have hK : A^2 ≤ 2^s := (selected_fit A (size d ε)).1
  have hs : 0 < s := by
    by_contra! h
    have hz : s = 0 := by omega
    rw [hz, pow_zero] at hK
    nlinarith
  exact Nat.mul_pos hs (by omega)


end
end ColdStartV13.V0106Tape

#assert_standard_axioms ColdStartV13.V0106Tape.scheduled_output_measurable
