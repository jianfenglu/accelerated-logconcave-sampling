import ColdStartV13.VisitDriverReadout

/-! The two executable original/normalized readouts give the same
distribution after the manuscript affine output map. The actual physical
kernel's callback and random addresses are unchanged. -/
namespace ColdStartV13.VisitDriverAffineLaw

open Real MeasureTheory WithLp
open ColdStartV13.VisitDriverReadout ColdStartV13.VisitDriverTape ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitController ColdStartV13.VisitModerateRunBudget ColdStartV13.VisitScheduledDriver
open ColdStartV13.VisitVectorArithmetic ColdStartV13.Precision
open ColdStartV13.VisitArrayConditioning
open scoped ENNReal ProbabilityTheory
noncomputable section

private theorem callback_affine {d : ℕ} (a U : ℝ) (ha : 0 ≤ a)
    (c : Vec d) (raw : Vec d→Vec d) :
    (fun x => (normalizedOracleRun 0 (√(a/1))
      (fun y => (normalizedOracleRun c (√U)⁻¹ raw y).value) x).value) =
    (fun x => (normalizedOracleRun c (√(a/U)) raw x).value) := by
  have hs : √(a/U) = (√U)⁻¹ * √a := by
    rw [Real.sqrt_div ha,div_eq_mul_inv,mul_comm]
  funext x
  simp only [div_one,normalizedOracleRun_exact,zero_add,smul_smul,hs,mul_comm]

set_option maxHeartbeats 350000 in
theorem actual_driver_law_affine {d : ℕ} (A : ℕ) (ε κ U : ℝ)
    (c : Vec d) (raw : Vec d→Vec d) :
    let s := depthExponent A (size d ε)
    let K := 2^s
    let p := s*A
    let k := K/2-1
    let q' := q A K
    let L := bits A K s
    let θ := ξ A K κ
    let e := ε₀ A K
    let g := fun x => (normalizedOracleRun c (√(a A K/U)) raw x).value
    let T := implementedStep (p:=p) q' L θ k g
    let R := decoderMap (p:=p) q' L e k g
    1≤p → 0≤a A K →
    (∀ j, Measurable (T j)) → Measurable R →
    (baseMeasure d).map (fun ω =>
      toLp 2 ((scheduledRun A ε κ U c raw (source ω)).value.1)) =
    ((baseMeasure d).map (fun ω =>
      toLp 2 ((scheduledRun A ε κ 1 0
        (fun y => (normalizedOracleRun c (√U)⁻¹ raw y).value) (source ω)).value.1))).map
      (fun z => toLp 2 c+(√U)⁻¹ • z) := by
  intro s K p k q' L θ e g T R hp ha hT hR
  let raw₀ : Vec d→Vec d := fun y => (normalizedOracleRun c (√U)⁻¹ raw y).value
  let g₀ : Vec d→Vec d := fun x => (normalizedOracleRun 0 (√(a A K/1)) raw₀ x).value
  have hg : g₀ = g := callback_affine (a A K) U ha c raw
  have hT₀ : ∀ j, Measurable (implementedStep (p:=p) q' L θ k g₀ j) := by
    rw [hg]
    exact hT
  have hR₀ : Measurable (decoderMap (p:=p) q' L e k g₀) := by
    rw [hg]
    exact hR
  rw [actual_driver_law A ε κ U c raw hp hT hR]
  rw [actual_driver_law A ε κ 1 0 raw₀ hp hT₀ hR₀]
  change (blockKernel R ∘ₘ rawStateLaw seed T (steps A K s κ)).map
      (fun z => toLp 2 c+√(a A K/U) • z) =
    (((blockKernel (decoderMap (p:=p) q' L e k g₀) ∘ₘ
        rawStateLaw seed (implementedStep (p:=p) q' L θ k g₀) (steps A K s κ)).map
      (fun z : Space d => toLp 2 (0 : Vec d)+√(a A K/1) • z))).map
      (fun z => toLp 2 c+(√U)⁻¹ • z)
  rw [hg]
  have h1 : Measurable (fun z : Space d => toLp 2 (0 : Vec d)+√(a A K/1) • z) := by fun_prop
  have h2 : Measurable (fun z : Space d => toLp 2 c+(√U)⁻¹ • z) := by fun_prop
  rw [Measure.map_map h2 h1]
  have hs : √(a A K/U) = (√U)⁻¹ * √(a A K) := by
    rw [Real.sqrt_div ha,div_eq_mul_inv,mul_comm]
  congr 1
  ext z
  simp only [Function.comp_apply,div_one,show toLp 2 (0 : Vec d) = 0 from rfl,
    zero_add,smul_smul,hs]

end
end ColdStartV13.VisitDriverAffineLaw

#print axioms ColdStartV13.VisitDriverAffineLaw.actual_driver_law_affine
