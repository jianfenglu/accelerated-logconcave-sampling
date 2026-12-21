import ColdStartV13.V0106EndToEndReceiver
import ColdStartV13.VisitScheduledActualOutput
import ColdStartV13.V0704DriverKernel
import ColdStartV13.GainFieldLipschitz

/-! Physical accuracy from the native comparison law's actual entropy and
moment bounds. This is the exact physical portion of the existing
V0106NativeOutput proof, with the upstream kinetic stage split out. -/
namespace ColdStartV13.V0106OuterPhysical
open Set Filter MeasureTheory ProbabilityTheory Real WithLp InnerProductSpace
open scoped ENNReal NNReal
open VisitArrayConditioning VisitScheduledActualOutput VisitDriverReadout
open VisitScheduledDriver VisitModerateRunBudget VisitDriverMeasurable VisitDriverTape
open VisitGaussianSupply VisitDriverDecoderNoise VisitIdealDriverStep
open KineticTerminalMarginals TVTransfer GibbsCurvature V13OriginalNormalization
open ClockScheduledHstarPrice VisitController ConditionSplitAbsorption
open ModerateDecoderTransfer ModerateDecoderGaussian ModerateInitializationEntropy HeatTail Precision
open V0106EndToEndReceiver V0107Theorem V0107Main
open VisitGaussianV0704Step70LiteralLeafPrice (grad)
noncomputable section

variable {d : ℕ}
local notation "X" => Space d

private theorem local_scaled_gradient {U : X → ℝ} (hU : Differentiable ℝ U)
    (a₀ : ℝ) (x : X) :
    gradient (scaledPotential U a₀) x = Real.sqrt a₀ • gradient U (Real.sqrt a₀ • x) := by
  have hD : fderiv ℝ (scaledPotential U a₀) x = Real.sqrt a₀ • fderiv ℝ U (Real.sqrt a₀ • x) := by
    have hh := (hU (Real.sqrt a₀ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul (Real.sqrt a₀))
    convert hh.fderiv using 1
    · rfl
    · ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_smul]
  apply (toDual ℝ X).injective
  rw [map_smul, toDual_gradient, toDual_gradient, hD]

/-- Derivative normalization at every queried vector, including arbitrary
nonzero mode and L₀ other than one. -/
theorem callback {U : X→ℝ} (hD : Differentiable ℝ U) (xstar : X) (L₀ a₀ : ℝ) (ha : 0≤a₀) :
    (fun x=>(normalizedOracleRun xstar.ofLp (√(a₀/L₀)) (originalGradientCoords U) x).value)=
    originalGradientCoords (scaledPotential (normalized U xstar L₀) a₀) := by
  have hs : √(a₀/L₀)=(√L₀)⁻¹*√a₀ := by rw [Real.sqrt_div ha,div_eq_mul_inv,mul_comm]
  funext x
  rw [normalizedOracleRun_exact]
  unfold originalGradientCoords
  rw [local_scaled_gradient (normalized_diff hD xstar L₀), normalized_gradient hD]
  simp only [hs,affine,scale,WithLp.toLp_add,WithLp.toLp_smul,WithLp.toLp_ofLp,
    WithLp.ofLp_smul,smul_smul,mul_comm (√a₀)]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3000 in
/-- The implementation side of manuscript (39), on the literal gradient
callback, Gaussian tape and final output of the moderate algorithm. -/
theorem actual : PhysicalTransfer := by
  obtain ⟨A₀, H₀⟩ := V0704DriverKernel.estimates
  refine ⟨A₀, ?_⟩
  intro d _ U hU hLip κ hk hSC hMode A hNat hAB ε hε _hεu hd hb C hEnd
  let m₀ := κ⁻¹
  let L₀ : ℝ≥0 := 1
  let κ' := (L₀:ℝ)/m₀
  have hEq : κ' = κ := by change ((1:ℝ≥0):ℝ)/κ⁻¹=κ; simp
  have hm₀ : 0 < m₀ := inv_pos.mpr (zero_lt_one.trans_le hk)
  let s := depthExponent A (size d ε)
  let K := 2^s
  let p := s*A
  let k := K/2-1
  let e := ε₀ A K
  let N := steps A K s κ'
  let θ := ξ A K κ'
  let W := scaledPotential (normalized U 0 L₀) (a A K)
  let V := J W
  let priorW := gibbs W
  let F := C.frame
  let ν := idealMixedPhase F k θ
  let g : Vec d → Vec d := fun x=>(normalizedOracleRun ((0:(Space d)).ofLp) (√(a A K/L₀))
    (originalGradientCoords U) x).value
  have hcenter : ∀ y,C.U 0≤C.U y := C.hmode
  have hnative := H₀ C hNat hcenter hd
  have hg : g = grad C := callback hU 0 L₀ (a A K) C.pars.1.le
  obtain ⟨hTM,hLeaf⟩ := scheduled_validity hLip (0:(Space d)) (show 3 ≤ A by omega) ε κ'
  have hWi : Integrable (fun x => exp (-W x)) volume :=
    scaled_integrable C.pars.1 (gibbs_integrable_of_mode
      (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode)
  let : IsProbabilityMeasure priorW := gibbs_probability hWi
  have hTarget : heatLaw priorW 1 = gibbs V := (heat_potential_density hWi).2.2
  let : IsProbabilityMeasure (gibbs V) :=
    hTarget ▸ ColdStartV13.HeatEndpoint.isProbabilityMeasure_heatLaw priorW 1
  have hDecodeTarget : stationary priorW=(gibbs V).prod (stdGaussian (Space d)) := by
    have hO : observation priorW=heatLaw priorW 1 := observation_eq_heat priorW
    unfold stationary
    rw [hO,hTarget]
  have hKL : InformationTheory.klDiv (ν N) (stationary priorW)≤ENNReal.ofReal (2*e) := by
    rw [hDecodeTarget]
    exact (ideal_phase_KL_le_retained F k θ N (gibbs V)).trans hEnd.1
  let R := √((d:ℝ)*bits A K s/m A K κ')
  have hm : 0<m A K κ' := m_pos (Nat.one_le_pow s 2 (by decide)) (by
    have := C.hk
    change 1≤κ' at this
    linarith)
  have hR2 : R^2=(d:ℝ)*bits A K s/m A K κ' := Real.sq_sqrt (by positivity)
  rw [← hEq]
  apply actual_moderate_tv_of_certificates hU 0 hm₀ hSC hLip hMode hAB hε hd hb F
    hTM (decoderMap_measurable (q A K) (bits A K s) e k g hLeaf) _
    (fun j hj => ⟨(hEnd.2 j hj.le).1,by
      change (∫ w : (Space d)×(Space d), ‖w.1‖^2+‖w.2‖^2 ∂ν j)≤324*R^2
      rw [hR2]
      exact (hEnd.2 j hj.le).2⟩) _ hKL
  · intro j _
    apply Filter.Eventually.of_forall
    intro w
    change eventTV (blockKernel (implementedStep (p:=p) (q A K) (bits A K s) θ k g j) w)
      (idealStep F k θ w) ≤ _
    rw [hg]
    exact hnative.1 j w
  · intro hp
    let : IsProbabilityMeasure priorW := hp
    apply Filter.Eventually.of_forall
    intro w
    change eventTV (blockKernel (decoderMap (p:=p) (q A K) (bits A K s) e k g) w)
      (idealDecoder priorW w) ≤ _
    rw [hg]
    exact hnative.2 hp w

/-- Composed native statement with the physical part discharged. -/
theorem native_of_kinetic {W : ReadsOf} {E : PricesOf}
    (ready : Prepared W E) (proj : TerminalProjection W E) (gain : GainTime W E)
    (kinetic : KineticClosure W) :
    ∃ A : ℕ, 0 < ConditionDispatch.finalConstant A ∧ ∀ d : ℕ, NativeMain A d :=
  V0106EndToEndReceiver.native ready proj gain
    (V0106EndToEndReceiver.convergence_of_parts kinetic actual)

end
end ColdStartV13.V0106OuterPhysical

#assert_standard_axioms ColdStartV13.V0106OuterPhysical.actual
#assert_standard_axioms ColdStartV13.V0106OuterPhysical.native_of_kinetic
#print axioms ColdStartV13.V0106OuterPhysical.native_of_kinetic
