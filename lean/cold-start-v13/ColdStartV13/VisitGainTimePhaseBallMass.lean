import ColdStartV13.VisitActualCanonicalPhaseLikelihood
import ColdStartV13.HeatTail

/-! A single positive prior-ball mass for the literal whitened, precision
varying heated phase. Uniformity is on the compact precision window;
no per-side moment estimate or extra initial moment is asserted. -/
namespace ColdStartV13.VisitGainTimePhaseBallMass
open Set MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.HeatTail (ballMass exists_ballMass_pos)
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (latentWhite physical_observation_variance)
open ColdStartV13.VisitActualCanonicalPhaseLikelihood (noise)
open ColdStartV13.VisitSparePhysical (precisionGain)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section

def admitted (p : ℝ) := max p 10

theorem white_continuous {d : ℕ} (b : ℝ) {ξ : ℝ} (hξ : 0<ξ) :
    Continuous (fun z : ℝ×(Space d×Space d)=>
      latentWhite b ξ (precisionGain (admitted z.1)) (noise ξ (admitted z.1)) z.2) := by
  let c : ℝ→ℝ := admitted
  let β := precisionGain ∘ c
  let η := noise ξ ∘ c
  let S := (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).symm
  have hc : Continuous c := continuous_id.max continuous_const
  have hp (p : ℝ) : 10≤c p := le_max_right _ _
  have hβ : Continuous β := by
    change Continuous (fun p => Real.sqrt (c p / (1+c p)))
    exact Real.continuous_sqrt.comp (hc.div (continuous_const.add hc) (fun p=>by
      have h := hp p
      linarith))
  have hη : Continuous η :=
    Real.continuous_sqrt.comp (continuous_const.sub ((hβ.pow 2).div_const (1+ξ)))
  have hη' (p : ℝ) : 0<η p := by
    obtain ⟨hβ₀,_,hβ₂⟩ := precisionGain_bounds (hp p)
    have hβ₁ : precisionGain (c p)≤1 :=
      (sq_le_sq₀ hβ₀.le zero_le_one).mp (by simpa using hβ₂)
    exact (physical_observation_variance hξ hβ₀.le hβ₁).1
  have hInv : Continuous (fun p=> (η p)⁻¹) := hη.inv₀ (fun p=>(hη' p).ne')
  change Continuous (S ∘ (fun z : ℝ×(Space d×Space d)=>
    (b⁻¹ • z.2.1,((η z.1)⁻¹ * β z.1 * (Real.sqrt (1+ξ))⁻¹) • z.2.2)))
  have hS₁ : Continuous (fun z : ℝ×(Space d×Space d)=>b⁻¹ • z.2.1) :=
    (continuous_const (y:=b⁻¹)).smul continuous_snd.fst
  have hS₂ : Continuous (fun z : ℝ×(Space d×Space d)=>((η z.1)⁻¹ * β z.1 * (Real.sqrt (1+ξ))⁻¹)) :=
    (((hInv.comp continuous_fst).mul (hβ.comp continuous_fst)).mul
      (continuous_const (y:=(Real.sqrt (1+ξ))⁻¹)))
  have hY : Continuous (fun z : ℝ×(Space d×Space d)=>
      ((η z.1)⁻¹ * β z.1 * (Real.sqrt (1+ξ))⁻¹) • z.2.2) :=
    hS₂.smul continuous_snd.snd
  exact S.continuous.comp (hS₁.prodMk hY)

theorem actual {d : ℕ} (P : Measure (Space d×Space d)) [IsProbabilityMeasure P]
    (b : ℝ) {ξ : ℝ} (hξ : 0<ξ) {a v : ℝ} (ha : 10≤a) :
    ∃ R m : ℝ, 0≤R ∧ 0<m ∧ ∀ p∈Icc a v,
      m≤ballMass (P.map (latentWhite b ξ (precisionGain p) (noise ξ p))) R := by
  let F := fun z : ℝ×(Space d×Space d)=>
    latentWhite b ξ (precisionGain (admitted z.1)) (noise ξ (admitted z.1)) z.2
  have hF : Continuous F := white_continuous b hξ
  obtain ⟨R₀,hR₀,hM⟩ := exists_ballMass_pos P
  let U : Set (Space d×Space d) := Metric.closedBall 0 R₀
  let K := Icc a v ×ˢ U
  have hU : IsCompact U := isCompact_closedBall _ _
  have hK : IsCompact K := isCompact_Icc.prod hU
  obtain ⟨R,hR⟩ := hK.bddAbove_image (continuous_norm.comp hF).continuousOn
  refine ⟨max 0 R,ballMass P R₀,le_max_left _ _,hM,?_⟩
  intro p hp
  have hap : admitted p=p := max_eq_left (ha.trans hp.1)
  have hMeas : Measurable (latentWhite b ξ (precisionGain p) (noise ξ p) :
      (Space d×Space d)→Joint (Space d)) := by
    have h : Measurable (fun z : Space d×Space d=>F (p,z)) :=
      (hF.comp (continuous_const.prodMk continuous_id :
        Continuous (fun z : Space d×Space d=>(p,z)))).measurable
    have e : (fun z : Space d×Space d=>F (p,z))=
        latentWhite b ξ (precisionGain p) (noise ξ p) := by
      funext z
      change latentWhite b ξ (precisionGain (admitted p)) (noise ξ (admitted p)) z=_
      rw [hap]
    exact e ▸ h
  unfold ballMass
  rw [map_measureReal_apply hMeas Metric.isClosed_closedBall.measurableSet]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  change latentWhite b ξ (precisionGain p) (noise ξ p) x∈Metric.closedBall 0 (max 0 R)
  rw [mem_closedBall_zero_iff]
  have hbound : ‖F (p,x)‖≤R := hR ⟨(p,x),⟨hp,hx⟩,rfl⟩
  simpa only [F,hap] using hbound.trans (le_max_right 0 R)

#print axioms white_continuous
#print axioms actual
end
end ColdStartV13.VisitGainTimePhaseBallMass
