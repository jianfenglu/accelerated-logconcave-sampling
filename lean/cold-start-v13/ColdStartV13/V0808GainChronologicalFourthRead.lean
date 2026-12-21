import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainConditionalHaar
import ColdStartV13.VisitGainTimeSideLogRead
import ColdStartV13.VisitPositionMixedScore
import ColdStartV13.VisitPostChartFourthTransport
import ColdStartV13.VisitPostChartFourthUtilities

/-! The chronological upper field uses the original global absolute
fourth price on its own chosen chart. The position projection does
not introduce a conditional fourth cap or a new high experiment. -/
namespace ColdStartV13.V0808GainChronologicalFourthRead
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitNativeTraceRead (atom)
open VisitNativeBracketNormalization (fibreMap)
open VisitPostChartFourthTransport (absScore fourth)
open VisitComplementDensity (stdDensity stdDensity_pos)
open VisitPositionMixedScore (posScore posScore_eq_gradient)
open V0808GainConditionalHaar.SideReference (rejoin rejoin_measurable)
open scoped ENNReal ContDiff Gradient RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1300000
variable {d n : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "A" => ArraySpace n d
local notation "S" => State d n

def absPosition (g : S→ℝ) (y : S) : X :=
  (toDual ℝ X).symm ((absScore g y).comp (inl ℝ X A))

/-- Exact position projection, rather than merely its pointwise
norm bound. In particular it is a single Borel function of rejoin. -/
theorem atSide (g : S→ℝ) (hg : Differentiable ℝ g) (hgP : ∀y,0<g y)
    (j : Fin n) (a : A) (J : X→ℝ) (hJ : Differentiable ℝ J)
    (L : Y→ℝ) (hL : Differentiable ℝ L) {m : ℝ} (hm : 0<m)
    (hFormula : ∀z,L z=Real.log ((g (fibreMap j a z)/m)/
      (Real.exp (-J z.1)*stdDensity z.2))) (z : Y) :
    posScore L z-gradient J z.1=absPosition g (fibreMap j a z) := by
  let y := fibreMap j a z
  let c := -(Real.log m+Real.log (stdDensity z.2))
  have fibre_fst (w : Y) : (fibreMap j a w).1=w.1 := by
    change w.1+(atom j w.2).1=w.1
    rw [show (atom j w.2).1=0 from rfl,add_zero]
  have hFst (x : X) : fibreMap j a (x,z.2)=(x,y.2) :=
    Prod.ext (fibre_fst (x,z.2)) rfl
  have hf : (fun x : X=>L (x,z.2))=fun x=>Real.log (g (x,y.2))+J x+c := by
    funext x
    rw [hFormula,hFst,Real.log_div (div_pos (hgP _) hm).ne'
      (mul_pos (Real.exp_pos _) (stdDensity_pos _)).ne',
      Real.log_div (hgP _).ne' hm.ne',Real.log_mul (Real.exp_pos _).ne'
        (stdDensity_pos _).ne',Real.log_exp]
    dsimp only [c]
    ring
  rw [posScore_eq_gradient L z (hL z),hf]
  have hA : HasFDerivAt (fun x : X=>(x,y.2)) (inl ℝ X A) z.1 :=
    (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const _ _)
  have hy : (z.1,y.2)=y := Prod.ext (fibre_fst z).symm rfl
  have hLog : Differentiable ℝ (Real.log ∘ g) := hg.log (fun u=>(hgP u).ne')
  have hLog' := ((hLog (z.1,y.2)).hasFDerivAt.comp z.1 hA).add (hJ z.1).hasFDerivAt
  change (toDual ℝ X).symm (fderiv ℝ (fun x=>Real.log (g (x,y.2))+J x+c) z.1)-
    (toDual ℝ X).symm (fderiv ℝ J z.1)=(toDual ℝ X).symm ((absScore g y).comp (inl ℝ X A))
  have hSlope :
      fderiv ℝ (fun x : X=>Real.log (g (x,y.2))+J x+c) z.1 =
        (absScore g (z.1,y.2)).comp (inl ℝ X A)+fderiv ℝ J z.1 :=
    (hLog'.add_const c).fderiv
  rw [hSlope,←map_sub,add_sub_cancel_right,hy]

theorem absPosition_cont (g : S→ℝ) (hg : ContDiff ℝ 2 g) (hgP : ∀y,0<g y) :
    Continuous (absPosition g) := by
  let L := ((toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((compL ℝ X S ℝ).flip (inl ℝ X A))
  change Continuous (L ∘ (absScore g))
  exact L.continuous.comp (((hg.log (fun x=>(hgP x).ne')).fderiv_right (m:=1) (by norm_num))).continuous

theorem absPosition_le (g : S→ℝ) (y : S) : ‖absPosition g y‖≤‖absScore g y‖ := by
  unfold absPosition
  rw [LinearIsometryEquiv.norm_map]
  let L := inl ℝ X A
  have hL : ‖L‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x=>by simp [L])
  exact ((absScore g y).opNorm_comp_le L).trans ((mul_le_of_le_one_right (absScore g y).opNorm_nonneg hL))

/-- The exact realized local fourth input has both integral and
integrability. The scalar B carries the already proved global tariff. -/
theorem joint (g : S→ℝ) (hg : ContDiff ℝ 2 g) (hgP : ∀y,0<g y)
    (j : Fin n) (J : A→X→ℝ) (L : A→Y→ℝ) (m : A→ℝ)
    (μ : Measure (A×Y)) (Γ : Measure S) (hΓ : μ.map (rejoin j)=Γ)
    (hData : ∀ᵐ a ∂μ,Differentiable ℝ (J a.1) ∧ Differentiable ℝ (L a.1) ∧ 0<m a.1 ∧
      ∀z,L a.1 z=Real.log ((g (fibreMap j a.1 z)/m a.1)/
        (Real.exp (-J a.1 z.1)*stdDensity z.2))) {B : ℝ}
    (hB : fourth Γ g≤ENNReal.ofReal B) (hB₀ : 0≤B) :
    Integrable (fun q : A×Y=>‖posScore (L q.1) q.2-gradient (J q.1) q.2.1‖^4) μ ∧
      (∫q : A×Y,‖posScore (L q.1) q.2-gradient (J q.1) q.2.1‖^4 ∂μ)≤B := by
  let F := fun q : A×Y=>‖posScore (L q.1) q.2-gradient (J q.1) q.2.1‖^4
  let G := fun y : S=>‖absPosition g y‖^4
  have hF : F=ᵐ[μ] G ∘ rejoin j := by
    filter_upwards [hData] with q h
    exact congrArg (fun v : X=>‖v‖^4)
      (atSide g (hg.differentiable (by norm_num)) hgP j q.1 (J q.1) h.1 (L q.1) h.2.1 h.2.2.1 h.2.2.2 q.2)
  have mG : Measurable G := ((absPosition_cont g hg hgP).norm.pow 4).measurable
  have hFinite : (∫⁻y,ENNReal.ofReal (G y) ∂Γ)≤ENNReal.ofReal B :=
    (lintegral_mono (fun y=>ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) (absPosition_le g y) 4))).trans hB
  have iG : Integrable G Γ := by
    refine ⟨mG.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have h₀ (y : S) : 0≤G y := by unfold G; positivity
    simpa only [Real.norm_of_nonneg (h₀ _)] using hFinite.trans_lt ENNReal.ofReal_lt_top
  have iGmap : Integrable G (μ.map (rejoin j)) := hΓ.symm ▸ iG
  have iF : Integrable F μ := ((integrable_map_measure iGmap.aestronglyMeasurable
    (rejoin_measurable j).aemeasurable).1 iGmap).congr hF.symm
  refine ⟨iF,?_⟩
  have hT : (∫q,F q ∂μ)=∫y,G y ∂Γ := calc
    _ = ∫q,(G ∘ rejoin j) q ∂μ := integral_congr_ae hF
    _ = ∫y,G y ∂(μ.map (rejoin j)) :=
      (integral_map (μ:=μ) (φ:=rejoin j) (f:=G)
        (rejoin_measurable j).aemeasurable iGmap.aestronglyMeasurable).symm
    _ = _ := by rw [hΓ]
  rw [hT]
  have hR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hFinite
  rw [ENNReal.toReal_ofReal hB₀,←ofReal_integral_eq_lintegral_ofReal iG
    (ae_of_all _ (fun x=>by unfold G; positivity)),
    ENNReal.toReal_ofReal (integral_nonneg (fun x=>by unfold G; positivity))] at hR
  exact hR

end
end ColdStartV13.V0808GainChronologicalFourthRead
#assert_standard_axioms ColdStartV13.V0808GainChronologicalFourthRead.atSide
#assert_standard_axioms ColdStartV13.V0808GainChronologicalFourthRead.joint
