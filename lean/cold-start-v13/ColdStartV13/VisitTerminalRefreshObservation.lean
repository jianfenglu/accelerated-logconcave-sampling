import ColdStartV13.VisitObservedPhaseWhite
import ColdStartV13.VisitTerminalRefreshPrecision
import Mathlib.Tactic.Module

namespace ColdStartV13.VisitTerminalRefreshObservation
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitTerminalRankLift
open scoped ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual Gaussian momentum refresh and auxiliary observation
compose on the original joint law retaining x. The two noises are
combined inside the same source law, not replaced by an independently
chosen conditional score. -/
theorem compose (μ : Measure (E×E)) [IsProbabilityMeasure μ] (a b : ℝ) (ha : a∈Icc 0 1) (hb : b∈Ico 0 1) :
    momentumObservedLaw (momentumObservedLaw μ a (sqrt (1-a^2))) b (sqrt (1-b^2)) =
      momentumObservedLaw μ (b*a) (sqrt (1-(b*a)^2)) := by
  let γ := stdGaussian E
  let ra := sqrt (1-a^2)
  let rb := sqrt (1-b^2)
  let c := b*ra
  let η := sqrt (1-(b*a)^2)
  have haa : a^2≤1 := by nlinarith only [ha.1,ha.2,mul_nonneg ha.1 (sub_nonneg.mpr ha.2)]
  have hbb : b^2≤1 := by nlinarith only [hb.1,hb.2,mul_nonneg hb.1 (sub_nonneg.mpr hb.2.le)]
  have hba0 : 0≤b*a := mul_nonneg hb.1 ha.1
  have hba : b*a<1 := (mul_le_of_le_one_right hb.1 ha.2).trans_lt hb.2
  have hηsq : 0<1-(b*a)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hba) (show 0<1+b*a by linarith)]
  have hη : 0<η := sqrt_pos.mpr hηsq
  have hn : c^2+rb^2=η^2 := by
    dsimp only [c,ra,rb,η]
    rw [mul_pow,sq_sqrt (sub_nonneg.mpr haa),sq_sqrt (sub_nonneg.mpr hbb),sq_sqrt hηsq.le]
    ring
  let L := observeMomentum (E:=E) a ra
  let R := observeMomentum (E:=E) b rb
  let P := observeMomentum (E:=E) (b*a) η
  let noise := fun z : E×E => (η⁻¹*c) • z.1+(η⁻¹*rb) • z.2
  have hL : Measurable L := by unfold L observeMomentum; fun_prop
  have hR : Measurable R := by unfold R observeMomentum; fun_prop
  have hP : Measurable P := by unfold P observeMomentum; fun_prop
  have hnM : Measurable noise := by unfold noise; fun_prop
  have hN : (γ.prod γ).map noise = γ := normalized_gaussian_sum_law hη.ne' hn
  let A : ((E×E)×E)×E ≃ᵐ (E×E)×(E×E) := MeasurableEquiv.prodAssoc
  have hAssoc : (((μ.prod γ).prod γ).map A)=μ.prod (γ.prod γ) :=
    (measurePreserving_prodAssoc μ γ γ).map_eq
  have hRight : (μ.prod (γ.prod γ)).map (Prod.map id noise) = μ.prod γ := by
    rw [←Measure.map_prod_map _ _ measurable_id hnM,Measure.map_id,hN]
  have hPoint : R ∘ Prod.map L id = (P ∘ Prod.map id noise) ∘ A := by
    funext z
    refine Prod.ext ?_ ?_
    · rfl
    · change b • (a • z.1.1.2+ra • z.1.2)+rb • z.2 =
        (b*a) • z.1.1.2+η • ((η⁻¹*c) • z.1.2+(η⁻¹*rb) • z.2)
      simp only [smul_add,smul_smul]
      rw [show η*(η⁻¹*c)=c by field_simp [hη.ne'],
        show η*(η⁻¹*rb)=rb by field_simp [hη.ne']]
      change ((b*a) • z.1.1.2+(b*ra) • z.1.2)+rb • z.2 =
        (b*a) • z.1.1.2+((b*ra) • z.1.2+rb • z.2)
      exact add_assoc _ _ _
  change (((μ.prod γ).map L).prod γ).map R=(μ.prod γ).map P
  have hProd := Measure.map_prod_map (μ.prod γ) γ hL measurable_id
  rw [Measure.map_id] at hProd
  rw [hProd,Measure.map_map hR (hL.prodMap measurable_id), hPoint,
    ←Measure.map_map (hP.comp (measurable_id.prodMap hnM)) A.measurable,hAssoc,
    ←Measure.map_map hP (measurable_id.prodMap hnM),hRight]

/-- The unnormalized physical score-pair functional depends only on
the actual observed joint law. Division by its original gain therefore
produces the exact e^-τ factor at the transported finite precision. -/
def physicalPair (Q : Measure (E×E)→ℝ) (μ : Measure (E×E)) (p : ℝ) : ℝ :=
  Q (momentumObservedLaw μ (gain p) (sqrt (1-(gain p)^2)))/gain p

theorem physical_pairing (Q : Measure (E×E)→ℝ) (μ : Measure (E×E)) [IsProbabilityMeasure μ]
    {t p : ℝ} (ht : 0≤t) (hp : 0<p) :
    physicalPair Q (momentumObservedLaw μ (exp (-t)) (sqrt (1-(exp (-t))^2))) p =
      VisitTerminalRefreshPrecision.pairing (physicalPair Q μ) t p := by
  let β := gain p
  let a := exp (-t)
  let q := VisitTerminalRefreshPrecision.refresh t p
  have ha : a∈Icc 0 1 := ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith)⟩
  have hd : 0<1+p := by linarith
  have hβp : 0<β := sqrt_pos.mpr (div_pos hp hd)
  have hβs : β^2=p/(1+p) := sq_sqrt (div_nonneg hp.le hd.le)
  have hβ : β∈Ico 0 1 := by
    refine ⟨hβp.le,?_⟩
    have hsq : β^2<1 := by rw [hβs]; exact (div_lt_one hd).2 (by linarith)
    by_contra! hn
    nlinarith only [hsq,mul_nonneg (sub_nonneg.mpr hn) (show 0≤β+1 by linarith)]
  have he : gain q = β*a :=
    (VisitTerminalRefreshPrecision.gain_refresh ht hp).trans (mul_comm _ _)
  have h := compose μ a β ha hβ
  unfold physicalPair VisitTerminalRefreshPrecision.pairing
  change Q (momentumObservedLaw (momentumObservedLaw μ a (sqrt (1-a^2))) β (sqrt (1-β^2)))/β =
    a*(Q (momentumObservedLaw μ (gain q) (sqrt (1-(gain q)^2)))/gain q)
  rw [h,he]
  field_simp [hβp.ne',show a≠0 from (exp_pos _).ne']

end
end ColdStartV13.VisitTerminalRefreshObservation
#print axioms ColdStartV13.VisitTerminalRefreshObservation.compose
#print axioms ColdStartV13.VisitTerminalRefreshObservation.physical_pairing
