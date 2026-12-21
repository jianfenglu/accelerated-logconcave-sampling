import ColdStartV13.V0704ComparisonPhase

/-! Rearrange the conditioned base and independent mark arrays without
changing any coordinates read by the original frozen comparison force. -/
namespace ColdStartV13.V0704ProjectedPhase
open MeasureTheory ProbabilityTheory WithLp VisitGrid
open VisitController VisitArrayConditioning VisitRankOneGaussian
open VisitOuterArithmetic ComparisonPhysicalDraws ComparisonTableTree VisitProjectionWeights
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

def arrayImpulse {p : ℕ} {q L : ℝ} (F : Frame p q L E) (n H : ℕ) (b : ℝ) (X P : E)
    (z : ScheduledComparisonLaw.NoiseBlock p H d) : E :=
  ComparisonTableRead.impulse F n b X P (readBlock (rootSlot p H) z.1)
    (fun a=>readBlock (pickSlot H a) z.2) (fun a=>readBlock (pickSlot H a) z.1)

theorem recondition {p : ℕ} {q L : ℝ} (F : Frame p q L E) (n H : ℕ) (hH : n+1=H)
    (X P : E) (u v : ℝ) :
    let b := (1/2)*sampleLength (1/16) u v
    let J := lift (d:=d) (actualDirection p H u v)
    let γ := stdGaussian (ArraySpace (actualCount p H) d)
    (((γ.map (replaceProjection J P)).prod γ).map (arrayImpulse F n H b X P)) =
      (ScheduledComparisonLaw.baseLaw p (n+1) d).map (fun z=>frozenImpulse F n u v ((X,P),z)) := by
  subst H
  intro b J γ
  let S := Prod.map (replaceProjection J P) (id : ArraySpace (actualCount p (n+1)) d→_)
  have hm : Measurable (replaceProjection J P) := by unfold replaceProjection;fun_prop
  have hs : (γ.map (replaceProjection J P)).prod γ=(γ.prod γ).map S := by
    simpa only [Measure.map_id] using Measure.map_prod_map γ γ hm (measurable_id (α:=ArraySpace (actualCount p (n+1)) d))
  have hI : Measurable (arrayImpulse F n (n+1) b X P) := by
    obtain ⟨_,h⟩ := ComparisonTableRead.impulse_lipschitz F n b
      (LipschitzWith.const (α:=ScheduledComparisonLaw.NoiseBlock p (n+1) d) X) (LipschitzWith.const P)
      ((readBlock (rootSlot p (n+1))).lipschitzWith.comp LipschitzWith.prod_fst)
      (fun a=>⟨_,(readBlock (pickSlot (n+1) a)).lipschitzWith.comp LipschitzWith.prod_snd⟩)
      (fun a=>⟨_,(readBlock (pickSlot (n+1) a)).lipschitzWith.comp LipschitzWith.prod_fst⟩)
    exact h.continuous.measurable
  rw [hs,Measure.map_map hI (hm.prodMap measurable_id)]
  rfl

end
end ColdStartV13.V0704ProjectedPhase
#print axioms ColdStartV13.V0704ProjectedPhase.recondition
