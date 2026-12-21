import ColdStartV13.VisitGaussianV0704Step67TraceCenterMaximum
import ColdStartV13.VisitGaussianV0704CreatorAbsorb

namespace ColdStartV13.VisitGaussianV0704Step68ActualStoreCap
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianV0704Step20WeightedIndex
open ColdStartV13.VisitGaussianV0704Step64StoreEnvelope
open ColdStartV13.VisitGaussianV0704Step66CenterMomentBranches (M inc inc_nonneg)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitRMS (rms)
open MeasureTheory WithLp Finset
open scoped NNReal
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "μ" => baseMeasure d

set_option maxHeartbeats 390000 in
/-- Absorb the two actual original finite store maxima directly.
The actual native tree depth bound is supplied by Step67, and no
comparison centers or fitted forces are substituted. -/
theorem actual (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B)
    (g : Vec d→Vec d) {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    (hmode₀ : ∀ y,C.U 0≤C.U y) (X P : E) (t : ℕ) (g₁ g₂ : ℝ) :
    Xmax C B g X P t g₁ g₂+2*M X P≤(C.q^4)⁻¹*M X P ∧
      Qmax C B g X P t g₁ g₂≤(C.q^5)⁻¹*M X P := by
  let A:=Xmax C B g X P t g₁ g₂
  let Q:=Qmax C B g X P t g₁ g₂
  let N:=M X P
  have hA : A≤(C.k:ℝ)*(2*N+(C.q^31)⁻¹*Q) :=
    VisitGaussianV0704Step67TraceCenterMaximum.actual C B bank g hg hmode₀ X P t g₁ g₂
  have hQ : Q≤2*C.a*(A+Real.sqrt (d:ℝ)) := growth C B bank g hg hmode₀ X P t g₁ g₂
  have hN : 0≤N := by unfold N M;positivity
  have hS : Real.sqrt (d:ℝ)≤N := by unfold N M;linarith [norm_nonneg X,norm_nonneg P]
  exact VisitGaussianV0704CreatorAbsorb.actual C hN hA
    (hQ.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl A) hS) (mul_nonneg (by norm_num) C.pars.1.le)))

theorem per_row (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B)
    (g : Vec d→Vec d) {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    (hmode₀ : ∀ y,C.U 0≤C.U y) (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (j : I C B) :
    rms μ (fun w=>center (cmp C B g X P t g₁ g₂ j w))+2*Real.sqrt (d:ℝ)≤(C.q^4)⁻¹*M X P ∧
    ∀ i,MemLp (fun w=>VisitGaussianV0704Step62ActualSavedForce.used (cmp C B g X P t g₁ g₂ j w) i) 2 μ ∧
      rms μ (fun w=>VisitGaussianV0704Step62ActualSavedForce.used (cmp C B g X P t g₁ g₂ j w) i)≤
        (C.q^5)⁻¹*M X P := by
  have H := actual C B bank g hg hmode₀ X P t g₁ g₂
  have hX : rms μ (fun w=>center (cmp C B g X P t g₁ g₂ j w))≤ Xmax C B g X P t g₁ g₂ :=
    Finset.le_sup' (loadX C B g X P t g₁ g₂) (Finset.mem_univ (some (j,none)))
  have hM : Real.sqrt (d:ℝ)≤M X P := by unfold M;linarith [norm_nonneg X,norm_nonneg P]
  refine ⟨(add_le_add hX (mul_le_mul_of_nonneg_left hM (by norm_num))).trans H.1,?_⟩
  intro i
  exact (finite_and_max C B bank g hg hmode₀ X P t g₁ g₂ j i).imp_right (fun h=>h.trans H.2)

end
end ColdStartV13.VisitGaussianV0704Step68ActualStoreCap
#print axioms ColdStartV13.VisitGaussianV0704Step68ActualStoreCap.actual
#print axioms ColdStartV13.VisitGaussianV0704Step68ActualStoreCap.per_row
