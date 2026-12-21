import ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS
import ColdStartV13.VisitGaussianV0704NativeTerminalMem

namespace ColdStartV13.VisitGaussianV0704Step57WeightedReturns
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeReturnRMS
open ColdStartV13.VisitGaussianV0704Step20WeightedIndex ColdStartV13.VisitGaussianV0704Step39FiniteReturnRMS
open ColdStartV13.VisitGaussianV0704Step40IndexedReturnRMS
open ColdStartV13.VisitRMS (rms)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open MeasureTheory Finset WithLp
open scoped NNReal
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

def bw {C : Data d} {B : ClockBank d} (j : I C B) : ℝ := weight ((nominal C B).get j)
def Rerr (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (X P : E)
    (t : ℕ) (g₁ g₂ : ℝ) (j : I C B) : ℝ :=
  rms (baseMeasure d) (err C B g X P t g₁ g₂ j)

/-- Exactly the output-branch portion of source_weighted_maximum.
No assumption is made about independence of compared output errors:
the weighted triangle bill is on the shared original realization. -/
structure Budget (C : Data d) (B : ClockBank d) (g : Vec d→Vec d) (X P : E)
    (t : ℕ) (g₁ g₂ : ℝ) where
  child : I C B→Finset (I C B)
  ω : I C B→I C B→ℝ
  finite : ∀j,MemLp (err C B g X P t g₁ g₂ j) 2 (baseMeasure d)
  branch : ∀ j i,i∈child j→0≤ω j i ∧ rank i+1=rank j ∧ bw i=bw j
  mass : ∀j,0<rank j→(∑ i∈child j,ω j i)=1
  bound : ∀j,0<rank j→Rerr C B g X P t g₁ g₂ j≤
    (∑ i∈child j,ω j i*Rerr C B g X P t g₁ g₂ i)+((base C)⁻¹)^8

/-- True executed/comparison return budgets at every fixed visit.
The base membrane finiteness is proved by a separate forward
argument; all finite-clock bounds use the same selected B. -/
theorem actual (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B) (cost : Priced.{0} C B 8)
    (g : Vec d→Vec d) {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) :
    Nonempty (Budget C B g X P t g₁ g₂) := by
  classical
  have hTerm (j : I C B) (hj : rank j=0) :
      MemLp (err C B g X P t g₁ g₂ j) 2 (baseMeasure d) :=
    VisitGaussianV0704NativeTerminalMem.actual C B bank g hg X P t g₁ g₂ j hj
  obtain ⟨child,hinj,hrank,hm,hE⟩:=
    VisitGaussianV0704Step40IndexedReturnRMS.actual C B bank 8 cost g X P t g₁ g₂ hTerm
  let kids := fun j : I C B =>if 0<rank j then Finset.univ.image (child j) else ∅
  let ω := fun j i : I C B=>if h : ∃ l,child j l=i then outputWeight C.p (Classical.choose h) else 0
  have hj (j i : I C B) (h : i∈kids j) :
      0<rank j ∧ ∃ c,child j c=i := by
    by_cases hR : 0<rank j
    · rw [show kids j=Finset.univ.image (child j) from ite_eq_left hR] at h
      obtain ⟨c,_,hc⟩:=Finset.mem_image.mp h
      exact ⟨hR,c,hc⟩
    · simp only [kids,hR,ite_false,Finset.notMem_empty] at h
  have hSum (j : I C B) (hR : 0<rank j) (f : I C B→ℝ) :
      (∑ i∈kids j,ω j i*f i)=(∑ c,outputWeight C.p c*f (child j c)) := by
    rw [show kids j=Finset.univ.image (child j) from ite_eq_left hR]
    exact (finset_convert C.p (child j) (hinj j hR) f).2
  refine ⟨⟨kids,ω,hm,?_,?_,?_⟩⟩
  · intro j i h
    obtain ⟨hR,c,rfl⟩:=hj j i h
    have hc : ω j (child j c)=outputWeight C.p c :=
      (finset_convert C.p (child j) (hinj j hR) (fun _=>1)).1 c
    rw [hc]
    exact ⟨weight_nonneg C.p c,(hrank j hR c).1,(hrank j hR c).2⟩
  · intro j hR
    have h₁ := hSum j hR (fun _=>1)
    simp only [mul_one] at h₁
    exact h₁.trans (weight_mass C.p C.p1)
  · intro j hR
    rw [hSum j hR (Rerr C B g X P t g₁ g₂)]
    exact hE j hR

/-- A single witness bank for the entire finite original forest,
chosen before any occurrence or elementary realization is inspected. -/
theorem bank :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A→
      ∃ B : ClockBank d,VisitGaussianOffTreeHistoryState.GenuineBank C B ∧
        ∀ (g : Vec d→Vec d) {a : ℝ≥0},(LipschitzWith a
          (fun y : Space d=>(toLp 2 (g (ofLp y)) : Space d)))→
          ∀ (X P : Space d) (t : ℕ) (g₁ g₂ : ℝ),Nonempty (Budget C B g X P t g₁ g₂) := by
  obtain ⟨Amin,W⟩:=VisitGaussianOffTreeReturnRMS.bank.{0} 8
  refine ⟨Amin,?_⟩
  intro d C hA
  obtain ⟨B,hB,hCost⟩:=W C hA
  exact ⟨B,hB,fun g _ hg X P t g₁ g₂=>actual C B hB hCost g hg X P t g₁ g₂⟩

end
end ColdStartV13.VisitGaussianV0704Step57WeightedReturns
#print axioms ColdStartV13.VisitGaussianV0704Step57WeightedReturns.actual
#print axioms ColdStartV13.VisitGaussianV0704Step57WeightedReturns.bank
