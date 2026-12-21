import ColdStartV13.VisitGaussianSupply

namespace ColdStartV13.VisitFinalPhysicalTapeSplice
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitGaussianSupply
noncomputable section
variable {d : ℕ}

/-- A deterministic selection of independent copies at the original
Gaussian addresses. It never merges or reuses two input coordinates. -/
def splice (side : Address d→Bool) (ω : Realization d×Realization d)
    (a : Address d) : ℝ := if side a then ω.2 a else ω.1 a

theorem measurable_splice (side : Address d→Bool) : Measurable (splice side) := by
  apply Measurable.of_eval
  intro j
  unfold splice
  split
  · exact (measurable_pi_apply j).comp measurable_snd
  · exact (measurable_pi_apply j).comp measurable_fst

/-- The actual product-Gaussian tape law is preserved by any fixed
split at the labeled addresses, including length, position and refresh. -/
theorem law (side : Address d→Bool) :
    ((baseMeasure d).prod (baseMeasure d)).map (splice side)=baseMeasure d := by
  let μ := fun (_ : Bool) (_ : Address d) => gaussianReal 0 1
  let C := MeasurableEquiv.curry Bool (Address d) ℝ
  let X : (Bool × Address d → ℝ)→(Bool→Realization d) := C
  let F : (Bool→Realization d)→Realization d×Realization d := fun ω => (ω false,ω true)
  let tape := Measure.infinitePi (fun _ : Bool => baseMeasure d)
  have hC : (Measure.infinitePi (fun k : Bool × Address d => μ k.1 k.2)).map X = tape :=
    Measure.infinitePi_map_curry μ
  have hF : Measurable F := (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  have hM : tape.map F = (baseMeasure d).prod (baseMeasure d) :=
    Measure.infinitePi_map_eval_prod (show false ≠ true by decide)
  rw [← hM,← hC,Measure.map_map hF C.measurable,
    Measure.map_map (measurable_splice side) (hF.comp C.measurable)]
  have hEq : splice side ∘ (F ∘ X) = fun (ω : Bool × Address d → ℝ) j => ω (side j,j) := by
    funext ω j
    change (if side j then ω (true,j) else ω (false,j)) = ω (side j,j)
    cases side j <;> rfl
  rw [hEq]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (show Function.Injective (fun j : Address d => (side j,j)) from fun _ _ h => congrArg Prod.snd h)

def lengths : Address d→Bool
  | .inl _ => true
  | .inr _ => false

def positions : Address d→Bool
  | .inr (⟨_,.position _⟩,_) => true
  | _ => false

def refreshes : Address d→Bool
  | .inr (⟨_,.refresh _⟩,_) => true
  | _ => false

theorem length_scalar (ω : Realization d×Realization d) (j : ℕ) (i : Fin 2) :
    readScalar (splice lengths ω) j i=readScalar ω.2 j i := rfl

theorem length_vector {p : ℕ} (ω : Realization d×Realization d) (tag : VectorTag p) :
    readVector (splice lengths ω) tag=readVector ω.1 tag := rfl

theorem position_vector {p : ℕ} (ω : Realization d×Realization d) (j : ℕ) :
    readVector (splice positions ω) (VectorTag.position (p:=p) j)=readVector ω.2 (VectorTag.position (p:=p) j) := rfl

theorem refresh_vector {p : ℕ} (ω : Realization d×Realization d) (j : ℕ) :
    readVector (splice refreshes ω) (VectorTag.refresh (p:=p) j)=readVector ω.2 (VectorTag.refresh (p:=p) j) := rfl

end
end ColdStartV13.VisitFinalPhysicalTapeSplice
#print axioms ColdStartV13.VisitFinalPhysicalTapeSplice.law
#print axioms ColdStartV13.VisitFinalPhysicalTapeSplice.length_scalar
#print axioms ColdStartV13.VisitFinalPhysicalTapeSplice.length_vector
#print axioms ColdStartV13.VisitFinalPhysicalTapeSplice.position_vector
#print axioms ColdStartV13.VisitFinalPhysicalTapeSplice.refresh_vector
