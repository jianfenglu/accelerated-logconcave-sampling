import ColdStartV13.VisitStackScaledPath

namespace ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackScaledExtension
open ColdStartV13.VisitStackScaledPath
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

inductive Radii : ℕ→Type
  | root : Radii 0
  | append {n : ℕ} (l : Radii n) (r : ℝ) (hr : 0<r) : Radii (n+1)

/-- Scale each local pair by its own original physical radius, keeping
X and the initial Gaussian row on their original scales. -/
def scaleTape : {n : ℕ}→Radii n→Tape E n→Tape E n
  | _, .root => id
  | _, .append l r _ => fun z=>(scaleTape l z.1,r • z.2)

def scaled : {n : ℕ}→Radii n→Program E n→Program E n
  | _, .root, .root a f => .root a f
  | _, .append l r _, .block s a b f =>
      .block (scaled l s) (a/r) (b/r) (fun z=>r • f (z.1,r⁻¹ • z.2))

/-- The scaled center evaluates to the unchanged actual center on the
scaled tape, and the entire scaled chart is conjugate to the literal
unscaled chronological chart. -/
theorem center_and_chart_conjugate {n : ℕ} (l : Radii n) (s : Program E n) :
    (∀ z, center (scaled l s) (scaleTape l z)=center s z) ∧
      ∀ z,chart (scaled l s) (scaleTape l z)=scaleTape l (chart s z) := by
  induction l with
  | root =>
    cases s
    exact ⟨fun _=>rfl,fun _=>rfl⟩
  | append l r hr ih =>
    cases s with
    | block s a b f =>
      obtain ⟨hc,hp⟩ := ih s
      constructor
      · intro z
        change center (scaled l s) (scaleTape l z.1) + (a/r) • (r • z.2.1)
             + (b/r) • (r • z.2.2) = center s z.1+a • z.2.1+b • z.2.2
        rw [hc,smul_smul,smul_smul,div_mul_cancel₀ a hr.ne',div_mul_cancel₀ b hr.ne']
      · intro z
        change (chart (scaled l s) (scaleTape l z.1),
              r • f (center (scaled l s) (chart (scaled l s) (scaleTape l z.1)), r⁻¹ • (r • z.2))) =
            (scaleTape l (chart s z.1),r • f (center s (chart s z.1),z.2))
        rw [hp,hc,inv_smul_smul₀ hr.ne']

#print axioms center_and_chart_conjugate
end
end ColdStartV13.VisitStackScaleConjugacy
