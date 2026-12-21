import ColdStartV13.VisitStackProgramLinearRoutes

namespace ColdStartV13.VisitStackProgramRegularity
open ContinuousLinearMap ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitStackProgramLinearRoutes ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackScaledExtension
open ColdStartV13.VisitStackRawObservedEquation
open scoped ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Reg := WithTop ℕ∞

def smooth (k : Reg) : {n : ℕ}→Program E n→Prop
  | _, .root _ f => ContDiff ℝ k f
  | _, .block P _ _ f => smooth k P ∧ ContDiff ℝ k f

def observedArray {n : ℕ} (P : Program E n) (x : E×Array E n) : Array E n :=
  unpack (chart P (pack x.1 x.2))

theorem correction_reg {n : ℕ} {k : Reg} (P : Program E n) (h : smooth k P) :
    ContDiff ℝ k (readCorrection P) := by
  induction P with
  | root a f =>
    change ContDiff ℝ k (fun z : E×E=>f z-z.2)
    exact h.sub contDiff_snd
  | @block n P a b f ih =>
    obtain ⟨hp,hf⟩ := h
    change ContDiff ℝ k (fun z : Reads E n×(E×(E×E))=> (readCorrection P z.1,f z.2-z.2.2))
    exact ((ih hp).comp contDiff_fst).prodMk ((hf.comp contDiff_snd).sub (contDiff_snd.comp contDiff_snd))

/-- The simultaneous observed-array map itself has the source
regularity. This is obtained from the same block maps used in the
curvature tests, not a surrogate smooth chart. -/
theorem observed_reg {n : ℕ} {k : Reg} (P : Program E n) (h : smooth k P) :
    ContDiff ℝ k (observedArray P) := by
  induction P with
  | root a f =>
    exact h
  | @block n P a b f ih =>
    obtain ⟨hp,hf⟩ := h
    let A := Array E n
    let S := E×E
    let g := fun y : E×(A×S)=>observedArray P (y.1,y.2.1)
    let u := fun y : E×(A×S)=>(y.1,g y)
    have hg : ContDiff ℝ k g := (ih hp).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
    have hu : ContDiff ℝ k u := contDiff_fst.prodMk hg
    have hC := (Center P).contDiff.comp hu
    have hlast := hf.comp (hC.prodMk (contDiff_snd.comp contDiff_snd))
    have he : observedArray (.block P a b f)=(fun y : E×(A×S)=>(g y,f (Center P (u y),y.2.2))) := by
      funext y
      change (unpack (chart P (pack y.1 y.2.1)),
        f (center P (chart P (pack y.1 y.2.1)),y.2.2))=
        (g y,f (Center P (u y),y.2.2))
      rw [packed_chart_split,unpack_pack]
      change (g y,f (center P (pack y.1 (g y)),y.2.2)) = (g y,f (Center P (y.1,g y),y.2.2))
      rw [center_eq]
    rw [he]
    exact hg.prodMk hlast

theorem exact_routed_equation {n : ℕ} (P : Program E n) (y : E×Array E n) :
    observedArray P y=y.2+
      readCorrection P (routed (Lx P) (La P) (Lb P) (observedArray P) y) := by
  unfold routed
  rw [←routed_exact]
  exact original_array_equation P y.1 y.2

/-- Exact vertical test lift on the simultaneous, actual Program.
The triangular factor acts on the output of the preceding rows. -/
theorem actual_vertical_equation {n : ℕ} (P : Program E n) (hP : smooth 1 P)
    (x : E) (a v : Array E n) :
    let J := fderiv ℝ (fun b=>observedArray P (x,b)) a
    let D := fderiv ℝ (readCorrection P) (readInputs P x a (observedArray P (x,a)))
    let w := J v-v
    w=D ((La P+Lb P) v)+(D.comp (Lb P)) w := by
  have hF := (observed_reg P hP).differentiable one_ne_zero
  have hg := (correction_reg P hP).differentiable one_ne_zero
  have h := vertical_equation (Lx P) (La P) (Lb P) _ _ hF hg (exact_routed_equation P) x a v
  dsimp only [routed] at h
  rw [←routed_exact] at h
  exact h

#print axioms observed_reg
#print axioms exact_routed_equation
#print axioms actual_vertical_equation
end
end ColdStartV13.VisitStackProgramRegularity
