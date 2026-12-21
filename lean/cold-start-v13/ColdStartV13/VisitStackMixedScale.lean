import ColdStartV13.VisitStackScaleConjugacy

namespace ColdStartV13.VisitStackMixedScale
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackScaledExtension
open ColdStartV13.VisitStackDisplacement
open scoped NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Displacement in the original output units, regarded as a function
of the radius-scaled input. No inverse radius is charged on output. -/
def mixedDisp : {n : ℕ}→Radii n→Program E n→Tape E n→Tape E n
  | _, .root, .root _ f => fun z=>(0,f z-z.2)
  | _, .append R r _, .block P _ _ f => fun z=>
      (mixedDisp R P z.1,
        f (center (scaled R P) (chart (scaled R P) z.1), r⁻¹ • z.2)-r⁻¹ • z.2)

def mixedBlocks (B : NNReal) : {n : ℕ}→Radii n→Program E n→Prop
  | _, .root, .root _ f => LipschitzWith B (fun z=>f z-z.2)
  | _, .append R r _, .block P _ _ f => mixedBlocks B R P ∧
      LipschitzWith B (fun z : E×(E×E)=>f (z.1,r⁻¹ • z.2)-r⁻¹ • z.2)

theorem mixed_exact {n : ℕ} (R : Radii n) (P : Program E n) (a : Tape E n) :
    mixedDisp R P (scaleTape R a)=displacement (chart P) a := by
  induction R with
  | root =>
    cases P
    exact Prod.ext (sub_self a.1).symm rfl
  | append R r hr ih =>
    cases P with
    | block P b c f =>
      change (mixedDisp R P (scaleTape R a.1),
        f (center (scaled R P) (chart (scaled R P) (scaleTape R a.1)),
          r⁻¹ • (r • a.2))-r⁻¹ • (r • a.2)) =
        (displacement (chart P) a.1,f (center P (chart P a.1),a.2)-a.2)
      rw [ih, (center_and_chart_conjugate R P).2,
        (center_and_chart_conjugate R P).1,inv_smul_smul₀ hr.ne']

/-- Combining the per-block original-output bound with the genuine
scaled ancestor chart costs one affine row factor and one common
inverse-free smallness factor, never a reciprocal smallest radius. -/
theorem uniform_mixed {n N : ℕ} (R : Radii n) (P : Program E n) (hn : n≤N)
    {B T : NNReal} (hW : weightsOk (scaled R P)) (hB : smallBlocks B (scaled R P))
    (hM : mixedBlocks B R P) (hT : T≤1) (hBT : B≤T)
    (hPrice : B*(2*(2+2*(N:NNReal)))≤T) :
    LipschitzWith T (mixedDisp R P) := by
  induction R with
  | root =>
    cases P with
    | root a f =>
      change LipschitzWith B (fun z : E×E=>f z-z.2) at hM
      change LipschitzWith T (fun z : E×E=>(0,f z-z.2))
      apply ((LipschitzWith.const (0:E)).prodMk hM).weaken
      simpa only [max_eq_right (show 0≤B from zero_le)] using hBT
  | @append n R r hr ih =>
    cases P with
    | block P b c f =>
      obtain ⟨hW',_,_⟩ := hW
      obtain ⟨hB',_⟩ := hB
      obtain ⟨hM',hf⟩ := hM
      have hN : n≤N := by omega
      have hl := ih P hN hW' hB' hM'
      have hs := uniform_prefix (scaled R P) hN hW' hB' hT hBT hPrice
      have hc := center_affine_price (scaled R P) hW'
      have hd := LipschitzWith.id.add hs
      have hEq : (fun z=>z+displacement (chart (scaled R P)) z)=chart (scaled R P) := by
        funext z
        unfold displacement
        abel
      change LipschitzWith (1+T) (fun z=>z+displacement (chart (scaled R P)) z) at hd
      rw [hEq] at hd
      have hD : LipschitzWith 2 (chart (scaled R P)) :=
        hd.weaken (by simpa only [one_add_one_eq_two] using add_le_add (le_refl (1:NNReal)) hT)
      have hcast : (n:NNReal)≤(N:NNReal) := by exact_mod_cast hN
      let C := 2*(2+2*(N:NNReal))
      have hC1 : (1:NNReal)≤C := by
        have h0 : (1:NNReal)≤2+2*(N:NNReal) :=
          (show (1:NNReal)≤2 by norm_num).trans (le_add_of_nonneg_right zero_le)
        exact (show (1:NNReal)≤2 by norm_num).trans (le_mul_of_one_le_right zero_le h0)
      have hC : LipschitzWith C
          (fun z : Tape E n × (E×E)=> center (scaled R P) (chart (scaled R P) z.1)) := by
        have hh := (hc.comp hD).comp (LipschitzWith.prod_fst (α:=Tape E n) (β:=E×E))
        apply hh.weaken
        simp only [mul_one,C]
        rw [mul_comm (2+2*(n:NNReal)) 2]
        gcongr
      have hh := hC.prodMk ((LipschitzWith.prod_snd (α:=Tape E n) (β:=E×E)).weaken hC1)
      have hf' := hf.comp (hh.weaken (by rw [max_self]))
      have hf'' := hf'.weaken hPrice
      change LipschitzWith T (fun z : Tape E n × (E×E)=>
        (mixedDisp R P z.1, f (center (scaled R P) (chart (scaled R P) z.1),r⁻¹ • z.2)-r⁻¹ • z.2))
      have hleft : LipschitzWith T (fun z : Tape E n × (E×E)=>mixedDisp R P z.1) := by
        change LipschitzWith T (mixedDisp R P ∘ (Prod.fst : Tape E n × (E×E)→Tape E n))
        simpa only [mul_one] using
          hl.comp (LipschitzWith.prod_fst (α:=Tape E n) (β:=E×E))
      exact (hleft.prodMk hf'').weaken (max_le le_rfl le_rfl)


#print axioms mixed_exact
#print axioms uniform_mixed
end
end ColdStartV13.VisitStackMixedScale
