import ColdStartV13.VisitTerminalNativeUpperPhysical

namespace ColdStartV13.VisitStackAuxiliaryBPSpareProjection
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open ColdStartV13.VisitTerminalNativeUpperScores ColdStartV13.VisitTerminalUpperPhysicalMarks
open ColdStartV13.RelativeDeBruijn
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]
local notation "Y(" m ")" => E×(Fin m→E)
local notation "X(" m ")" => (E×(Fin m→E))×E

/-- At the true upper B_p law the old normalized spare (ldir) mark
projects to the new spare derivative divided by rβ=ρσ. This is the
literal zβ, not a different fitted score or an absolute momentum. -/
theorem actual {m : ℕ} (m₀ : Measure (X(m))) [m₀.IsAddHaarMeasure]
    (P Q : X(m)→ℝ) (hP : ContDiff ℝ 2 P) (pP : ∀x,0<P x)
    (hQ : ContDiff ℝ 2 Q) (pQ : ∀x,0<Q x) [IsProbabilityMeasure (densityLaw m₀ P)]
    (ρ σ τ : ℝ) (hρ : ρ≠0) (hσ : σ≠0) (hστ : σ^2+τ^2=1) (q : E)
    (hLaw : ((densityLaw m₀ P).prod (stdGaussian E)).map (read σ τ)=densityLaw m₀ Q)
    (iF : Integrable (z P ρ q) (densityLaw m₀ P))
    (iG : Integrable (z Q (ρ*σ) q) (densityLaw m₀ Q))
    (iB : Integrable (fun y : X(m)=>⟪y.2,(ρ*σ)⁻¹ • q⟫_ℝ) (densityLaw m₀ Q)) :
    let μ := (densityLaw m₀ P).prod (stdGaussian E)
    μ[(fun a : X(m)×E=>z P ρ q a.1)|(inferInstance : MeasurableSpace (X(m))).comap (read σ τ)]=ᵐ[μ]
      (fun a=>z Q (ρ*σ) q (read σ τ a)) := by
  intro μ
  let B : Y(m)→ℝ := fun _=>0
  let w : E := (ρ*σ)⁻¹ • q
  have hw : σ • w=ρ⁻¹ • q := by
    rw [show w=(ρ*σ)⁻¹ • q from rfl,smul_smul,show σ*(ρ*σ)⁻¹=ρ⁻¹ by field_simp]
  have hz (G : X(m)→ℝ) (r : ℝ) (x : X(m)) :
      up G B 0 (r⁻¹ • q) x=z G r q x := by
    have he : ((0:Y(m)),r⁻¹ • q)=r⁻¹ • ((0:Y(m)),q) := by simp
    unfold up z B
    rw [he,map_smul,smul_eq_mul,real_inner_smul_right,mul_add]
    ring
  have hOld : old P B 0 w σ=z P ρ q := by
    funext x
    change up P B 0 (σ • w) x=_
    rw [hw,hz]
  have hNew : up Q B 0 w=z Q (ρ*σ) q := funext (hz Q (ρ*σ))
  have iB' : Integrable (fun y : X(m)=>B y.1+inner ℝ y.2 w) (densityLaw m₀ Q) := by
    simpa only [B,w,zero_add] using iB
  have HH := projected m₀ P Q hP pP hQ pQ σ τ hστ B measurable_const 0 w hLaw
    (hOld.symm ▸ iF) (hNew.symm ▸ iG) iB'
  simpa only [hOld,hNew] using HH

end
end ColdStartV13.VisitStackAuxiliaryBPSpareProjection
#print axioms ColdStartV13.VisitStackAuxiliaryBPSpareProjection.actual
