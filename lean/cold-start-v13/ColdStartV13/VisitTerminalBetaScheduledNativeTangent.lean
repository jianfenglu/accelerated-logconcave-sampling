import ColdStartV13.VisitTerminalBetaFullNativeB0Original
import ColdStartV13.VisitTerminalBetaOriginalNativeCompactTangent
import ColdStartV13.VisitTerminalPaddedFrame

namespace ColdStartV13.VisitTerminalBetaScheduledNativeTangent
open Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNativeAncestralDensity (State vol reindex)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitReducedInitialRow (paddedRows paddedCoeff paddedCoeff_mass)
open ColdStartV13.VisitActualMixedGainTape (paddedRows_length)
open ColdStartV13.VisitReducedArrayGainGeometry (reduced reduced_mass)
open ColdStartV13.VisitTerminalUnitTaggedDensity (inputLaw)
open ColdStartV13.VisitTerminalPaddedFrame (act ldir ncol rho dirs)
open ColdStartV13.VisitTerminalBetaFullNativeB0Law (X)
open ColdStartV13.VisitTerminalComplementLift (lift)
open ColdStartV13.VisitTerminalBetaFlatWeakFrame (read)
open ColdStartV13.VisitTerminalBetaRowNormal (betaPath)
open ColdStartV13.VisitTerminalBetaFlatWeakVectorField (field)
open ColdStartV13.VisitComplementCoordinates (Complement)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open ColdStartV13.VisitTerminalBetaGaussianJet (var varDeriv rate)
open ColdStartV13.VisitTerminalBetaGaussianDensityJet (density)
open scoped ENNReal
noncomputable section
variable {p d : ℕ} {q L : ℝ}

/-- Original terminal scheduled source specializes the signed Haar
compact weak equation. The tape is exactly the tagged old β=1 tree
and the two native Gaussians G₀,G, with all coefficients the original
deterministic reductions of that same realised history. -/
theorem actual
    (F : ComparisonTableTree.Frame p q L (Space d))
    (depth : ℕ) (ξ : ℝ) (history : ℕ→ℝ×ℝ) (jstep time nw : ℕ)
    (hp : 1≤p) (g₁ g₂ : ℝ) (paths : Fin nw→List (Edge p))
    (ζ : Fin (paddedRows p (depth+1) nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1)
    (C : State d ((physicalCount p depth+nw)+1) ≃ State d ((physicalCount p depth+nw)+1))
    (f : State d ((physicalCount p depth+nw)+1)→ℝ) (hf : ContDiff ℝ 2 f)
    (hf₀ : ∀x,0<f x) (ht : TameRatio f 1) :
    let E := X d
    let m := physicalCount p depth+nw
    let hcount : (paddedRows p (depth+1) nw g₁ g₂).length=m :=
      paddedRows_length p (depth+1) nw g₁ g₂
    let hh := congrArg (·+1) hcount
    let μ := reindex hh (inputLaw F depth ξ history jstep (depth+1) nw time g₁ g₂ paths ζ)
    let B := (μ.map C).prod (stdGaussian E)
    let J := ColdStartV13.VisitTerminalBPPaddedMomentum.New m d
    let μ₀ := B.map (VisitTerminalBetaFullNativeB0Law.pack m d)
    let P := μ₀.prod (stdGaussian E)
    let η : Fin m→ℝ := fun i=>reduced (paddedCoeff p (depth+1) nw g₁ g₂) ζ (i.cast hcount.symm)
    let i : Fin m := ⟨0,by dsimp [m,physicalCount];omega⟩
    let n := ncol η i
    let e := act η
    let l := ldir η
    let χ := (rho η)⁻¹ ^ 2
    let Q := lift (J:=Fin d) n
    let k : ℝ := -(Module.finrank ℝ E : ℝ)/2
    let K := ((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E
    let T := fun b=>read (Y:=E) (J:=Fin d) n (betaPath e (e-l) b)
    IsProbabilityMeasure (μ.map C) →
    (μ.map C=densityLaw (vol d (m+1)) f) →
    ∃ f₀ : E×J→ℝ, TameRatio f₀ 1 ∧ ContDiff ℝ 2 f₀ ∧ (∀x,0<f₀ x) ∧
      μ₀=densityLaw ((volume : Measure E).prod (volume : Measure J)) f₀ ∧
    ∃ g : (E×E)×Complement Q→ℝ, ∃ Z : Complement Q→L[ℝ](E×E), TameRatio g 1 ∧
      let ρ := fun t (w : (E×E)×E)=>∫ y,density k K χ t (Z y) w.2*g (w.1,y) ∂volume
      let δ := fun t (w : (E×E)×E)=>∫ y,density k K χ t (Z y) w.2*
        (rate χ t (Z y) w.2+k*varDeriv χ t/(var χ t))*g (w.1,y) ∂volume
      let mc := ((volume : Measure E).prod volume).prod volume
      let W := fun b (x : (E×J)×E)=>field f₀ x l-(b^2)⁻¹ • field f₀ x (e-l)
      ∀ b:ℝ,b≠0→0<var χ b →
        P.map (T b)=densityLaw mc (ρ b) ∧
        ∀φ : (E×E)×E→ℝ,ContDiff ℝ 2 φ → HasCompactSupport φ →
          (∫ w,φ w*δ b w ∂mc)=(∫ x,fderiv ℝ φ (T b x)
            ((0,0),P[W b|(inferInstance : MeasurableSpace ((E×E)×E)).comap (T b)] x) ∂P) := by
  intro E m hcount hh μ B J μ₀ P η i n e l χ Q k K T hProb hOld
  let : IsProbabilityMeasure (μ.map C) := hProb
  let Pack := VisitTerminalBetaFullNativeB0Law.pack m d
  let : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff Pack.continuous.measurable.aemeasurable).2 inferInstance
  have hη : (∑i,(η i)^2)≤1/128 := by
    have heq : (∑i,(η i)^2)=∑j,(reduced (paddedCoeff p (depth+1) nw g₁ g₂) ζ j)^2 :=
      Fintype.sum_equiv (finCongr hcount.symm) _ _ (fun _=>rfl)
    rw [heq]
    exact (reduced_mass _ ζ hζ₀ hζ₁).trans (paddedCoeff_mass p (depth+1) nw hp g₁ g₂)
  obtain ⟨hee,hll,hle,hln,hen,hn,_,_⟩ := dirs η i hη
  have hel : inner ℝ e l=1 := (real_inner_comm l e).trans hle
  have hed : inner ℝ e (e-l)=0 := by rw [inner_sub_right,hee,hel,sub_self]
  have hdd : inner ℝ (e-l) (e-l)=χ := by
    have hee' : inner ℝ e e=1 := hee
    have hll' : inner ℝ l l=1+χ := hll
    have hle' : inner ℝ l e=1 := hle
    simp only [inner_sub_left,inner_sub_right,hee',hll',hle',hel]
    ring
  obtain ⟨f₀,hLaw,hC,hP,hT⟩ :=
    VisitTerminalBetaFullNativeB0Original.actual F depth ξ history jstep time nw g₁ g₂ paths ζ C f hf hf₀ ht hOld
  let ν := (volume : Measure E).prod (volume : Measure J)
  let : ν.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : IsProbabilityMeasure (densityLaw ν f₀) :=
    hLaw ▸ (inferInstance : IsProbabilityMeasure μ₀)
  have hν : HasGaussianMass ν :=
    VisitTerminalBetaGaussianMassMeasure.prod _ _ VisitTerminalBetaGaussianMassMeasure.haar
      VisitTerminalBetaGaussianMassMeasure.haar
  refine ⟨f₀,hT,hC,hP,hLaw,?_⟩
  have hTape : P=(densityLaw ν f₀).prod (stdGaussian E) :=
    congrArg (fun μ : Measure (E×J)=>μ.prod (stdGaussian E)) hLaw
  rw [hTape]
  exact VisitTerminalBetaOriginalNativeCompactTangent.actual ν hν f₀ hT hP
    n l e χ hn hen hln hee hdd hed

end
end ColdStartV13.VisitTerminalBetaScheduledNativeTangent
#print axioms ColdStartV13.VisitTerminalBetaScheduledNativeTangent.actual
