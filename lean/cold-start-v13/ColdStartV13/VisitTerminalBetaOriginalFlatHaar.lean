import ColdStartV13.VisitTerminalBetaOldPhysicalDensity
import ColdStartV13.VisitTerminalBetaTameHaarMarginal

namespace ColdStartV13.VisitTerminalBetaOriginalFlatHaar
open Real MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp
open ColdStartV13.VisitComplementCoordinates
open ColdStartV13.VisitTerminalComplementLift (vec lift)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitTerminalBetaGaussianJet (center var varDeriv rate)
open ColdStartV13.VisitTerminalBetaGaussianDensityJet (density)
noncomputable section
variable {I J Y : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- Fixed actual original full unit array, exact retained N, exact
old e,d₀ rows, and the original fresh G. A single β-independent old
Haar chart supplies the same normalized positive moving density
at all finite admissible β, and its literal Gaussian time tangent. -/
theorem actual (m : Measure (Y×vec (I×J))) [m.IsAddHaarMeasure]
    (μ : Measure (Y×vec (I×J))) [IsProbabilityMeasure μ]
    (f : Y×vec (I×J)→ℝ) (hμ : μ=densityLaw m f) (hf : TameRatio f 1)
    (n e d₀ : vec I) (hn : inner ℝ n n=1) (he : inner ℝ e n=0) (hd : inner ℝ d₀ n=0)
    (χ : ℝ) :
    let Q := lift (J:=J) n
    let E := vec J
    let k : ℝ := -(Module.finrank ℝ E : ℝ)/2
    let C := ((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E
    let P := μ.prod (stdGaussian E)
    let O := fun b (x : (Y×vec (I×J))×E)=>
      ((x.1.1,Q.adjoint x.1.2),center ((lift (J:=J) e).adjoint x.1.2,
        (lift (J:=J) d₀).adjoint x.1.2) b+sqrt (var χ b) • x.2)
    ∃ g : (Y×E)×Complement Q→ℝ, ∃ Z : Complement Q→L[ℝ](E×E), TameRatio g 1 ∧
      let F := fun t (w : (Y×E)×E)=>∫ y,density k C χ t (Z y) w.2*g (w.1,y) ∂volume
      let D := fun t (w : (Y×E)×E)=>∫ y,density k C χ t (Z y) w.2*
        (rate χ t (Z y) w.2+k*varDeriv χ t/(var χ t))*g (w.1,y) ∂volume
      ∀ b:ℝ,b≠0→0<var χ b →
        P.map (O b)=densityLaw (((volume : Measure Y).prod volume).prod volume) (F b) ∧
          ∀ w,HasDerivAt (fun t=>F t w) (D b w) b := by
  intro Q E k C P O
  obtain ⟨hQ,hRead,hRows,c,hc,hLaw,hT⟩ :=
    VisitTerminalBetaOldPhysicalDensity.actual m μ f hμ hf n e d₀ hn he hd
  let K := Complement Q
  let A : (Y×vec (I×J))≃L[ℝ]((Y×E)×K) :=
    ((ContinuousLinearEquiv.refl ℝ Y).prodCongr
      ((readCompIsometry Q hQ).toContinuousLinearEquiv.trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ E K))).trans
      (ContinuousLinearEquiv.prodAssoc ℝ Y E K).symm
  let Z : K→L[ℝ](E×E) :=
    ((lift (J:=J) e).adjoint.comp K.subtypeL).prod
      ((lift (J:=J) d₀).adjoint.comp K.subtypeL)
  let g := fun x : (Y×E)×K=>f (A.symm x)*c
  refine ⟨g,Z,hT,?_⟩
  intro F D b hb hv
  let T := fun z : ((Y×E)×K)×E=>(z.1.1,center (Z z.1.2) b+sqrt (var χ b) • z.2)
  have hT' : Measurable T := by dsimp [T,center,VisitTerminalBetaReadVelocity.row]; fun_prop
  have hO : O b=T ∘ Prod.map A (id:E→E) := by
    funext x
    change ((x.1.1,Q.adjoint x.1.2),center ((lift (J:=J) e).adjoint x.1.2,
      (lift (J:=J) d₀).adjoint x.1.2) b+sqrt (var χ b) • x.2)=
        ((A x.1).1,center (Z (A x.1).2) b+sqrt (var χ b) • x.2)
    rw [hRead,hRows]
  have hM : P.map (O b)=((μ.map A).prod (stdGaussian E)).map T := by
    rw [hO,←Measure.map_map hT' (A.continuous.measurable.prodMap measurable_id),
      ←Measure.map_prod_map _ _ A.continuous.measurable measurable_id,Measure.map_id]
  have hG := VisitTerminalBetaTameHaarMarginal.actual ((volume : Measure Y).prod (volume : Measure E))
    g hT Z χ hb hv
  refine ⟨hM.trans ?_,hG.2⟩
  rw [show μ.map A=densityLaw (((volume : Measure Y).prod (volume : Measure E)).prod volume) g from hLaw]
  exact hG.1

end
end ColdStartV13.VisitTerminalBetaOriginalFlatHaar
#print axioms ColdStartV13.VisitTerminalBetaOriginalFlatHaar.actual
