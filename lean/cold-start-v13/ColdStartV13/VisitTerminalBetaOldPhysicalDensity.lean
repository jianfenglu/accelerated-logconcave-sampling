import ColdStartV13.VisitTerminalBetaOriginalRowFrame
import ColdStartV13.VisitTerminalFirstProjectionLinearTame

namespace ColdStartV13.VisitTerminalBetaOldPhysicalDensity
open MeasureTheory WithLp ContinuousLinearMap
open ColdStartV13.VisitComplementCoordinates
open ColdStartV13.VisitTerminalComplementLift (vec lift)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.RelativeDeBruijn (densityLaw)
noncomputable section
variable {I J Y : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- The actual old flattened array (including its original G₀ slot)
becomes the exact Y,N and old Haar complement law with the same Tame
analytic density. The one strictly positive normalization constant
belongs to this fixed linear chart and never varies with β. -/
theorem actual (m : Measure (Y×vec (I×J))) [m.IsAddHaarMeasure]
    (μ : Measure (Y×vec (I×J))) (f : Y×vec (I×J)→ℝ)
    (hμ : μ=densityLaw m f) (hf : TameRatio f 1)
    (n e d₀ : vec I) (hn : inner ℝ n n=1) (he : inner ℝ e n=0) (hd : inner ℝ d₀ n=0) :
    let Q := lift (J:=J) n
    ∃ hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ (vec J),
      let K := Complement Q
      let A : (Y×vec (I×J))≃L[ℝ]((Y×vec J)×K) :=
        ((ContinuousLinearEquiv.refl ℝ Y).prodCongr
          ((readCompIsometry Q hQ).toContinuousLinearEquiv.trans
            (WithLp.prodContinuousLinearEquiv 2 ℝ (vec J) K))).trans
          (ContinuousLinearEquiv.prodAssoc ℝ Y (vec J) K).symm
      let Z : K→L[ℝ](vec J×vec J) :=
        ((lift (J:=J) e).adjoint.comp K.subtypeL).prod
          ((lift (J:=J) d₀).adjoint.comp K.subtypeL)
      (∀ x,(A x).1=(x.1,Q.adjoint x.2)) ∧
      (∀ x,Z (A x).2=((lift (J:=J) e).adjoint x.2,(lift (J:=J) d₀).adjoint x.2)) ∧
      ∃ c>0, let g:=fun x=>f (A.symm x)*c
        μ.map A=densityLaw (((volume : Measure Y).prod (volume : Measure (vec J))).prod
          (volume : Measure K)) g ∧ TameRatio g 1 := by
  intro Q
  obtain ⟨hQ,hA,hZ⟩ := VisitTerminalBetaOriginalRowFrame.actual (Y:=Y) (J:=J) n e d₀ hn he hd
  let K := Complement Q
  let A : (Y×vec (I×J))≃L[ℝ]((Y×vec J)×K) :=
    ((ContinuousLinearEquiv.refl ℝ Y).prodCongr
      ((readCompIsometry Q hQ).toContinuousLinearEquiv.trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ (vec J) K))).trans
      (ContinuousLinearEquiv.prodAssoc ℝ Y (vec J) K).symm
  let m₁ := (volume : Measure Y).prod (volume : Measure (vec J))
  let : m₁.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure (volume : Measure Y) (volume : Measure (vec J))
  let μ₀ := m₁.prod (volume : Measure K)
  let : μ₀.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure m₁ (volume : Measure K)
  obtain ⟨c,hc,hLaw,hT⟩ := VisitTerminalFirstProjectionLinearTame.linear m μ₀ A f hf
  refine ⟨hQ,hA,hZ,c,hc,?_ ,hT⟩
  change μ.map A=densityLaw μ₀ _
  rw [hμ]
  exact hLaw

end
end ColdStartV13.VisitTerminalBetaOldPhysicalDensity
#print axioms ColdStartV13.VisitTerminalBetaOldPhysicalDensity.actual
