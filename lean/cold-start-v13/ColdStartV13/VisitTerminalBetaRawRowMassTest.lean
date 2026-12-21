import ColdStartV13.VisitTerminalBetaAffineGaussianLaw
import ColdStartV13.VisitTerminalBetaGaussianDensityJet

namespace ColdStartV13.VisitTerminalBetaRawRowMassTest
open Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalBetaGaussianDensityJet (density)
open ColdStartV13.VisitTerminalBetaGaussianJet (center var weight)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal
noncomputable section

variable {S A E : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Test the original moving diagonal observation jointly with the
unchanged retained side, under the literal old density times the one
fresh standard Gaussian. No normalized conditional law is selected. -/
theorem actual (ν : Measure S) (m : Measure A) [SFinite m]
    (f : S×A→ℝ) (hf : Measurable f) (hf₀ : ∀ x,0≤f x)
    (Z : A→E×E) (hZ : Measurable Z) (χ b : ℝ) (hv : 0<var χ b)
    (φ : S×E→ℝ≥0∞) (hφ : Measurable φ) :
    let k : ℝ := -(Module.finrank ℝ E : ℝ)/2
    let C := ((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ E
    let T := fun z : (S×A)×E=>(z.1.1,center (Z z.1.2) b+sqrt (var χ b) • z.2)
    let P := (densityLaw (ν.prod m) f).prod (stdGaussian E)
    (∫⁻ w,φ w ∂P.map T) =
      ∫⁻ w : S×E,(∫⁻ y,ENNReal.ofReal (f (w.1,y)*density k C χ b (Z y) w.2) ∂m)*
        φ w ∂ν.prod (volume : Measure E) := by
  intro k C T P
  let G := fun z : A×E=>density k C χ b (Z z.1) z.2
  have hG : Measurable G := by
    have hQ : Measurable (fun z : A×E=>Z z.1) := hZ.comp measurable_fst
    dsimp [G,density,weight,center,VisitTerminalBetaReadVelocity.row]
    fun_prop
  have hT : Measurable T := by
    have hQ : Measurable (fun z : (S×A)×E=>Z z.1.2) :=
      hZ.comp (measurable_snd.comp measurable_fst)
    dsimp [T,center,VisitTerminalBetaReadVelocity.row]
    fun_prop
  have hF (s : S) : Measurable (fun yo : A×E=>
      ENNReal.ofReal (f (s,yo.1))* (ENNReal.ofReal (G yo)*φ (s,yo.2))) := by
    exact ((hf.comp (measurable_const.prodMk measurable_fst)).ennreal_ofReal).mul
      (hG.ennreal_ofReal.mul (hφ.comp (measurable_const.prodMk measurable_snd)))
  have hφT : Measurable (fun x=>φ (T x)) := hφ.comp hT
  rw [lintegral_map hφ hT]
  change (∫⁻ w,φ (T w) ∂(densityLaw (ν.prod m) f).prod (stdGaussian E))=_
  rw [lintegral_prod _ hφT.aemeasurable]
  unfold densityLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal hφT.lintegral_prod_right']
  rw [lintegral_prod _ (hf.ennreal_ofReal.mul hφT.lintegral_prod_right').aemeasurable]
  have hRow (s : S) (y : A) :
      (∫⁻ z,φ (T ((s,y),z)) ∂stdGaussian E)=
        ∫⁻ o,ENNReal.ofReal (G (y,o))*φ (s,o) ∂volume := by
    let H := fun z:E=>center (Z y) b+sqrt (var χ b) • z
    have hH : Measurable H := by dsimp [H];fun_prop
    have hφs : Measurable (fun o:E=>φ (s,o)) :=
      hφ.comp (measurable_const.prodMk measurable_id)
    change ∫⁻ z,φ (s,H z) ∂stdGaussian E=_
    rw [←lintegral_map hφs hH,VisitTerminalBetaAffineGaussianLaw.actual (center (Z y) b) hv]
    exact lintegral_withDensity_eq_lintegral_mul _ (hG.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal hφs
  have hInner : Measurable (fun w : S×E=>∫⁻ y,
      ENNReal.ofReal (f (w.1,y)*density k C χ b (Z y) w.2) ∂m) := by
    have hF : Measurable (fun z : (S×E)×A=>f (z.1.1,z.2)) :=
      hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hG₀ : Measurable (fun z : (S×E)×A=>G (z.2,z.1.2)) :=
      hG.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact (hF.mul hG₀).ennreal_ofReal.lintegral_prod_right'
  let H := fun w : S×E=>(∫⁻ y,ENNReal.ofReal (f (w.1,y)*G (y,w.2)) ∂m)*φ w
  have hH : Measurable H := hInner.mul hφ
  change _=(∫⁻ w,H w ∂ν.prod (volume : Measure E))
  rw [lintegral_prod H hH.aemeasurable]
  apply lintegral_congr
  intro s
  change (∫⁻ y,ENNReal.ofReal (f (s,y))*(∫⁻z,φ (T ((s,y),z)) ∂stdGaussian E) ∂m)=_
  calc
    _ = ∫⁻ y,∫⁻ o : E,ENNReal.ofReal (f (s,y))*(ENNReal.ofReal (G (y,o))*φ (s,o)) ∂volume ∂m := by
      apply lintegral_congr
      intro y
      have hm : Measurable (fun o:E=>ENNReal.ofReal (G (y,o))*φ (s,o)) :=
        (hG.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.mul
          (hφ.comp (measurable_const.prodMk measurable_id))
      rw [hRow s y,lintegral_const_mul _ hm]
    _ = ∫⁻ o : E,∫⁻y,ENNReal.ofReal (f (s,y))*(ENNReal.ofReal (G (y,o))*φ (s,o)) ∂m ∂volume :=
      lintegral_lintegral_swap (hF s).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro o
      have hm : Measurable (fun y:A=>ENNReal.ofReal (f (s,y)*G (y,o))) :=
        ((hf.comp (measurable_const.prodMk measurable_id)).mul
          (hG.comp (measurable_id.prodMk measurable_const))).ennreal_ofReal
      change _=(∫⁻ y,ENNReal.ofReal (f (s,y)*G (y,o)) ∂m)*φ (s,o)
      rw [←lintegral_mul_const _ hm]
      apply lintegral_congr
      intro y
      rw [ENNReal.ofReal_mul (hf₀ (s,y)),mul_assoc]

end
end ColdStartV13.VisitTerminalBetaRawRowMassTest
#print axioms ColdStartV13.VisitTerminalBetaRawRowMassTest.actual
