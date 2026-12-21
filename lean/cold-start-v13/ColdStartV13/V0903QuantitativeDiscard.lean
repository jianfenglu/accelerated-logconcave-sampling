import ColdStartV13.VisitTerminalFirstProjectionPaddedActual
import ColdStartV13.StandardAxiomAudit

/-! The upper projected KL is paid by the *error* component of the
actual array score. Subtracting the retained, potentially large,
momentum score is exact even if the complementary space is trivial. -/
namespace ColdStartV13.V0903QuantitativeDiscard
open Set Real MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap WithLp
open GibbsCurvature VisitComplementCoordinates VisitTerminalPaddedFrame VisitTerminalRankLift
open VisitTerminalComplementLift (vec lift twoLift)
open VisitTerminalFirstProjectionPaddedActual (Raw Space)
open RelativeDeBruijn (densityLaw)
open scoped ENNReal ContDiff
noncomputable section

/-- A retained linear form is identically zero on the actual kernel;
there is no unnecessary L² bound on the normalized z mark. -/
theorem restrict {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (Q : A→L[ℝ]B) (a : A→L[ℝ]ℝ) (u : B→L[ℝ]ℝ) :
    ‖u.comp Q.adjoint.ker.subtypeL‖≤‖u-a.comp Q.adjoint‖ := by
  let K := Q.adjoint.ker
  have h : u.comp K.subtypeL=(u-a.comp Q.adjoint).comp K.subtypeL := by
    ext w
    change u w.val=u w.val-a (Q.adjoint w.val)
    rw [show Q.adjoint w.val=0 from w.property,map_zero,sub_zero]
  rw [h]
  exact ((u-a.comp Q.adjoint).opNorm_comp_le K.subtypeL).trans
    (mul_le_of_le_one_right (norm_nonneg _) K.norm_subtypeL_le)

theorem first {m d : ℕ} (η : Fin m→ℝ) (i : Fin m) (hη : ∑j,(η j)^2≤1/128)
    {p : ℝ} (hp : 10≤p) (P : Measure (Space d×Raw m d)) [IsProbabilityMeasure P]
    (f : Space d×Raw m d→ℝ) (hf : ContDiff ℝ 1 f) (hfP : ∀z,0<f z)
    (hP : P=densityLaw ((volume : Measure (Space d)).prod (volume : Measure (Raw m d))) f)
    {a₀ a : ℝ} (ha₀ : 0≤a₀) (ha : 0<a) (hUp : ∀z,f z≤a₀*exp (-a*‖z‖^2))
    (V : Space d→ℝ) (hV : ContDiff ℝ 1 V) (hI : Integrable (fun y=>exp (-V y)) volume)
    (Z : Space d×Raw m d→Space d) :
    let n := ncol η i
    let v := (gain p)⁻¹ • L (ldir η) p ((rho η)⁻¹^2) (act η)
    let Q := twoLift (J:=Fin d) n v
    let M := P.map (fun z:Space d×Raw m d=>(z.1,(lift n).adjoint z.2,(lift v).adjoint z.2))
    let T := klDiv P ((gibbs V).prod (stdGaussian (Raw m d)))
    let H := klDiv M ((gibbs V).prod ((stdGaussian (Space d)).prod (stdGaussian (Space d))))
    let bare := fun z:Space d×Raw m d=>fderiv ℝ (fun w=>log (f (z.1,w))+(1/2)*‖w‖^2) z.2
    let rest := fun z=>bare z-(innerSL ℝ (WithLp.toLp 2 ((0:Space d),Z z))).comp Q.adjoint
    T≠⊤ → H≠⊤ ∧ 0≤T.toReal-H.toReal ∧
      ENNReal.ofReal (T.toReal-H.toReal)≤ENNReal.ofReal (1/2)*(∫⁻z,ENNReal.ofReal (‖rest z‖^2) ∂P) := by
  intro n v Q M T H bare rest hT
  obtain ⟨D,h,hb⟩ := VisitTerminalFirstProjectionPaddedActual.actual η i hη hp P f hf hfP hP ha₀ ha hUp V hV hI
  change T=H+D at h
  obtain ⟨hH,hD⟩ := ENNReal.add_ne_top.mp (h ▸ hT)
  have e : T.toReal-H.toReal=D.toReal := by rw [h,ENNReal.toReal_add hH hD];ring
  rw [e,ENNReal.ofReal_toReal hD]
  refine ⟨hH,ENNReal.toReal_nonneg,hb.trans (mul_le_mul' le_rfl (lintegral_mono (fun z=>?_)))⟩
  change ENNReal.ofReal (‖(bare z).comp Q.adjoint.ker.subtypeL‖^2)≤ENNReal.ofReal (‖rest z‖^2)
  have point:‖(bare z).comp Q.adjoint.ker.subtypeL‖≤‖rest z‖:=
    restrict Q (innerSL ℝ (WithLp.toLp 2 ((0:Space d),Z z))) (bare z)
  exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (by positivity) (by positivity)).2 point)

end
end ColdStartV13.V0903QuantitativeDiscard
#assert_standard_axioms ColdStartV13.V0903QuantitativeDiscard.restrict
#assert_standard_axioms ColdStartV13.V0903QuantitativeDiscard.first
