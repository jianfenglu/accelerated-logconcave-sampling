import ColdStartV13.V0903QuantitativeDiscard
import ColdStartV13.V0903QuantitativeOrthogonal
import ColdStartV13.V0903QuantitativePaddedLaw
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! First projection: the discarded Fisher of the rotated padded bank
is paid by the native finite-p residual E alone, not by the full score. -/
namespace ColdStartV13.V0903QuantitativePaddedKL
open MeasureTheory ProbabilityTheory InformationTheory Real WithLp ContinuousLinearMap
open VisitTerminalPaddedFrame
open VisitTerminalBPPaddedMomentum (Old New)
open VisitTerminalBetaFullNativeB0Law (X B S)
open VisitTerminalSpareRotation (r u v numeric)
open VisitTerminalComplementLift (lift twoLift)
open VisitTerminalRankLift (L gain)
open VisitSubarrayCoordinates (spareCompletion)
open VisitSparePhysical (spareGain observedColumn)
open V0903QuantitativeRotation (upperColumn)
open VisitFiniteGaussianProjection (TameRatio)
open GibbsCurvature
open RelativeDeBruijn (densityLaw)
open scoped ENNReal
noncomputable section
variable {m d : ℕ}

/-- The canonical isometry from the selected observed old slots and a
single fresh Gaussian to exactly the manuscript's finite-p full bank. -/
def rotate (η : Fin m→ℝ) (i : Fin m) (hm : ∑j,(η j)^2≤1/128) (p : ℝ) (hp : 10≤p) :
    Old m d≃ₗᵢ[ℝ]New m d :=
  let δ := (rho η)⁻¹
  let h := numeric (show δ^2<p by
    have hx:δ^2≤128/127 := (dirs η i hm).2.2.2.2.2.2.2
    linarith)
  (VisitTerminalBPPaddedMomentum.pack m d).trans (V0903QuantitativeOrthogonal.iso
    (u p δ/r p δ) (v p δ/r p δ) (by
      rw [div_pow,div_pow,←add_div,h.2.1,div_self (pow_ne_zero _ h.1.2.1.ne')]))

theorem column (η : Fin m→ℝ) (i : Fin m) (hm : ∑j,(η j)^2≤1/128) {p : ℝ}
    (hp : 10≤p) (z : X d) :
    let β := gain p
    let b := observedColumn (spareCompletion η) (Fin.last m) β
    let W := rotate (d:=d) η i hm p hp
    W (toLp 2 (lift (toLp 2 (fun j=>β*b j)) z,(0:X d)))=
      lift (L (ldir η) p ((rho η)⁻¹^2) (act η)) z := by
  intro β b W
  let δ:=(rho η)⁻¹
  let σ:=spareGain (spareCompletion η) (Fin.last m) β
  have hb : β≠0 := (sqrt_pos.2 (div_pos (by linarith : 0<p) (by linarith : 0<1+p))).ne'
  have emb : VisitTerminalBPPaddedMomentum.pack m d (toLp 2 (lift (toLp 2 (fun j=>β*b j)) z,(0:X d)))=
      lift (upperColumn η σ) z := by
    rw [V0903QuantitativeRotation.padded η hb]
    apply PiLp.ext; intro ⟨j,t⟩
    rcases j with _|j
    · change 0=0*z t;ring
    · rfl
  change V0903QuantitativeOrthogonal.op (u p δ/r p δ) (v p δ/r p δ)
    (VisitTerminalBPPaddedMomentum.pack m d (toLp 2 (lift (toLp 2 (fun j=>β*b j)) z,(0:X d))))=_
  rw [emb,V0903QuantitativeOrthogonal.column,V0903QuantitativeRotation.actual η i hm hp]

theorem actual (η : Fin m→ℝ) (i : Fin m) (hm : ∑j,(η j)^2≤1/128) {p : ℝ} (hp : 10≤p)
    (Γ : Measure (S m d)) [IsProbabilityMeasure Γ] (g : S m d→ℝ)
    (cg : ContDiff ℝ 2 g) (pg : ∀x,0<g x) (tg : TameRatio g 1)
    (hΓ : Γ=densityLaw ((volume : Measure (X d)).prod (volume : Measure (B m d))) g)
    (V : X d→ℝ) (hV : ContDiff ℝ 1 V) (hI : Integrable (fun y=>exp (-V y)) volume)
    (Z : S m d→X d) (mZ : Measurable Z) :
    let β := gain p
    let b := observedColumn (spareCompletion η) (Fin.last m) β
    let U := rotate (d:=d) η i hm p hp
    let P := (Γ.prod (stdGaussian (X d))).map (V0903QuantitativePaddedLaw.push U)
    let n := ncol η i
    let l := L (ldir η) p ((rho η)⁻¹^2) (act η)
    let row := β⁻¹ • l
    let M := P.map (fun z : X d×New m d=>(z.1,(lift n).adjoint z.2,(lift row).adjoint z.2))
    let T := klDiv P ((gibbs V).prod (stdGaussian (New m d)))
    let H := klDiv M ((gibbs V).prod ((stdGaussian (X d)).prod (stdGaussian (X d))))
    let err := fun z : S m d=>fderiv ℝ (fun y=>log (g (z.1,y))+(1/2)*‖y‖^2) z.2-
      innerSL ℝ (lift (toLp 2 (fun j=>β*b j)) (Z z))
    T≠⊤ → H≠⊤ ∧ 0≤T.toReal-H.toReal ∧
      ENNReal.ofReal (T.toReal-H.toReal)≤ENNReal.ofReal (1/2)*
        (∫⁻ z,ENNReal.ofReal (‖err z‖^2) ∂Γ) := by
  intro β b U P n l row M T H err hT
  let W:=V0903QuantitativePaddedLaw.push U
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff W.continuous.measurable.aemeasurable).2 inferInstance
  obtain ⟨c,hc,lf,cf,pf,tf⟩ := V0903QuantitativePaddedLaw.actual U Γ g cg pg tg hΓ
  let f:=fun z:X d×New m d=>c*g (z.1,(U.symm z.2).ofLp.1)*VisitComplementDensity.stdDensity (U.symm z.2).ofLp.2
  obtain ⟨_,A,_,a,_,_,hA,_,ha,_,_,cap,_,_⟩:=tf
  let source:=fun z : X d×New m d=>(z.1,(U.symm z.2).ofLp.1)
  let ZZ:=fun z=>β • Z (source z)
  obtain ⟨hM,h₀,h₁⟩ := V0903QuantitativeDiscard.first η i hm hp P f (cf.of_le (by norm_num)) pf lf
    hA.le ha cap V hV hI ZZ hT
  refine ⟨hM,h₀,h₁.trans (mul_le_mul' le_rfl ?_)⟩
  let Q:=twoLift (J:=Fin d) n row
  have point (z:X d×New m d) :
      ‖fderiv ℝ (fun y=>log (f (z.1,y))+(1/2)*‖y‖^2) z.2-
          (innerSL ℝ (toLp 2 ((0:X d),ZZ z))).comp Q.adjoint‖≤‖err (source z)‖ := by
    let zz:=Z (source z)
    let inherited:=lift (toLp 2 (fun j=>β*b j)) zz
    have he : (innerSL ℝ (toLp 2 ((0:X d),ZZ z))).comp Q.adjoint=
        innerSL ℝ (U (toLp 2 (inherited,(0:X d)))) := by
      ext1 w
      rw [comp_apply]
      change inner ℝ (toLp 2 ((0:X d),ZZ z)) (Q.adjoint w)=_
      rw [Q.adjoint_inner_right,column η i hm hp zz]
      have hb : β≠0 := (sqrt_pos.2 (div_pos (by linarith : 0<p) (by linarith : 0<1+p))).ne'
      exact congrArg (fun v : New m d=>inner ℝ v w) (V0903QuantitativeRotation.retained n l p hb zz)
    rw [he]
    exact V0903QuantitativeTensorScore.residual U.symm (fun y=>g (z.1,y))
      ((cg.differentiable (by norm_num)).comp ((differentiable_const z.1).prodMk differentiable_id))
      (fun y=>pg _) c hc z.2 inherited
  have me : Measurable (fun z=>ENNReal.ofReal (‖err z‖^2)) := by
    have hz : Continuous (fun z:S m d=>log (g z)+(1/2)*‖z.2‖^2) :=
      (cg.continuous.log (fun x=>(pg x).ne')).add (continuous_const.mul (continuous_snd.norm.pow 2))
    have h := measurable_fderiv_with_param (𝕜:=ℝ) (f:=fun y (v:B m d)=>log (g (y,v))+(1/2)*‖v‖^2) hz
    have hi : Measurable (fun z:S m d=>innerSL ℝ (lift (toLp 2 (fun j=>β*b j)) (Z z))) :=
      (innerSL ℝ).continuous.measurable.comp ((lift _).continuous.measurable.comp mZ)
    exact ((h.sub hi).norm.pow_const 2).ennreal_ofReal
  have ms : Measurable source := measurable_fst.prodMk ((WithLp.fstL 2 ℝ (B m d) (X d)).continuous.measurable.comp
    (U.symm.continuous.measurable.comp measurable_snd))
  calc
    _ ≤ ∫⁻z,ENNReal.ofReal (‖err (source z)‖^2) ∂P := lintegral_mono (fun z=>
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (point z) 2))
    _ = _ := by
      change (∫⁻z,ENNReal.ofReal (‖err (source z)‖^2) ∂(Γ.prod (stdGaussian (X d))).map W)=_
      have mAux : Measurable (fun z:X d×New m d=>ENNReal.ofReal (‖err (source z)‖^2)):=me.comp ms
      rw [lintegral_map mAux W.continuous.measurable]
      have eq (z:S m d×X d) : source (W z)=z.1 := by
        change (z.1.1,(U.symm (U (toLp 2 (z.1.2,z.2)))).ofLp.1)=z.1
        rw [U.symm_apply_apply]
      simp_rw [eq]
      exact (measurePreserving_fst (μ:=Γ) (ν:=stdGaussian (X d))).lintegral_comp me
end
end ColdStartV13.V0903QuantitativePaddedKL
#assert_standard_axioms ColdStartV13.V0903QuantitativePaddedKL.column
#assert_standard_axioms ColdStartV13.V0903QuantitativePaddedKL.actual
