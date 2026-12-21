import ColdStartV13.VisitTerminalNativeUpperScores
import ColdStartV13.VisitTerminalNativeWholeScoreVectorProjection
import ColdStartV13.VisitTerminalCombinedRoughCap
namespace ColdStartV13.VisitTerminalSourcePositionFisher
open Real MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitTerminalNativeUpperScores
open ColdStartV13.VisitTerminalNativeBasisProjection (vectors)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitTerminalCombinedRoughCap (rms)
open ColdStartV13.VisitTerminalPricedMeasurable (contraction)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ContDiff RealInnerProductSpace ProbabilityTheory MeasureTheory Gradient
noncomputable section
set_option maxHeartbeats 650000

abbrev X (d:ℕ):=Space d

def intrinsic {d:ℕ}(P:X d×X d→ℝ)(J:X d→ℝ)(q:X d×X d):X d:=
  (toDual ℝ (X d)).symm ((fderiv ℝ (Real.log ∘ P) q).comp (ContinuousLinearMap.inl ℝ _ _))
    +gradient J q.1

theorem tested {d:ℕ}(P:X d×X d→ℝ)(J:X d→ℝ)(q:X d×X d)(w:X d):
    ⟪intrinsic P J q,w⟫_ℝ=fderiv ℝ (Real.log ∘ P) q (w,0)+⟪gradient J q.1,w⟫_ℝ:=by
  rw [intrinsic,inner_add_left,toDual_symm_apply]
  rfl

/-- The original spatial Fisher dominates the actual finite-precision spatial
score. This uses the same old position and the prior's actual absolute
density normalization; the relative reference J is evaluated on that
unchanged position. The law equality does not assume a score projection. -/
theorem contraction_native {d:ℕ}(m:Measure (X d×X d))[m.IsAddHaarMeasure]
    (P Q:X d×X d→ℝ)(hP:ContDiff ℝ 2 P)(pP:∀x,0<P x)(hQ:ContDiff ℝ 2 Q)(pQ:∀x,0<Q x)
    [IsProbabilityMeasure (densityLaw m P)](β σ:ℝ)(hβ:β^2+σ^2=1)
    (J:X d→ℝ)(mJ:Measurable (gradient J))
    (law:((densityLaw m P).prod (stdGaussian (X d))).map (read β σ)=densityLaw m Q)
    (iP:MemLp (intrinsic P J) 2 (densityLaw m P))(iQ:Integrable (intrinsic Q J) (densityLaw m Q))
    (iJ:Integrable (fun x:X d×X d=>gradient J x.1) (densityLaw m Q)):
    rms (densityLaw m Q) (intrinsic Q J)≤rms (densityLaw m P) (intrinsic P J):=by
  let μ:=densityLaw m P
  let ν:=densityLaw m Q
  let γ:=stdGaussian (X d)
  let T:=read (S:=X d) (E:=X d) β σ
  let u:=intrinsic P J
  let v:=intrinsic Q J
  let i:=u ∘ (Prod.fst : (X d×X d)×X d→X d×X d)
  have hT:Measurable T:=T.continuous.measurable
  have iI:MemLp i 2 (μ.prod γ):=iP.comp_fst γ
  let mp:MeasurePreserving T (μ.prod γ) ν:=⟨hT,law⟩
  have e:(fun z=>v (T z))=ᵐ[μ.prod γ] (μ.prod γ)[i|MeasurableSpace.comap T inferInstance]:=by
    have H:=vectors (μ.prod γ) T i (iI.integrable (by norm_num)) v 1
    dsimp only at H
    simpa only [one_smul] using H (by
      intro j
      let x:=std (I:=Fin d) j
      let B:=fun y:X d=>⟪gradient J y,x⟫_ℝ
      let L:=innerSL ℝ x
      have mB:Measurable B:=
        (show Continuous (fun y:X d=>⟪y,x⟫_ℝ) from continuous_id.inner continuous_const).measurable.comp mJ
      have src(y:X d×X d):old P B x 0 β y=⟪u y,x⟫_ℝ:=by
        rw [show u=intrinsic P J from rfl,tested];simp [old,B]
      have dst(y:X d×X d):up Q B x 0 y=⟪v y,x⟫_ℝ:=by
        rw [show v=intrinsic Q J from rfl,tested];simp [up,B]
      have hM:Integrable (old P B x 0 β) μ:=
        ((L.integrable_comp (iP.integrable (by norm_num))).congr
          (ae_of_all _ (fun y=>(real_inner_comm _ _).trans (src y).symm)))
      have hW:Integrable (up Q B x 0) ν:=
        (L.integrable_comp iQ).congr (ae_of_all _ (fun y=>(real_inner_comm _ _).trans (dst y).symm))
      have hB:Integrable (fun y:X d×X d=>B y.1+inner ℝ y.2 (0:X d)) ν:=
        (L.integrable_comp iJ).congr (ae_of_all _ (fun y=>by dsimp [L,B];simp))
      have eq:=projected m P Q hP pP hQ pQ β σ hβ B mB x 0 law hM hW hB
      simpa only [one_mul,src,dst,i,Function.comp_apply] using eq.symm)
  have R:(∫ z,‖v (T z)‖^2 ∂μ.prod γ)=rms ν v:=by
    unfold rms
    have hR:AEStronglyMeasurable (fun y=>‖v y‖^2) ν:=iQ.aestronglyMeasurable.norm.pow 2
    rw [←mp.map_eq] at hR ⊢
    exact (integral_map hT.aemeasurable hR).symm
  rw [←R]
  change (∫ z,‖v (T z)‖^2 ∂μ.prod γ)≤∫ z,‖u z‖^2 ∂μ
  rw [integral_congr_ae (e.mono (fun _ h=>congrArg (fun a:X d=>‖a‖^2) h))]
  exact (contraction (μ.prod γ) T hT i iI).trans_eq
    ((integral_fun_fst (μ:=μ) (ν:=γ) (fun x=>‖u x‖^2)).trans (by simp))
end
end ColdStartV13.VisitTerminalSourcePositionFisher
#print axioms ColdStartV13.VisitTerminalSourcePositionFisher.contraction_native
