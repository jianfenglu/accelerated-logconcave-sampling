import ColdStartV13.VisitTerminalActualSourceFisher
import ColdStartV13.VisitTerminalSourceLikelihoodScore

namespace ColdStartV13.VisitTerminalRoughSelectedFisher
open Set Real MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitTerminalSourcePositionFisher (intrinsic X)
open ColdStartV13.VisitTerminalSourceRelativeDensity (dens unpack)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitTerminalCombinedRoughCap (rms)
open ColdStartV13.ComparisonTableTree (Frame)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped RealInnerProductSpace ContDiff Gradient ProbabilityTheory
noncomputable section
set_option maxHeartbeats 850000

/-- The literal same Gaussian likelihood tested by the native bivariate
position score. The standard Gaussian's position score is −X, and the
original reference correction is +∇J₀(X). -/
def score {d:ℕ} (k:Joint (X d)→ℝ)(J:X d→ℝ)(x:X d×X d):X d :=
  (toDual ℝ (X d)).symm
    ((fderiv ℝ ((log ∘ k) ∘ (unpack d).symm) x).comp (ContinuousLinearMap.inl ℝ _ _))
      -x.1+gradient J x.1

theorem same {d:ℕ}(f k:Joint (X d)→ℝ)(hf:Continuous f)(hk:ContDiff ℝ 2 k)
    (pf:∀x,0≤f x)(pk:∀x,0<k x)
    (law:densityLaw volume f=densityLaw (stdGaussian (Joint (X d))) k)(J:X d→ℝ) :
    intrinsic (dens f) J=score k J := by
  funext x
  apply ext_inner_right ℝ
  intro w
  rw [VisitTerminalSourceLikelihoodScore.spatial f k hf hk pf pk law]
  rw [score,inner_add_left,inner_sub_left,toDual_symm_apply]
  rfl

/-- Full old relative Fisher beats the spatial score of exactly the
selected likelihood k on the original β-phase, without choosing a
different smooth density version for this member of the terminal proof.
P is a fixed genuine old Haar density, independent of β and k. -/
theorem selected {rows d:ℕ}{q L:ℝ}(F:Frame rows q L (X d))(depth:ℕ){ξ:ℝ}(hξ:0<ξ)
    (hist:ℕ→ℝ×ℝ)(j:ℕ){β:ℝ}(hβ:0≤β)(hβ₁:β≤1)(J:X d→ℝ){B:NNReal}
    (hJ:LipschitzWith B (gradient J))
    (P k:Joint (X d)→ℝ)(hP:Continuous P)(pP:∀x,0≤P x)
    (hk:ContDiff ℝ 2 k)(pk:∀x,0<k x) :
    let Λ:=phaseLaw F depth ξ hist (j+1)
    let ν:=momentumObservedLaw Λ β (sqrt (1-β^2))
    Λ.map (WithLp.toLp 2)=densityLaw volume P →
    ν.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (X d))) k →
    MemLp (score k J) 2 ν ∧ rms ν (score k J)≤rms Λ (intrinsic (dens P) J) := by
  intro Λ ν lP lk
  obtain ⟨P₀,Q,hP₀,hQ,cP₀,cQ,pP₀,pQ,mQ,bQ⟩:=
    VisitTerminalActualSourceFisher.actual F depth hξ hist j hβ hβ₁ J hJ
  have eP:P₀=P:=
    VisitTerminalSameDensityTame.same volume P₀ P cP₀.continuous hP
      (fun x=>(pP₀ x).le) pP (hP₀.symm.trans lP)
  have eQ:=same Q k cQ.continuous hk (fun x=>(pQ x).le) pk (hQ.symm.trans lk) J
  rw [eP,eQ] at bQ
  exact ⟨eQ ▸ mQ,bQ⟩
end
end ColdStartV13.VisitTerminalRoughSelectedFisher
#print axioms ColdStartV13.VisitTerminalRoughSelectedFisher.same
#print axioms ColdStartV13.VisitTerminalRoughSelectedFisher.selected

