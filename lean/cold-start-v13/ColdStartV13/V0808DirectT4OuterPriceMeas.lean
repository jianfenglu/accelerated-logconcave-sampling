import ColdStartV13.V0808DirectPhysicalBorel
import ColdStartV13.V0808InitialHeldWeightedPrices
import ColdStartV13.V0808BorelSpatialJets
import ColdStartV13.V0808DirectStarMeas
import ColdStartV13.V0808InitialThinFalsePrice

/-! Joint compact measurability of the precise false lag and star+Gram
majorants used for the original high Γ moment estimates. Only the
irrelevant outside-clock values are clipped. -/
namespace ColdStartV13.V0808DirectT4OuterPriceMeas
open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ENNReal ContDiff
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitFreshPhysicalSplit (twoBlock)
open ColdStartV13.ImplicitRowBlockLift (includeBlock projectBlock)
open ColdStartV13.VisitCoefficientBlockExtraction (initialP)
open ColdStartV13.VisitInitialLagMarkedEnergy (mark)
open ColdStartV13.VisitPricedGainFlux (tr)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B Fout)
open ColdStartV13.V0808DirectPositiveCompression (phi gauss)
open ColdStartV13.V0808DirectPositiveClockForce (force force_cont)
open ColdStartV13.V0808DirectPositiveClockInverse (inverseRow inverseRow_smoothAt)
open ColdStartV13.V0808DirectPhysicalBorel (clipClock clipClock_continuous clipClock_mem)
open ColdStartV13.V0808InitialThinFalsePrice (paid)
open ColdStartV13.V0808InitialHEBRootStarTable (star)
open ColdStartV13.V0808InitialHEBWeightedRay (gram cost)
noncomputable section

variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Bool×Fin d)
local notation "Op" => W→L[ℝ]W
local notation "Q" => X×(X×X)
local notation "A" => ℝ×((ℝ×X)×(X×X))

private def row (C : Data d) (i : Fin d) (t : ℝ) (y : W) : W :=
  (inverseRow C (clipClock t,y)).adjoint (basisDir (false,i))

private theorem row_cont (C : Data d) (i : Fin d) : Continuous (Function.uncurry (row C i)) := by
  let P := (ContinuousLinearMap.apply ℝ W (basisDir (false,i))).comp
    (ContinuousLinearMap.adjoint : Op≃ₗᵢ[ℝ]Op).toContinuousLinearEquiv.toContinuousLinearMap
  have h : Continuous (fun a : ℝ×W=>inverseRow C (clipClock a.1,a.2)) := by
    rw [continuous_iff_continuousAt]
    intro a
    exact (inverseRow_smoothAt C (clipClock_mem a.1)).continuousAt.comp
      ((clipClock_continuous.comp continuous_fst).prodMk continuous_snd).continuousAt
  exact P.continuous.comp h

private theorem row_slice (C : Data d) (i : Fin d) (t : ℝ) :
    row C i t=phi (VisitCoefficientConcreteInitial.matrix C (clipClock t)) (false,i) := by
  funext y
  unfold row phi
  rw [V0808DirectPositiveClockInverse.slice]

private theorem row_spatial (C : Data d) (i : Fin d) (t : ℝ) : Differentiable ℝ (row C i t) := by
  intro y
  let P := (ContinuousLinearMap.apply ℝ W (basisDir (false,i))).comp
    (ContinuousLinearMap.adjoint : Op≃ₗᵢ[ℝ]Op).toContinuousLinearEquiv.toContinuousLinearMap
  have h := (inverseRow_smoothAt C (a:=(clipClock t,y)) (clipClock_mem t)).differentiableAt (by norm_num)
  exact P.differentiableAt.comp y (h.comp y ((differentiableAt_const _).prodMk differentiableAt_id))

private theorem force_one_cont (C : Data d) : Continuous (C.frame.force 1) := by
  let T : X→ℝ×(X×X) := fun x=>(0,(x,0))
  have hm : MapsTo T univ (Set.prod (Icc (0:ℝ) (1/2)) (univ : Set (X×X))) :=
    fun _ _=>⟨by norm_num,mem_univ _⟩
  have hT : Continuous T := continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have h := (force_cont C).comp hT.continuousOn hm
  have he : force C ∘ T=C.frame.force 1 := by
    funext x
    simp [force,T,Fout]
  rw [he] at h
  exact continuousOn_univ.mp h

private theorem projected_pair_meas (F : A→W) (hF : Measurable F) :
    Measurable (fun a : A=>inner ℝ a.2.2.2 ((projectBlock true : W→L[ℝ]X) (F a))) := by
  let P : W→L[ℝ]X := projectBlock true
  let Q₁ : A→X := fun a=>a.2.2.2
  let Q₂ : A→X := P ∘ F
  have h₁ : Measurable Q₁ := measurable_snd.snd.snd
  have h₂ : Measurable Q₂ := P.continuous.measurable.comp hF
  let I : X×X→ℝ := fun q=>inner ℝ q.1 q.2
  have hI : Measurable I := continuous_inner.measurable
  exact hI.comp (h₁.prodMk h₂)

set_option maxHeartbeats 550000 in
theorem paid_meas (C : Data d) :
    Measurable (fun a : A=>paid C (clipClock a.1) a.2.1.1 a.2.1.2 a.2.2.1 a.2.2.2) := by
  let T : A→ℝ×W := fun a=>(a.1,twoBlock (a.2.1.2,a.2.2.1))
  let R : A→ℝ×(X×X) := fun a=>(clipClock a.1,(a.2.1.2,a.2.2.1))
  let P := initialP C.p C.H d
  have hT : Continuous T := continuous_fst.prodMk (twoBlock.continuous.comp
    (continuous_snd.fst.snd.prodMk continuous_snd.snd.fst))
  have hR : Continuous R := (clipClock_continuous.comp continuous_fst).prodMk
    (continuous_snd.fst.snd.prodMk continuous_snd.snd.fst)
  have mForce : Measurable (force C ∘ R) := continuousOn_univ.mp
    ((force_cont C).comp hR.continuousOn (fun a _=>⟨clipClock_mem a.1,mem_univ _⟩)) |>.measurable
  have mPos : Measurable (fun a : A=>mark C.frame (clipClock a.1) a.2.1.2 a.2.2.1 .position) :=
    mForce.sub ((force_one_cont C).measurable.comp measurable_snd.fst.snd)
  have mRows (i : Fin d) : Measurable (fun a : A=>
      (mark C.frame (clipClock a.1) a.2.1.2 a.2.2.1 .position) i-
      gauss (VisitCoefficientConcreteInitial.matrix C (clipClock a.1)) P (false,i)
        (T a).2 (includeBlock true a.2.2.1)+
      a.2.1.1 * inner ℝ a.2.2.2
        (V0808DirectPiolaCompression.tape (VisitCoefficientConcreteInitial.matrix C (clipClock a.1))
           (false,i) a.2.1.2 a.2.2.1)) := by
    let F : A→W := Function.uncurry (row C i) ∘ T
    let D : A→Op := (fun q : ℝ×W=>fderiv ℝ (row C i q.1) q.2) ∘ T
    let S := (compL ℝ W W W).flip (P.comp P.adjoint)
    have hF : Measurable F := (row_cont C i).measurable.comp hT.measurable
    have hD : Measurable D :=
      (V0808BorelSpatialJets.fderiv_joint (row C i) (row_cont C i).measurable
        (row_spatial C i)).comp hT.measurable
    have hTr : Measurable (fun a=>tr (S (D a))) :=
      tr.continuous.measurable.comp (S.continuous.measurable.comp hD)
    have hV : Measurable (fun a : A=>includeBlock true a.2.2.1) :=
      (includeBlock true).continuous.measurable.comp measurable_snd.snd.fst
    have hG : Measurable (fun a=>inner ℝ (includeBlock true a.2.2.1) (F a)-tr (S (D a))) :=
      ((continuous_inner : Continuous (fun q : W×W=>inner ℝ q.1 q.2)).measurable.comp
        (hV.prodMk hF)).sub hTr
    have hI := projected_pair_meas F hF
    let f₁ : A→ℝ := fun a=>(mark C.frame (clipClock a.1) a.2.1.2 a.2.2.1 .position) i
    let f₂ : A→ℝ := fun a=>inner ℝ (includeBlock true a.2.2.1) (F a)-tr (S (D a))
    let f₃ : A→ℝ := fun a=>a.2.1.1 *
      inner ℝ a.2.2.2 ((projectBlock true : W→L[ℝ]X) (F a))
    have hf₁ : Measurable f₁ := (EuclideanSpace.proj i).continuous.measurable.comp mPos
    have hf₂ : Measurable f₂ := hG
    have hf₃ : Measurable f₃ := measurable_snd.fst.fst.mul hI
    have hf : Measurable (fun a=>f₁ a-f₂ a+f₃ a) := (hf₁.sub hf₂).add hf₃
    have hEq (a : A) :
        f₁ a-f₂ a+f₃ a=
        f₁ a-gauss (VisitCoefficientConcreteInitial.matrix C (clipClock a.1))
          P (false,i) (T a).2 (includeBlock true a.2.2.1)+
        a.2.1.1*inner ℝ a.2.2.2
          (V0808DirectPiolaCompression.tape (VisitCoefficientConcreteInitial.matrix C (clipClock a.1))
            (false,i) a.2.1.2 a.2.2.1) := by
      dsimp only [f₂,f₃,F,D,T,S,Function.comp_apply,Function.uncurry]
      rw [row_slice C i a.1]
      rfl
    simpa only [hEq, f₁] using hf
  change Measurable (fun a : A=>(WithLp.toLp 2 : (Fin d→ℝ)→X) (fun i=>_))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d=>ℝ)).measurable.comp (measurable_pi_iff.mpr mRows)

theorem star_meas (C : Data d) :
    Measurable (fun a : ℝ×Q=>star C (clipClock a.1) a.2) :=
  (V0808DirectStarMeas.actual C).measurable

theorem cost_meas (C : Data d) : Measurable (fun a : ℝ×Q=>cost C (clipClock a.1) a.2) :=
  (star_meas C).add (measurable_const.mul
    ((V0808InitialHeldWeightedPrices.gram_continuous C).measurable.comp measurable_snd))

end
end ColdStartV13.V0808DirectT4OuterPriceMeas

#assert_standard_axioms ColdStartV13.V0808DirectT4OuterPriceMeas.paid_meas
#assert_standard_axioms ColdStartV13.V0808DirectT4OuterPriceMeas.cost_meas
