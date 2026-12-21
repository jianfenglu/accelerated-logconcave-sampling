import ColdStartV13.V13GainCPathAnalytic
import ColdStartV13.V13GainCFirstHessian
import ColdStartV13.RegSpaceJointContinuity

/-!
# Continuity in time of the actual spatial derivative of the
physical posterior Hessian composed with the scheduled center.
-/
namespace ColdStartV13.V13GainCHessianTime

open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.RegSpaceJointContinuity
open ColdStartV13.V13GainCPathAnalytic ColdStartV13.V13GainCFirstHessian
open scoped ContDiff

noncomputable section

variable {ι : Type} [Fintype ι]

theorem hessian_time_continuous (F : V ι→ℝ)
    (hZ : Integrable (fun z=>Real.exp (-F z)) volume)
    (w : C(UnitInterval,ℝ)) (hp : ∀ s,0<extend w s)
    (Y : V (I (ι:=ι))→C(UnitInterval,V ι)) (hY : Differentiable ℝ Y)
    (hP : ∀ s,ContDiff ℝ ω (posteriorForce F (extend w s)))
    (out : Option Bool) (x : V (I (ι:=ι))) :
    Continuous (fun s : ℝ=>padHessian out F (extend w s) (fun y=>extend (Y y) s) x) ∧
    Continuous (fun s : ℝ=>fderiv ℝ
      (padHessian out F (extend w s) (fun y=>extend (Y y) s)) x) := by
  let X := V (I (ι:=ι))
  let E := V ι
  let W := E→L[ℝ]E
  let P (s : ℝ) := posteriorForce F (extend w s)
  let H (s : ℝ) := fderiv ℝ (P s)
  let H' (s : ℝ) := fderiv ℝ (H s) (extend (Y x) s)
  let T (s : ℝ) := fun y : X=>extend (Y y) s
  let f (s : ℝ) := (extend w s,extend (Y x) s)
  have hf : Continuous f := (extend w).continuous.prodMk (extend (Y x)).continuous
  have hj (n : ℕ) : Continuous (fun s : ℝ=>jet (posteriorForce F (f s).1) (f s).2 n) :=
    (posteriorForce_jet_joint_continuousOn F hZ n).comp_continuous hf hp
  let C₁ := continuousMultilinearCurryFin1 ℝ E E
  have hH : Continuous (fun s : ℝ=>H s (T s x)) := by
    have he : (fun s=>C₁ (jet (posteriorForce F (f s).1) (f s).2 1)) =
        (fun s=>H s (T s x)) := by
      funext s
      ext1 q
      simp [C₁,jet,iteratedFDeriv_one_apply,H,P,f,T]
    rw [← he]
    exact C₁.continuous.comp (hj 1)
  let R := continuousMultilinearCurryRightEquiv' ℝ 1 E E
  let L := continuousMultilinearCurryFin1 ℝ E W
  have hH' : Continuous H' := by
    have he : (fun s=>L (R ((2:ℝ) • jet (posteriorForce F (f s).1) (f s).2 2)))=H' := by
      funext s
      have he' : (2:ℝ) • jet (posteriorForce F (f s).1) (f s).2 2 =
          iteratedFDeriv ℝ 2 (P s) (T s x) := by
        rw [jet,smul_smul]
        norm_num [Nat.factorial,f,P,T]
      rw [he',iteratedFDeriv_succ_eq_comp_right]
      change L (R (R.symm (iteratedFDeriv ℝ 1 (fderiv ℝ (P s)) (T s x)))) = H' s
      rw [R.apply_symm_apply]
      ext1 v
      simp [L,iteratedFDeriv_one_apply,H',H,T,P]
    rw [← he]
    exact L.continuous.comp (R.continuous.comp ((hj 2).const_smul (2:ℝ)))
  let M : W→L[ℝ]X→L[ℝ]X :=
    (((compL ℝ X E X) (includeBlock out))).comp
      ((compL ℝ X E E).flip (projectBlock out))
  have hpd (s : ℝ) : Differentiable ℝ (H s) :=
    ((hP s).fderiv_right (m:=ω) (by simp)).differentiable (by simp)
  have hTd (s : ℝ) : Differentiable ℝ (T s) := by
    change Differentiable ℝ ((evaluation (F:=V ι) s) ∘ Y)
    exact (evaluation (F:=V ι) s).differentiable.comp hY
  have hpD (s : ℝ) : fderiv ℝ (padHessian out F (extend w s) (T s)) x =
      M.comp ((H' s).comp (fderiv ℝ (T s) x)) :=
    (M.hasFDerivAt.comp x ((hpd s _).hasFDerivAt.comp x (hTd s x).hasFDerivAt)).fderiv
  constructor
  · exact M.continuous.comp hH
  · simp_rw [show ∀ s, fderiv ℝ (padHessian out F (extend w s) (fun y=>extend (Y y) s)) x =
      M.comp ((H' s).comp (fderiv ℝ (T s) x)) from hpD]
    apply ((compL ℝ X W (X→L[ℝ]X)) M).continuous.comp
    exact (compL ℝ X E W).continuous₂.comp₂ hH' (evaluation_first_continuous Y hY x)

end
end ColdStartV13.V13GainCHessianTime
