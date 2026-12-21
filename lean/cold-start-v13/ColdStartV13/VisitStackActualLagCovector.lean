import ColdStartV13.VisitStackActualRelativeLog
import ColdStartV13.VisitStackBookLagAssembly
import ColdStartV13.VisitStackBookAtoms

namespace ColdStartV13.VisitStackActualLagCovector
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackScaledReadIdentity ColdStartV13.VisitStackScaledReadRows
open ColdStartV13.VisitStackScaledObservedRead ColdStartV13.VisitStackObservedLagSum
open ColdStartV13.VisitStackActualReferenceProduct ColdStartV13.VisitStackActualRelativeLog
open ColdStartV13.VisitStackLocalReferenceFactor ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitStackTapeLagRouting ColdStartV13.VisitStackBookLagAssembly
open ColdStartV13.VisitStackArrayScale ColdStartV13.VisitStackRawRefRegularity
open scoped ContDiff BigOperators
noncomputable section
variable {d n : ℕ}
local notation "E" => Space d
local notation "T" => Tape E n
local notation "A" => Array E n
local notation "S" => E×A

/-- The true relative score telescope, before any expectation.
The numerical bound on m is separate; its physical row identity
does not have to be taken as a premise. -/
theorem unscaled_given {μ : Measure E} [IsProbabilityMeasure μ] {R : Radii n}
    {P : Program E n} {r : ℝ} {c : T≃T} {j : Fin (n+1)→T→ℝ}
    (B : Book μ R P r c j) (hr : 0<r) (f : T→ℝ) (hf : ∀w,0<f w) (y : T)
    (hI : DifferentiableAt ℝ c.symm y)
    (hRaw : DifferentiableAt ℝ (relative f (rawRef μ)) (c.symm y))
    (hJ : ∀i,ContDiff ℝ 2 (j i))
    (m : ReadIdx n→E)
    (hRow : ∀v, (∑i,fderiv ℝ (j i) y v)=
      (∑i,inner ℝ (m i) (takeRead i (scaleReads R (read P v))))+
        fderiv ℝ (relative f (rawRef μ)) (c.symm y) (v-fderiv ℝ c.symm y v)) :
    DifferentiableAt ℝ (relative (observed c f) (obsRef μ P r)) y ∧
    ∀v,
      fderiv ℝ (relative (observed c f) (obsRef μ P r)) y v-
      fderiv ℝ (relative f (rawRef μ)) (c.symm y) v=
        ∑i,inner ℝ (m i) (takeRead i (scaleReads R (read P v))) := by
  let raw := relative f (rawRef μ)
  let obs := relative (observed c f) (obsRef μ P r)
  let p := fderiv ℝ raw (c.symm y)
  have hL₀ := VisitStackActualRelativeLog.actual B hr f hf
  have hL : obs=(fun w=>∑i,j i w)+(raw ∘ c.symm) := by
    funext w
    have h := congrFun hL₀ w
    change obs w-raw (c.symm w)=_ at h
    change obs w=(∑i,j i w)+raw (c.symm w)
    linarith
  have hj (i : Fin (n+1)) := (hJ i).differentiable (by norm_num : (2:ℕ∞ω)≠0) y
  have hSum : DifferentiableAt ℝ (fun w=>∑i,j i w) y :=
    DifferentiableAt.fun_sum (fun i _=>hj i)
  have hObs : DifferentiableAt ℝ obs y := by
    rw [hL]
    exact hSum.add (hRaw.comp y hI)
  refine ⟨hObs,fun v=>?_⟩
  change fderiv ℝ obs y v-p v=_
  rw [hL,fderiv_add hSum (hRaw.comp y hI),fderiv_fun_sum (fun i _=>hj i),
    fderiv_comp y hRaw hI]
  simp only [_root_.add_apply,_root_.sum_apply,ContinuousLinearMap.comp_apply]
  rw [hRow v,map_sub]
  dsimp only [p]
  ring

/-- Original same scaled observed tape, with arrays multiplied by L
and the true physical position/readout pair on the right. -/
theorem scaled_family {μ : Measure E} [IsProbabilityMeasure μ] {R : Radii n}
    {P : Program E n} {r : ℝ} {c : T≃T} {j : Fin (n+1)→T→ℝ}
    (B : Book μ R P r c j) (hr : 0<r) (f : T→ℝ) (hf : ∀w,0<f w)
    (hF : ContDiff ℝ 2 f) :
    let D := (scalePair R).symm.trans (tapeIso n : S≃L[ℝ]T)
    let e := (D.toEquiv.trans c).trans D.symm.toEquiv
    let raw := relative f (rawRef μ)
    let obs := relative (observed c f) (obsRef μ P r)
    ∃ m : S→ReadIdx n→E, Continuous m ∧ ∀y,
      Marked μ R P c j (D y) (fderiv ℝ raw (c.symm (D y))) (m y) ∧ ∀v,
      fderiv ℝ (obs ∘ D) y v-fderiv ℝ (raw ∘ D) (e.symm y) v =
        ∑i,inner ℝ (m y i) (takeRead i (outRead (VisitStackScaleConjugacy.scaled R P) v)) := by
  intro D e raw obs
  obtain ⟨hJ,M,hM,hRows⟩ := sum_rows_family B
  have hInv := inverse_regular B
  have hRaw := raw_relative_regular μ f hf hF
  let m := fun y : S=>M (D y,fderiv ℝ raw (c.symm (D y)))
  have hp : Continuous (fderiv ℝ raw) := hRaw.continuous_fderiv (by norm_num)
  have hCont : Continuous m :=
    hM.comp (D.continuous.prodMk (hp.comp (hInv.continuous.comp D.continuous)))
  refine ⟨m,hCont,fun y=>?_⟩
  have hI := hInv.differentiable (by norm_num : (3:ℕ∞ω)≠0) (D y)
  have hR : DifferentiableAt ℝ raw (c.symm (D y)) := hRaw.differentiable (by norm_num) _
  obtain ⟨hMarked,hRow⟩ := hRows (D y) (fderiv ℝ raw (c.symm (D y)))
  obtain ⟨hO,hm⟩ := unscaled_given B hr f hf (D y) hI hR hJ (m y) hRow
  refine ⟨hMarked,fun v=>?_⟩
  have hy : D (e.symm y)=c.symm (D y) := D.apply_symm_apply _
  have hR' : DifferentiableAt ℝ raw (D (e.symm y)) := hy.symm ▸ hR
  rw [fderiv_comp y hO D.differentiableAt,fderiv_comp _ hR' D.differentiableAt]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.fderiv,hy]
  have hRead : outRead (VisitStackScaleConjugacy.scaled R P) v=scaleReads R (read P (D v)) := by
    let w := (scalePair R).symm v
    have hv : (w.1,forward R w.2)=v := (scalePair R).apply_symm_apply v
    have h := actual_out_scaled R P w.1 w.2
    rw [hv] at h
    rw [h]
    change scaleReads R (outRead P w)=scaleReads R
      (outRead P ((tapeIso n).symm (tapeIso n w)))
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [hRead]
  exact hm (D v)
end
end ColdStartV13.VisitStackActualLagCovector
#print axioms ColdStartV13.VisitStackActualLagCovector.unscaled_given
#print axioms ColdStartV13.VisitStackActualLagCovector.scaled_family
