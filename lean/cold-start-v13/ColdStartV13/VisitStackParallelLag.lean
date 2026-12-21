import ColdStartV13.VisitStackParallelAtoms
import ColdStartV13.VisitStackBookLagAssembly
import ColdStartV13.VisitStackBookAtoms

namespace ColdStartV13.VisitStackParallelLag
open Set MeasureTheory ProbabilityTheory Finset ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackActualReferenceProduct ColdStartV13.VisitStackActualRelativeLog
open ColdStartV13.VisitStackConditionalReference ColdStartV13.VisitStackParallelDet
open ColdStartV13.VisitStackParallelReference ColdStartV13.VisitTraceExtension
open ColdStartV13.VisitStackBookLagAssembly ColdStartV13.VisitStackRawRefRegularity
open ColdStartV13.VisitStackTapeLagRouting ColdStartV13.VisitStackScaledReadIdentity
open ColdStartV13.VisitStackScaledReadRows
open scoped ContDiff BigOperators
noncomputable section
variable {d n : ℕ}
local notation "E" => Space d
local notation "T" => Tape E n
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

omit [FiniteDimensional ℝ S] in
/-- The true full-tagged raw displacement in a derivative direction
is supported exactly on the selected native array. Unused Gaussian
coordinates, including the attenuated spare, move identically. -/
theorem inverse_displacement (K : S→L[ℝ]T) (I : T→L[ℝ]S)
    (hK : K.comp I=ContinuousLinearMap.id ℝ T) (c : T≃T)
    (y v : S) (hI : DifferentiableAt ℝ c.symm (K y)) :
    let C := parallelChart K I hK c
    v-fderiv ℝ C.symm y v=I (K v-fderiv ℝ c.symm (K y) (K v)) := by
  intro C
  have he : (C.symm : S→S)=fun w=>w+I (c.symm (K w)-K w) := rfl
  have D := hI.hasFDerivAt.comp y K.hasFDerivAt
  have A := I.hasFDerivAt.comp y (D.sub K.hasFDerivAt)
  have h : fderiv ℝ (fun w : S=>w+I (c.symm (K w)-K w)) y=
      ContinuousLinearMap.id ℝ S+I.comp ((fderiv ℝ c.symm (K y)).comp K-K) :=
    ((hasFDerivAt_id (𝕜:=ℝ) y).add A).fderiv
  rw [he,h]
  simp only [_root_.add_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply,
    _root_.sub_apply,map_sub]
  abel

/-- Actual likelihood and observed score on the full tagged array,
not on a new independent local model. Only the selected ports enter
the final charged test. The same raw derivative restricted by I
is passed to the per-row Marked certificate. -/
theorem actual_family {μ : Measure E} [IsProbabilityMeasure μ] {R : Radii n} {P : Program E n}
    {r : ℝ} {c : T≃T} {j : Fin (n+1)→T→ℝ}
    (book : Book μ R P r c j) (hr : 0<r)
    (K : S→L[ℝ]T) (I : T→L[ℝ]S) (hK : K.comp I=ContinuousLinearMap.id ℝ T)
    (b : LinearMap.ker K.toLinearMap→ℝ) (hb : ∀w,0<b w) (f : S→ℝ) (hf : ∀w,0<f w) :
    let D := split K I hK
    let C := parallelChart K I hK c
    let ref₀ := fun w=>rawRef μ (K w)*b (D w).2
    let ref₁ := fun w=>obsRef μ P r (K w)*b (D w).2
    let obs := fun w=>Real.log (|(fderiv ℝ C.symm w).det| * f (C.symm w))-Real.log (ref₁ w)
    let raw := fun w=>Real.log (f w)-Real.log (ref₀ w)
    ContDiff ℝ 2 raw →
    Differentiable ℝ obs ∧ ∃m : S→ReadIdx n→E, Continuous m ∧ ∀y,
      Marked μ R P c j (K y) ((fderiv ℝ raw (C.symm y)).comp I) (m y) ∧
      ∀v, fderiv ℝ obs y v-fderiv ℝ raw (C.symm y) v=
        ∑i,inner ℝ (m y i) (takeRead i (scaleReads R (read P (K v)))) := by
  intro D C ref₀ ref₁ obs raw hRaw
  have hc := (inverse_regular book).differentiable (by norm_num : (3:ℕ∞ω)≠0)
  have hI : Differentiable ℝ C.symm := by
    change Differentiable ℝ (fun w=>w+I (c.symm (K w)-K w))
    exact differentiable_id.add (I.differentiable.comp ((hc.comp K.differentiable).sub K.differentiable))
  have hLog : (fun w=>obs w-raw (C.symm w))=fun w=>∑i,j i (K w) := by
    funext w
    have h₀ : 0<ref₀ (C.symm w) :=
      mul_pos (mul_pos (heat_pos μ (by norm_num) _) (gamma_positive _)) (hb _)
    have h₁ : 0<ref₁ w :=
      mul_pos (mul_pos (heat_pos μ hr _) (gamma_positive _)) (hb _)
    have hExp : 0<∏i,Real.exp (j i (K w)) := prod_pos (fun i _=>Real.exp_pos _)
    have hFac := VisitStackParallelReference.actual book hc K I hK b w
    change |(fderiv ℝ C.symm w).det| * ref₀ (C.symm w)=ref₁ w*∏i,Real.exp (j i (K w)) at hFac
    have hDet : 0 < |(fderiv ℝ C.symm w).det| := pos_of_mul_pos_left
      (hFac.symm ▸ mul_pos h₁ hExp) h₀.le
    have h := congrArg Real.log hFac
    rw [Real.log_mul hDet.ne' h₀.ne',Real.log_mul h₁.ne' hExp.ne',
      Real.log_prod (fun i _=>(Real.exp_pos _).ne')] at h
    simp only [Real.log_exp] at h
    dsimp only [obs,raw]
    rw [Real.log_mul hDet.ne' (hf _).ne']
    linarith only [h]
  obtain ⟨hJ,M,hM,hMRow⟩ := sum_rows_family book
  have H₀ : obs=(fun w=>∑i,j i (K w))+(raw ∘ C.symm) := by
    funext w
    have h := congrFun hLog w
    change obs w=(∑i,j i (K w))+raw (C.symm w)
    linarith
  have hObs : Differentiable ℝ obs := by
    rw [H₀]
    exact (Differentiable.fun_sum (fun i _=>((hJ i).differentiable (by norm_num)).comp K.differentiable)).add
      ((hRaw.differentiable (by norm_num)).comp hI)
  let q := fun y : S=>(fderiv ℝ raw (C.symm y)).comp I
  let m := fun y : S=>M (K y,q y)
  have hq : Continuous q := ((hRaw.continuous_fderiv (by norm_num)).comp hI.continuous).clm_comp
    continuous_const
  refine ⟨hObs,m,hM.comp (K.continuous.prodMk hq),fun y=>?_⟩
  have hRaw' := hRaw.differentiable (by norm_num) (C.symm y)
  let p := fderiv ℝ raw (C.symm y)
  obtain ⟨hm₀,hm⟩ := hMRow (K y) (q y)
  refine ⟨hm₀,fun v=>?_⟩
  have hj (i : Fin (n+1)) : DifferentiableAt ℝ (j i ∘ K) y :=
    ((hJ i).differentiable (by norm_num) (K y)).comp y K.differentiableAt
  have hS : DifferentiableAt ℝ (fun w=>∑i,j i (K w)) y :=
    DifferentiableAt.fun_sum (fun i _=>hj i)
  have hSD : fderiv ℝ (fun w : S=>∑i,j i (K w)) y=
      ∑i,fderiv ℝ (j i ∘ (K : S→T)) y :=
    fderiv_fun_sum (u:=Finset.univ) (fun i _=>hj i)
  rw [H₀,fderiv_add hS (hRaw'.comp y (hI y)),hSD,
    fderiv_comp y hRaw' (hI y)]
  simp only [_root_.add_apply,_root_.sum_apply,ContinuousLinearMap.comp_apply]
  have hKder (i : Fin (n+1)) : fderiv ℝ (j i ∘ K) y v=fderiv ℝ (j i) (K y) (K v) :=
    congrArg (fun L : S→L[ℝ]ℝ=>L v)
      ((((hJ i).differentiable (by norm_num) (K y)).hasFDerivAt.comp y K.hasFDerivAt).fderiv)
  rw [Finset.sum_congr rfl (fun i _=>hKder i),hm (K v)]
  have hp := congrArg (fun a=>p a) (inverse_displacement K I hK c y v (hc (K y)))
  change p (v-fderiv ℝ C.symm y v)=(p.comp I) (K v-fderiv ℝ c.symm (K y) (K v)) at hp
  rw [←hp,map_sub]
  dsimp only [p]
  ring
end
end ColdStartV13.VisitStackParallelLag
#print axioms ColdStartV13.VisitStackParallelLag.inverse_displacement
#print axioms ColdStartV13.VisitStackParallelLag.actual_family
