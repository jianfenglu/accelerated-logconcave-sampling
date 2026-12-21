import ColdStartV13.VisitStackParallelLag
import ColdStartV13.VisitStackNativeComplementFactor
import ColdStartV13.VisitStackAmbientRadiusSelect
import ColdStartV13.VisitStackNativePaidLagBundle

namespace ColdStartV13.VisitStackFullLagPrice
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitNativeChronologicalBridge ColdStartV13.VisitPhysicalDiagonalMark
open ColdStartV13.VisitTraceExtension ColdStartV13.VisitStackParallelDet
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackScaledReadRows
open ColdStartV13.VisitStackActualReferenceProduct ColdStartV13.VisitStackConditionalReference
open ColdStartV13.VisitStackBookLagAssembly ColdStartV13.VisitStackParallelLag
open ColdStartV13.VisitStackNativeComplementFactor ColdStartV13.VisitStackAmbientRadiusSelect
open ColdStartV13.VisitStackHilbertLag ColdStartV13.VisitStackLagOmegaPrice
open ColdStartV13.VisitStackObservedLagSum ColdStartV13.VisitComplementDensity
open scoped ContDiff ENNReal BigOperators RealInnerProductSpace
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "S" => X×Y
local notation "H" => WithLp 2 S
local notation "T" => Tape X n

/-- The manuscript's original radius inverse with position unchanged.
The argument is the full native Hilbert tape, not a selected marginal. -/
def undo (r : Slots m n) (R : Radii n) : H≃L[ℝ]S :=
  let L := scale (assignedRadius r R) (fun i=>(assignedRadius_pos r R i).ne')
  (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).trans ((ContinuousLinearEquiv.refl ℝ X).prodCongr L.symm)

/-- Exact relative-score pair on the full tagged array and an ENNReal
bound paid only by the actual same-Book row marks. The surviving D_A
score is the original radius-weighted difference, not the score of a
selected marginal density. No moment finiteness is assumed for g. -/
theorem actual {ν : Measure X} [IsProbabilityMeasure ν] {R : Radii n}
    {P : Program X n} {ρ : ℝ} {e : T≃T} {j : Fin (n+1)→T→ℝ}
    (B : Book ν R P ρ e j) (hρ : 0<ρ) (hP : weightsOk (scaled R P))
    (r : Slots m n) (hr : r.rows.Nodup) (f : S→ℝ) (hf : ∀z,0<f z)
    (hRaw : ContDiff ℝ 2 (fun y : S=>Real.log (f y)-Real.log (heat ν 1 y.1*stdDensity y.2))) :
    let K := r.pack (d:=d)
    let I := r.fill (d:=d)
    let split₀ := split K I (pack_fill r hr)
    let c := parallelChart K I (pack_fill r hr) e
    let G := undo (d:=d) r R
    let C := (G.toEquiv.trans c).trans G.symm.toEquiv
    let obs := fun y : S=>Real.log (|(fderiv ℝ c.symm y).det| * f (c.symm y))-
      Real.log (obsRef ν P ρ (K y)*gaussianComplement r (split₀ y).2)
    let raw := fun y : S=>Real.log (f y)-Real.log (heat ν 1 y.1*stdDensity y.2)
    let score := fun w : H=>(toDual ℝ H).symm
      (fderiv ℝ (obs ∘ G) w-fderiv ℝ (raw ∘ G) (C.symm w))
    ∃ M : H→ReadIdx n→X, Continuous M ∧
      (∀w,Marked ν R P e j (K (G w)) ((fderiv ℝ raw (c.symm (G w))).comp I) (M w)) ∧
      ∀ γ : Measure H,
        (∫⁻w,ENNReal.ofReal (‖score w‖^2) ∂γ) ≤
          ENNReal.ofReal ((3*(n:ℝ)+2)*(2*(2+2*(n:ℝ)))^2)*
            ∑i,∫⁻w,ENNReal.ofReal (‖M w i‖^2) ∂γ := by
  intro K I split₀ c G C obs raw g
  let ref₀ := fun y : S=>rawRef ν (K y)*gaussianComplement r (split₀ y).2
  have hRef (y : S) : ref₀ y=heat ν 1 y.1*stdDensity y.2 := (actual_ref r hr ν y).symm
  let raw₀ := fun y : S=>Real.log (f y)-Real.log (ref₀ y)
  have hEq : raw₀=raw := by funext y; simp only [raw₀,raw,hRef]
  have hRaw₀ : ContDiff ℝ 2 raw₀ := by rw [hEq]; exact hRaw
  obtain ⟨hObs,m,hm,hM⟩ := VisitStackParallelLag.actual_family B hρ K I (pack_fill r hr)
    (gaussianComplement r) (gaussianComplement_pos r) f hf hRaw₀
  let M := m ∘ G
  have hM' : Continuous M := hm.comp G.continuous
  have hO : Differentiable ℝ obs := hObs
  have hR : Differentiable ℝ raw := hRaw.differentiable (by norm_num)
  refine ⟨M,hM',?_,fun γ=>?_⟩
  · intro w
    have h := (hM (G w)).1
    change Marked ν R P e j (K (G w)) ((fderiv ℝ raw₀ (c.symm (G w))).comp I) (M w) at h
    rwa [hEq] at h
  · let J₀ := select (d:=d) r
    refine VisitStackLagOmegaPrice.output (scaled R P) hP γ J₀ (select_norm r) M g ?_ ?_
    · apply Filter.Eventually.of_forall
      intro w v
      have hy : G (C.symm w)=c.symm (G w) := G.apply_symm_apply _
      have hL := (hM (G w)).2 (G v)
      change fderiv ℝ obs (G w) (G v)-fderiv ℝ raw₀ (c.symm (G w)) (G v)=_ at hL
      rw [hEq] at hL
      have hRow : VisitStackScaledReadIdentity.scaleReads R (VisitStackTapeLagRouting.read P (K (G v))) =
          outRead (scaled R P) (J₀ v) := actual_read r hr R P v.fst v.snd
      change inner ℝ ((toDual ℝ H).symm
        (fderiv ℝ (obs ∘ G) w-fderiv ℝ (raw ∘ G) (C.symm w))) v=_
      rw [toDual_symm_apply,_root_.sub_apply,
        fderiv_comp w (hO (G w)) G.differentiableAt,
        fderiv_comp (C.symm w) (hR (G (C.symm w))) G.differentiableAt]
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.fderiv,hy]
      rw [hRow] at hL
      exact hL
    · intro i
      exact (((continuous_apply i).comp hM').norm.pow 2).measurable.ennreal_ofReal.aemeasurable
end
end ColdStartV13.VisitStackFullLagPrice
#print axioms ColdStartV13.VisitStackFullLagPrice.actual
