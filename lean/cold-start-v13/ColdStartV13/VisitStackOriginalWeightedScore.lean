import ColdStartV13.VisitStackFullSourceLaw

namespace ColdStartV13.VisitStackOriginalWeightedScore
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitTraceExtension ColdStartV13.VisitStackParallelDet
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackFullLagPrice ColdStartV13.VisitStackFullSourceLaw
open ColdStartV13.VisitStackActualReferenceProduct ColdStartV13.VisitStackConditionalReference
open ColdStartV13.VisitNativeChronologicalBridge ColdStartV13.VisitPhysicalDiagonalMark
open ColdStartV13.VisitComplementDensity ColdStartV13.VisitStackNativeComplementFactor
open ColdStartV13.RelativeDeBruijn
open scoped ContDiff RealInnerProductSpace
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m
local notation "H" => WithLp 2 S
local notation "T" => Tape X n

/-- The unscaled components are taken from the two original relative
likelihoods at the identical physical observation, not from a marginal. -/
def difference (ν : Measure X) (P : Program X n) (ρ : ℝ)
    (r : Slots m n) (hr : r.rows.Nodup) (e : T≃T) (f : S→ℝ) (y : S) : S→L[ℝ]ℝ :=
  fderiv ℝ (observedLog ν P ρ r hr e f) y -
    fderiv ℝ (rawLog ν f) ((fitted r hr e).symm y)

def dx (p : S→L[ℝ]ℝ) : X :=
  (toDual ℝ X).symm (p.comp (ContinuousLinearMap.inl ℝ X A))

def dA (p : S→L[ℝ]ℝ) : A :=
  (toDual ℝ A).symm (p.comp (ContinuousLinearMap.inr ℝ X A))

theorem split_test (p : S→L[ℝ]ℝ) (w : S) :
    p w=inner ℝ (dx p) w.1+inner ℝ (dA p) w.2 := by
  unfold dx dA
  rw [toDual_symm_apply,toDual_symm_apply]
  change p w=p (w.1,0)+p (0,w.2)
  rw [←map_add]
  exact congrArg p (Prod.ext (add_zero _).symm (zero_add _).symm)

private theorem observed_differentiable {ν : Measure X} [IsProbabilityMeasure ν]
    {R : Radii n} {P : Program X n} {ρ : ℝ} {e : T≃T} {j : Fin (n+1)→T→ℝ}
    (B : Book ν R P ρ e j) (hρ : 0<ρ) (r : Slots m n) (hr : r.rows.Nodup)
    (f : S→ℝ) (hf : ∀w,0<f w) (hR : ContDiff ℝ 2 (rawLog ν f)) :
    Differentiable ℝ (observedLog ν P ρ r hr e f) := by
  let ref₀ := fun y : S=>rawRef ν (r.pack y)*
    gaussianComplement r ((split r.pack r.fill (pack_fill r hr)) y).2
  have hRef (y : S) : ref₀ y=heat ν 1 y.1*stdDensity y.2 := (actual_ref r hr ν y).symm
  let raw₀ := fun y : S=>Real.log (f y)-Real.log (ref₀ y)
  have hEq : raw₀=rawLog ν f := by funext y; simp only [raw₀,rawLog,hRef]
  have hRaw₀ : ContDiff ℝ 2 raw₀ := by rw [hEq]; exact hR
  exact (VisitStackParallelLag.actual_family B hρ r.pack r.fill (pack_fill r hr)
    (gaussianComplement r) (gaussianComplement_pos r) f hf hRaw₀).1

/-- Exact radius-paid pair on the original full observation.
The inverse radius acts on the array score once, and never on position. -/
theorem components {ν : Measure X} [IsProbabilityMeasure ν]
    {R : Radii n} {P : Program X n} {ρ : ℝ} {e : T≃T} {j : Fin (n+1)→T→ℝ}
    (B : Book ν R P ρ e j) (hρ : 0<ρ) (r : Slots m n) (hr : r.rows.Nodup)
    (f : S→ℝ) (hf : ∀w,0<f w) (hR : ContDiff ℝ 2 (rawLog ν f)) (w : H) :
    let G := undo (d:=d) r R
    let s := assignedRadius r R
    let D := scale (d:=d) s (fun k=>(assignedRadius_pos r R k).ne')
    let p := difference ν P ρ r hr e f (G w)
    scaledScore ν R P ρ r hr e f w=WithLp.toLp 2 (dx p,D.symm (dA p)) := by
  intro G s D p
  let C := fitted r hr e
  let C₀ := (G.toEquiv.trans C).trans G.symm.toEquiv
  let F := observedLog ν P ρ r hr e f
  let f₀ := rawLog ν f
  have hO : Differentiable ℝ F := observed_differentiable B hρ r hr f hf hR
  have hQ : Differentiable ℝ f₀ := hR.differentiable (by norm_num)
  have hy : G (C₀.symm w)=C.symm (G w) := G.apply_symm_apply _
  apply ext_inner_right ℝ
  intro v
  change inner ℝ ((toDual ℝ H).symm
    (fderiv ℝ (F ∘ G) w-fderiv ℝ (f₀ ∘ G) (C₀.symm w))) v =
    inner ℝ (WithLp.toLp 2 (dx p,D.symm (dA p))) v
  rw [toDual_symm_apply,WithLp.prod_inner_apply,_root_.sub_apply,
    fderiv_comp w (hO (G w)) G.differentiableAt,
    fderiv_comp (C₀.symm w) (hQ (G (C₀.symm w))) G.differentiableAt]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.fderiv,hy]
  change p (G v) =inner ℝ (dx p) v.fst+inner ℝ (D.symm (dA p)) v.snd
  rw [split_test p (G v)]
  change inner ℝ (dx p) v.fst+inner ℝ (dA p) (D.symm v.snd) =
    inner ℝ (dx p) v.fst+inner ℝ (D.symm (dA p)) v.snd
  have hS : D.symm.toContinuousLinearMap.adjoint=D.symm.toContinuousLinearMap :=
    undo_adjoint s (fun k=>(assignedRadius_pos r R k).ne')
  have hD := D.symm.toContinuousLinearMap.adjoint_inner_left (dA p) v.snd
  rw [hS] at hD
  have hSym : inner ℝ (dA p) (D.symm v.snd)=inner ℝ (D.symm (dA p)) v.snd := calc
    _=inner ℝ (D.symm v.snd) (dA p) := real_inner_comm _ _
    _=inner ℝ v.snd (D.symm (dA p)) := hD
    _=_ := real_inner_comm _ _
  exact congrArg (fun x=>inner ℝ (dx p) v.fst+x) hSym

theorem squared {ν : Measure X} [IsProbabilityMeasure ν]
    {R : Radii n} {P : Program X n} {ρ : ℝ} {e : T≃T} {j : Fin (n+1)→T→ℝ}
    (B : Book ν R P ρ e j) (hρ : 0<ρ) (r : Slots m n) (hr : r.rows.Nodup)
    (f : S→ℝ) (hf : ∀w,0<f w) (hR : ContDiff ℝ 2 (rawLog ν f)) (w : H) :
    let G := undo (d:=d) r R
    let s := assignedRadius r R
    let D := scale (d:=d) s (fun k=>(assignedRadius_pos r R k).ne')
    let p := difference ν P ρ r hr e f (G w)
    ‖scaledScore ν R P ρ r hr e f w‖^2=‖dx p‖^2+‖D.symm (dA p)‖^2 := by
  intro G s D p
  have h := components B hρ r hr f hf hR w
  change scaledScore ν R P ρ r hr e f w=WithLp.toLp 2 (dx p,D.symm (dA p)) at h
  rw [h]
  exact WithLp.prod_norm_sq_eq_of_L2 _

end
end ColdStartV13.VisitStackOriginalWeightedScore
#print axioms ColdStartV13.VisitStackOriginalWeightedScore.split_test
#print axioms ColdStartV13.VisitStackOriginalWeightedScore.components
#print axioms ColdStartV13.VisitStackOriginalWeightedScore.squared
