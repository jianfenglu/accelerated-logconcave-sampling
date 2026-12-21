import ColdStartV13.VisitStackNativeDetBook
import ColdStartV13.VisitStackThermalProgram
import ColdStartV13.VisitStackLocalReferenceFactor

namespace ColdStartV13.VisitStackActualReferenceProduct
open Set MeasureTheory ProbabilityTheory Finset ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackNativeFibreChart ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackScaledExtension
open ColdStartV13.VisitStackScheduledReference ColdStartV13.VisitStackConditionalReference
open ColdStartV13.VisitStackTriangularDet ColdStartV13.VisitStackNativeDetBook
open ColdStartV13.VisitStackLocalReferenceFactor ColdStartV13.VisitStackThermalProgram
open ColdStartV13.VisitFreshPullback ColdStartV13.GaussianObservationTwo
open scoped ContDiff BigOperators
noncomputable section
set_option maxHeartbeats 1400000
variable {d : ℕ}
local notation "E" => Space d

def origin : {n : ℕ}→Tape E n→E
  | 0,y => y.1
  | _+1,y => origin y.1

def gammaTape : {n : ℕ}→Tape E n→ℝ
  | 0,y => gaussianPDF' y.2
  | _+1,y => gammaTape y.1*gaussianPairPDF y.2

def rawRef (μ : Measure E) {n : ℕ} (y : Tape E n) : ℝ :=
  heat μ 1 (origin y)*gammaTape y

def obsRef (μ : Measure E) {n : ℕ} (P : Program E n) (r : ℝ) (y : Tape E n) : ℝ :=
  heat μ r (center P y)*gammaTape y

/-- Each scalar defect is the original conditional log RN factor,
not an independent variable per marked coordinate. The preceding
tape, outgoing gauge, gain, and actual C³ local chart are pinned. -/
inductive Book (μ : Measure E) : {n : ℕ}→Radii n→Program E n→ℝ→
    (Tape E n≃Tape E n)→(Fin (n+1)→Tape E n→ℝ)→Prop
  | root (t : ℝ) (ht : t∈Icc (0:ℝ) (1/2)) (f : E×E→E) (θ : E→E≃ᵐE)
      (h : ∀z : E×E,θ z.1 z.2=f z)
      (hf : ContDiff ℝ 3 (fun z : E×E=>θ z.1 z.2))
      (hi : ContDiff ℝ 3 (fun z : E×E=>(θ z.1).symm z.2)) :
      Book μ .root (.root t f) (Real.sqrt (1-t^2)) (extend (Equiv.refl E) id (fun x=>(θ x).toEquiv))
        (fun _ y=>rootDefect μ t (θ y.1) y.1 y.2)
  | append {n : ℕ} {R : Radii n} {P : Program E n} {r : ℝ} {c : Tape E n≃Tape E n}
      {j : Fin (n+1)→Tape E n→ℝ}
      (B : Book μ R P r c j) (hc : ContDiff ℝ 3 c.symm) (hr : 0<r)
      (g h : ℝ) (hg : g^2+h^2<1) (f : E×(E×E)→E×E) (θ : E→(E×E)≃ᵐ(E×E))
      (hθ : ∀z : E×(E×E),θ z.1 z.2=f z)
      (hf : ContDiff ℝ 3 (fun z : E×(E×E)=>θ z.1 z.2))
      (hi : ContDiff ℝ 3 (fun z : E×(E×E)=>(θ z.1).symm z.2)) :
      Book μ (R.append r hr) (.block P (r*g) (r*h) f) (r*noiseScale g h)
        (extend c (center P) (fun x=>(θ x).toEquiv))
        (Fin.snoc (fun i z=>j i z.1) (fun z=>pairDefect μ r g h (θ (center P z.1)) (center P z.1) z.2))

private theorem fibre₂ {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : E×B→B} (h : ContDiff ℝ 3 f) (x : E) :
    Differentiable ℝ (fun w=>f (x,w)) :=
  (h.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

private theorem id_abs (x : E) : |(fderiv ℝ (id:E→E) x).det|=1 := by
  rw [fderiv_id]
  change |LinearMap.det (LinearMap.id : E→ₗ[ℝ]E)|=1
  simp

theorem physical_smooth {n : ℕ} {P : Program E n} {c : Tape E n≃Tape E n}
    {J : Fin (n+1)→Tape E n→ℝ} (D : Physical P c J) :
    ContDiff ℝ 3 c ∧ ContDiff ℝ 3 c.symm := by
  induction D with
  | root r f e he hf hi =>
    exact extend_jets (Equiv.refl E) id e contDiff_id contDiff_id contDiff_id hf hi
  | @block n P c J D a b f e he hf hi ih =>
    exact tape_extend_jets c (center P) e ih.1 ih.2 (center_smooth P) hf hi


/-- The chart along the exact thermal word is the one from the
native physical determinant book, including each fixed-center
joint inverse. This step introduces no separately selected chart. -/
theorem of_native {μ : Measure E} {n : ℕ} {R : Radii n} {P : Program E n}
    {r : ℝ} {c : Tape E n≃Tape E n} {J : Fin (n+1)→Tape E n→ℝ}
    (T : Thermal R P r) (D : Physical P c J) :
    ∃ j,Book μ R P r c j := by
  induction T with
  | root t ht f =>
    cases D with
    | root _ _ e h hf hi =>
      let θ : E→E≃ᵐE := fun x=>⟨e x,
        ((hf.comp (contDiff_const.prodMk contDiff_id)).continuous).measurable,
        ((hi.comp (contDiff_const.prodMk contDiff_id)).continuous).measurable⟩
      exact ⟨_,.root t ht f θ h hf hi⟩
  | append T hr g h hg f ih =>
    cases D with
    | block D _ _ _ e he hf hi =>
      obtain ⟨j,hh⟩ := ih D
      let θ : E→(E×E)≃ᵐ(E×E) := fun x=>⟨e x,
        ((hf.comp (contDiff_const.prodMk contDiff_id)).continuous).measurable,
        ((hi.comp (contDiff_const.prodMk contDiff_id)).continuous).measurable⟩
      exact ⟨_,.append hh (physical_smooth D).2 hr g h hg f θ he hf hi⟩

/-- Exact telescoped conditional Gaussian reference on the same
recursive actual chart. Every determinant is paid once, and the
terminal variance and observed center are the physical ones. -/
theorem actual {μ : Measure E} [IsProbabilityMeasure μ] {n : ℕ}
    {R : Radii n} {P : Program E n} {r : ℝ} {c : Tape E n≃Tape E n}
    {j : Fin (n+1)→Tape E n→ℝ} (B : Book μ R P r c j) :
    ∀ y, |(fderiv ℝ c.symm y).det| * rawRef μ (c.symm y) =
      obsRef μ P r y * ∏ i, Real.exp (j i y) := by
  induction B with
  | root t ht f θ h hf hi =>
    intro y
    let e : E→E≃E := fun x=>(θ x).toEquiv
    have hDet := inverse_append (Equiv.refl E) id e y differentiableAt_id differentiableAt_id
      (hi.differentiable (by simp) (y.1,y.2))
    have hr := root_factor μ ht (θ y.1) y.1 y.2 (fibre₂ hf y.1 _) (fibre₂ hi y.1 _)
    rw [Fin.prod_univ_one]
    change |(fderiv ℝ (extend (Equiv.refl E) id e).symm y).det| * rawRef μ (n:=0)
      ((extend (Equiv.refl E) id e).symm y)=_
    rw [hDet]
    change (|(fderiv ℝ (id:E→E) y.1).det| * |(fderiv ℝ (θ y.1).symm y.2).det|)*
      (heat μ 1 y.1*gaussianPDF' ((θ y.1).symm y.2)) =
      (heat μ (Real.sqrt (1-t^2)) (y.1+t • y.2)*gaussianPDF' y.2)*
        Real.exp (rootDefect μ t (θ y.1) y.1 y.2)
    rw [id_abs,one_mul]
    linear_combination hr
  | @append n R P r c j B hc hr g h hg f θ hθ hf hi ih =>
    intro y
    let e : E→(E×E)≃(E×E) := fun a=>(θ a).toEquiv
    let x := center P y.1
    let q := (θ x).symm y.2
    let K := |(fderiv ℝ c.symm y.1).det|
    let L := |(fderiv ℝ (θ x).symm y.2).det|
    have hDet := inverse_append c (center P) e y (hc.differentiable (by simp) _)
      ((center_smooth P).differentiable (by simp) _) (hi.differentiable (by simp) _)
    have hLoc := pair_factor μ hr hg (θ x) x y.2 (fibre₂ hf x _) (fibre₂ hi x _)
    have hCenter : center (.block P (r*g) (r*h) f) y=x+r • (g • y.2.1+h • y.2.2) := by
      change x+(r*g) • y.2.1+(r*h) • y.2.2=_
      rw [smul_add,smul_smul,smul_smul,add_assoc]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last]
    change |(fderiv ℝ (extend c (center P) e).symm y).det| * rawRef μ (n:=n+1) ((extend c (center P) e).symm y)=_
    rw [hDet]
    change (K*L)*(heat μ 1 (origin (c.symm y.1))*(gammaTape (c.symm y.1)*gaussianPairPDF q))=
      obsRef μ (.block P (r*g) (r*h) f) (r*noiseScale g h) y*
        ((∏i,Real.exp (j i y.1))*Real.exp (pairDefect μ r g h (θ x) x y.2))
    calc
      _ = (K*rawRef μ (c.symm y.1))*
          (L*gaussianPairPDF q*heat μ r x)/(heat μ r x) := by
        dsimp only [rawRef]
        field_simp [(heat_pos μ hr x).ne']
      _ = _ := by
        rw [show K*rawRef μ (c.symm y.1)=obsRef μ P r y.1*(∏i,Real.exp (j i y.1)) from ih y.1,
          show L*gaussianPairPDF q*heat μ r x = _ from hLoc]
        simp only [obsRef,hCenter,gammaTape]
        change (heat μ r x*gammaTape y.1*(∏i,Real.exp (j i y.1))*
          ((heat μ (r*noiseScale g h) (x+r • (g • y.2.1+h • y.2.2))*gaussianPairPDF y.2)*
            Real.exp (pairDefect μ r g h (θ x) x y.2)))/(heat μ r x)=_
        field_simp [(heat_pos μ hr x).ne']
end
end ColdStartV13.VisitStackActualReferenceProduct
#print axioms ColdStartV13.VisitStackActualReferenceProduct.actual

#print axioms ColdStartV13.VisitStackActualReferenceProduct.of_native
