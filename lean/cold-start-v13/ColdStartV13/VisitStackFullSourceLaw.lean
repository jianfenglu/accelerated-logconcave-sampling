import ColdStartV13.VisitStackFullLagPrice
import ColdStartV13.VisitFullArrayThirdChart

namespace ColdStartV13.VisitStackFullSourceLaw
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTraceExtension ColdStartV13.VisitStackParallelDet
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackActualReferenceProduct ColdStartV13.VisitStackConditionalReference
open ColdStartV13.VisitStackBookLagAssembly ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitStackNativeComplementFactor ColdStartV13.VisitStackFullLagPrice
open ColdStartV13.VisitFullArrayChart ColdStartV13.RelativeDeBruijn ColdStartV13.VisitStackScaledReadRows
open scoped ContDiff ENNReal BigOperators RealInnerProductSpace
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m
local notation "T" => Tape X n
local notation "H" => WithLp 2 S

def fitted (r : Slots m n) (hr : r.rows.Nodup) (e : T≃T) : S≃S :=
  parallelChart r.pack r.fill (pack_fill r hr) e

def imagePDF (c : S≃S) (f : S→ℝ) (y : S) : ℝ :=
  |(fderiv ℝ c.symm y).det| * f (c.symm y)

def rawLog (ν : Measure X) (f : S→ℝ) (y : S) : ℝ :=
  Real.log (f y)-Real.log (heat ν 1 y.1*stdDensity y.2)

def observedLog (ν : Measure X) (P : Program X n) (ρ : ℝ)
    (r : Slots m n) (hr : r.rows.Nodup) (e : T≃T) (f : S→ℝ) (y : S) : ℝ :=
  Real.log (imagePDF (fitted r hr e) f y) -
    Real.log (obsRef ν P ρ (r.pack y)*
      gaussianComplement r ((split r.pack r.fill (pack_fill r hr)) y).2)

def scaledScore (ν : Measure X) (R : Radii n) (P : Program X n) (ρ : ℝ)
    (r : Slots m n) (hr : r.rows.Nodup) (e : T≃T) (f : S→ℝ) (w : H) : H :=
  let G := undo (d:=d) r R
  let C := (G.toEquiv.trans (fitted r hr e)).trans G.symm.toEquiv
  (toDual ℝ H).symm (fderiv ℝ (observedLog ν P ρ r hr e f ∘ G) w-
    fderiv ℝ (rawLog ν f ∘ G) (C.symm w))

/-- The pushed source is on the very same tagged fitted chart.
The full observed PDF uses its actual inverse determinant. -/
theorem density (r : Slots m n) (hr : r.rows.Nodup) (e : T≃T)
    (he : ContDiff ℝ 3 e) (hi : ContDiff ℝ 3 e.symm)
    (Γ : Measure S) (f : S→ℝ) (hf : ∀z,0<f z) (hF : ContDiff ℝ 2 f)
    (hD : Γ=densityLaw (vol d m) f) :
    let c := fitted r hr e
    let f₁ := imagePDF c f
    Γ.map c=densityLaw (vol d m) f₁ ∧ ContDiff ℝ 2 f₁ ∧ ∀y,0<f₁ y := by
  intro c f₁
  obtain ⟨hc,hci⟩ := parallelChart_jets (r.pack (d:=d)) r.fill (pack_fill r hr) e he hi
  let : (vol d m).IsAddHaarMeasure := by unfold vol; infer_instance
  rw [hD]
  exact positive_C2_density_of_chart (vol d m) c hc hci f hF hf

/-- Full scaled source score versus observed score, under the
original pushed law itself. The original fitted mass and the local
physical mark at every raw point use the exact same equivalence. -/
theorem actual {ν : Measure X} [IsProbabilityMeasure ν] {R : Radii n}
    {P : Program X n} {ρ : ℝ} {e : T≃T} {j : Fin (n+1)→T→ℝ}
    (B : Book ν R P ρ e j) (hρ : 0<ρ) (hP : weightsOk (scaled R P))
    (r : Slots m n) (hr : r.rows.Nodup)
    (Γ : Measure S) (f : S→ℝ) (hf : ∀z,0<f z)
    (hRaw : ContDiff ℝ 2 (rawLog ν f)) :
    let c := fitted r hr e
    let G := undo (d:=d) r R
    let γ := (Γ.map c).map G.symm
    ∃ M : H→ReadIdx n→X, Continuous M ∧
      (∀y : S,Marked ν R P e j (r.pack (c y))
        ((fderiv ℝ (rawLog ν f) y).comp r.fill) (M (G.symm (c y)))) ∧
      (∫⁻w,ENNReal.ofReal (‖scaledScore ν R P ρ r hr e f w‖^2) ∂γ) ≤
        ENNReal.ofReal ((3*(n:ℝ)+2)*(2*(2+2*(n:ℝ)))^2)*
          ∑i,∫⁻w,ENNReal.ofReal (‖M w i‖^2) ∂γ := by
  intro c G γ
  obtain ⟨M,hM,hMarks,hPaid⟩ := VisitStackFullLagPrice.actual B hρ hP r hr f hf hRaw
  refine ⟨M,hM,?_,hPaid γ⟩
  intro y
  have h := hMarks (G.symm (c y))
  change Marked ν R P e j (r.pack (G (G.symm (c y))))
    ((fderiv ℝ (rawLog ν f) (c.symm (G (G.symm (c y))))).comp r.fill) (M (G.symm (c y))) at h
  rw [G.apply_symm_apply,c.symm_apply_apply] at h
  exact h

end
end ColdStartV13.VisitStackFullSourceLaw
#print axioms ColdStartV13.VisitStackFullSourceLaw.density
#print axioms ColdStartV13.VisitStackFullSourceLaw.actual
