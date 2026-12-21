import ColdStartV13.VisitStackOriginalEndpointScore
import ColdStartV13.VisitStackMarkArrayOnly

namespace ColdStartV13.VisitStackAuxiliarySamePaidMomentum
open MeasureTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitStackBookLagAssembly ColdStartV13.VisitTraceExtension
open ColdStartV13.VisitStackScaledReadRows ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackActualReferenceProduct
open ColdStartV13.VisitStackFullLagPrice ColdStartV13.VisitStackFullSourceLaw
open ColdStartV13.VisitStackOriginalEndpointScore ColdStartV13.VisitStackMarkArrayOnly
open scoped RealInnerProductSpace ENNReal BigOperators ContDiff
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "T" => Tape X n
local notation "S" => X×A
local notation "H" => WithLp 2 S

/-- The same observed Book row vectors supplying the actual full score
price use just the canonical source momentum covector on every inserted
raw direction. This keeps the witness M and its numerical norm together. -/
def Witness (ν : Measure X) (R : Radii n) (P : Program X n) (ρ : ℝ)
    (e : T≃T) (j : Fin (n+1)→T→ℝ) (r : Slots m n) (hr : r.rows.Nodup)
    (Γ : Measure S) (f : S→ℝ) (Z : S→A) : Prop :=
  let c := fitted r hr e
  let G := undo (d:=d) r R
  let γ := (Γ.map c).map G.symm
  ∃ M : H→ReadIdx n→X, Continuous M ∧
    ((∫⁻w,ENNReal.ofReal (‖scaledScore ν R P ρ r hr e f w‖^2) ∂γ) ≤
      ENNReal.ofReal ((3*(n:ℝ)+2)*(2*(2+2*(n:ℝ)))^2)*
        ∑i,∫⁻y,ENNReal.ofReal (‖M (G.symm (c y)) i‖^2) ∂Γ) ∧
    ∀ᵐ y ∂Γ, Marked ν R P e j (r.pack (c y))
      ((arrayCovector (Z y)).comp r.fill) (M (G.symm (c y)))

theorem of_paid (ν : Measure X) (R : Radii n) (P : Program X n) (ρ : ℝ)
    (e : T≃T) (j : Fin (n+1)→T→ℝ) (r : Slots m n) (hr : r.rows.Nodup)
    (Γ : Measure S) (f : S→ℝ) (Z : S→A)
    (he : ContDiff ℝ 3 e) (hi : ContDiff ℝ 3 e.symm)
    (hPaid : Paid ν R P ρ e j r hr Γ f)
    (hZ : ∀ᵐ y ∂Γ,∀ v : A,fderiv ℝ (rawLog ν f) y (0,v)=inner ℝ (Z y) v) :
    Witness ν R P ρ e j r hr Γ f Z := by
  obtain ⟨_,_,_,_,_,M,hC,hM,hI⟩ := hPaid
  let c := fitted r hr e
  let G := undo (d:=d) r R
  let γ := (Γ.map c).map G.symm
  have hc : Measurable c :=
    (parallelChart_jets (r.pack (d:=d)) r.fill (pack_fill r hr) e he hi).1.continuous.measurable
  have hG : Measurable G.symm := G.symm.continuous.measurable
  have hPull (i : ReadIdx n) :
      (∫⁻w,ENNReal.ofReal (‖M w i‖^2) ∂γ)=
        ∫⁻y,ENNReal.ofReal (‖M (G.symm (c y)) i‖^2) ∂Γ := by
    let F := fun w : H=>ENNReal.ofReal (‖M w i‖^2)
    have hF : Measurable F :=
      ((((continuous_apply i).comp hC).norm.pow 2).measurable).ennreal_ofReal
    change (∫⁻ w,F w ∂(Γ.map c).map G.symm)=_
    rw [lintegral_map hF hG]
    exact lintegral_map (show Measurable (fun y : S=>F (G.symm y)) from hF.comp hG) hc
  refine ⟨M,hC,?_,?_⟩
  · have hSum :
        (∑ i,∫⁻ w,ENNReal.ofReal (‖M w i‖^2) ∂γ)=
          ∑ i,∫⁻ y,ENNReal.ofReal (‖M (G.symm (c y)) i‖^2) ∂Γ :=
      Finset.sum_congr rfl (fun i _=>hPull i)
    exact hI.trans_eq (congrArg (fun p : ℝ≥0∞=>
      ENNReal.ofReal ((3*(n:ℝ)+2)*(2*(2+2*(n:ℝ)))^2)*p) hSum)
  · filter_upwards [hZ] with y hy
    exact VisitStackMarkArrayOnly.ambient r (fderiv ℝ (rawLog ν f) y) (Z y) hy (hM y)
end
end ColdStartV13.VisitStackAuxiliarySamePaidMomentum
#print axioms ColdStartV13.VisitStackAuxiliarySamePaidMomentum.of_paid
