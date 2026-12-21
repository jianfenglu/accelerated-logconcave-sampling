import ColdStartV13.VisitCoefficientNativeValueRows

namespace ColdStartV13.VisitCoefficientFullCubeFeedback
open Set MeasureTheory ProbabilityTheory Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ComparisonTableBounds (scheduled_row_inputs rowBound)
open ColdStartV13.VisitGrid ColdStartV13.Quadrature ColdStartV13.QuadratureTensor ColdStartV13.VisitShift
open ColdStartV13.QuadratureError (node_mem_unitInterval)
open ColdStartV13.VisitFreshLocalRows (Times pairWeights pair_weights_le)
open ColdStartV13.VisitFreshLiteralPair (correction)
open ColdStartV13.VisitFreshOrderedLaw (pairRead)
open ColdStartV13.VisitCoefficientLocalCPrecision (frame_price sample werr gerr damp)
open ColdStartV13.VisitCoefficientNativeValueRows (G gerr_eq)
open ColdStartV13.VisitCoefficientGaussianNodeTransfer (solved_from_two)
open ColdStartV13.VisitCoefficientInteriorNodeCancel (grid)
open ColdStartV13.VisitGaussianOrderedCubeTable (table)
open ColdStartV13.VisitCoefficientLocalNativeLagThreshold (Genuine)
open ColdStartV13.VisitCoefficientNativePortEnd (pair_cost)
open ColdStartV13.VisitGaussianInitialMismatch (rms mem_linear linear_error)
open ColdStartV13.LocalZeroGainBlock (actualForce)
open ColdStartV13.VisitFreshFittedClock (coord)
open scoped NNReal ContDiff
noncomputable section
set_option maxHeartbeats 900000
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E

def fitted (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (u : Times) (x : E) (z : Z) :=
  z+correction C.frame hr hr1 u x z

def ordered (C : Data d) (r : ℝ) (u : Times) (A : ℝ→ℝ→E→E→E) (Ψ : ℝ→Z→Z) (x : E) (z : Z) :=
  pairRead A r x (time C.p (C.q^2) u.2.1) (tilt (C.q^2) C.L u.2.2) (Ψ u.1 z)

/-- Actual arbitrary Cube observation relative to the ordered physical
two-gain read of the identical input tape. Only the pre-existing raw
stencil errors remain as inputs; all column weights are the literal fit. -/
theorem feedback (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (x : E)
    (A : ℝ→ℝ→E→E→E) (φ : E→E≃E) (Ψ : E→ℝ→Z→Z) (HG : Genuine C r A φ Ψ)
    {eW eG : ℝ} (hW0 : 0≤eW) (hG0 : 0≤eG) :
    let Γ := (stdGaussian E).prod (stdGaussian E)
    let W := fun t v c => werr C r x (Ψ x) A t v c
    let G' := fun t c => G C r x (Ψ x) A t c
    (∀ (u : Times),MemLp (W u.1 u.2.1 u.2.2) 2 Γ ∧ rms Γ (W u.1 u.2.1 u.2.2)≤eW) →
    (∀ (t c : Icc (0:ℝ) 1),MemLp (G' t c) 2 Γ ∧ rms Γ (G' t c)≤eG) →
    ∀ u : Times,
      (∫ z,‖ordered C r u A (Ψ x) x z-fitted C hr hr1 u x z‖^2 ∂Γ)≤
        2*(max eW eG+(eW+eG)/3)^2 := by
  intro Γ W G' hW hG u
  obtain ⟨Y,Q,hY,hQ,_⟩:=VisitCoefficientGaussianNodeTransfer.native C hr hr1 x
  have hode := HG.2.1
  have hpres : ∀t∈Icc (0:ℝ) 1,MeasurePreserving (Ψ x t) Γ Γ :=
    fun t ht=>((HG.2.2.2 x).2 t ht).1
  have hF := solved_from_two C hr hr1 x Y Q hY hQ (Ψ x) A HG.1 hode hpres eW eG hW0 hG0
    (fun j=>hW (⟨_,node_mem_unitInterval ((2^C.p)^2) j.1⟩,
      ⟨_,node_mem_unitInterval (2^C.p) j.2.1⟩,⟨_,node_mem_unitInterval (2^C.p) j.2.2⟩))
    (fun j=>by
      change MemLp (gerr C r x (Ψ x) A j) 2 Γ ∧ _
      rw [gerr_eq]
      exact hG ⟨_,node_mem_unitInterval ((2^C.p)^2) j.1⟩ ⟨_,node_mem_unitInterval (2^C.p) j.2.2⟩)
  have hrow (j : Cube C.p) (z : Z) :
      table Q r x (Ψ x) j z=sample C r x (Ψ x) A j z :=
    (grid C hr hr1 x Y Q hY hQ (Ψ x) A HG.1 hode j z).1
  let F := fun (j : Cube C.p) (z : Z)=>actualForce C.frame hr hr1 (x,z) j-sample C r x (Ψ x) A j z
  let R := rowBound C.p C.q
  have hMa (j : Cube C.p) : MemLp (F j) 2 Γ := by
    have eq : F j=fun z=>actualForce C.frame hr hr1 (x,z) j-table Q r x (Ψ x) j z :=
      funext (fun z=>congrArg (fun b=>actualForce C.frame hr hr1 (x,z) j-b) (hrow j z).symm)
    rw [eq]
    exact (hF j).1
  obtain ⟨hLip,hR,hCon⟩:=frame_price C
  have hRa (j : Cube C.p) : rms Γ (F j)≤C.a*((eW+eG)/(1-C.a*R)) := by
    have eq : F j=fun z=>actualForce C.frame hr hr1 (x,z) j-table Q r x (Ψ x) j z :=
      funext (fun z=>congrArg (fun b=>actualForce C.frame hr hr1 (x,z) j-b) (hrow j z).symm)
    rw [eq]
    simpa only [hLip,hR,R] using (hF j).2
  have h90 : 90≤C.A := by have h:=C.hA; omega
  have hs := scheduled_row_inputs h90 C.k16 rfl C.cut
  let e := max eW eG+(eW+eG)/3
  have both (b : Bool) :
      let D := fun z=>coord b (fitted C hr hr1 u x z)-coord b (ordered C r u A (Ψ x) x z)
      MemLp D 2 Γ ∧ rms Γ D≤e := by
    intro D
    let w:=pairWeights C.p r C.q C.L u b
    let S:=if b then G' u.1 u.2.2 else W u.1 u.2.1 u.2.2
    have hw : (∑ j,|w j|)≤R :=
      pair_weights_le hr hr1 C.frame.q_pos C.frame.q_ceil C.frame.L_floor hs.2.2.2.2.1 hs.2.2.2.2.2.1 u b
    have hmS : MemLp S 2 Γ := by
      cases b
      · exact (hW u).1
      · exact (hG u.1 u.2.2).1
    have hS : rms Γ S≤max eW eG := by
      cases b
      · exact (hW u).2.trans (le_max_left _ _)
      · exact (hG u.1 u.2.2).2.trans (le_max_right _ _)
    have heq (z : Z) : D z=S z+∑j,w j • F j z := by
      cases b <;>
      simp only [D,fitted,ordered,coord,correction,pairRead,S,W,G',werr,G,pairWeights,w,F,
        Bool.false_eq_true,ite_false,ite_true,Prod.fst_add,Prod.snd_add,smul_sub,sum_sub_distrib,
        actualForce] <;> abel
    have hm := mem_linear Γ w F S D hMa hmS heq
    refine ⟨hm,(linear_error Γ w F hMa S D hmS hm heq).trans (add_le_add hS ?_)⟩
    refine le_trans (Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hRa j) (abs_nonneg _))) ?_
    rw [←Finset.sum_mul]
    exact damp C.pars.1.le hw (add_nonneg hW0 hG0) hCon
  exact pair_cost Γ (fitted C hr hr1 u x) (ordered C r u A (Ψ x) x) e
    (both false).1 (both true).1 (both false).2 (both true).2

end
end ColdStartV13.VisitCoefficientFullCubeFeedback
#print axioms ColdStartV13.VisitCoefficientFullCubeFeedback.feedback
