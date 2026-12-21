import ColdStartV13.VisitStackActualReferenceProduct
import ColdStartV13.VisitStackTapeLagRouting
import ColdStartV13.VisitStackActualGainLag

namespace ColdStartV13.VisitStackBookLagStep
open Set MeasureTheory ProbabilityTheory Finset ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackObservedLagSum ColdStartV13.VisitStackActualReferenceProduct
open ColdStartV13.VisitStackLocalReferenceFactor ColdStartV13.VisitStackLocalLagLift
open ColdStartV13.VisitStackActualGainLag
open ColdStartV13.VisitFreshPiola ColdStartV13.VisitFreshOutputEnergy
open ColdStartV13.VisitFreshPullback ColdStartV13.GaussianObservation
open scoped ContDiff BigOperators
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "Y" => X×B

def rawTail (p : Tape X (n+1)→L[ℝ]ℝ) : B→L[ℝ]ℝ :=
  p.comp (ContinuousLinearMap.inr ℝ (Tape X n) B)

def rawPrefix (p : Tape X (n+1)→L[ℝ]ℝ) : Tape X n→L[ℝ]ℝ :=
  p.comp (ContinuousLinearMap.inl ℝ (Tape X n) B)

/-- The exact local conditional density defect in the last position of Book.
The terminal gain can be any original cube gain, not only an output edge
or a zero-gain flow clock. -/
theorem last_row (P : Program X n) (c : Tape X n≃Tape X n)
    (μ : Measure X) (r g₁ g₂ : ℝ) (θ : X→B≃ᵐB)
    (y v : Tape X (n+1)) (p : Tape X (n+1)→L[ℝ]ℝ)
    (hInv : DifferentiableAt ℝ (extend c (center P) (fun x=>(θ x).toEquiv)).symm y)
    (hF : ContDiff ℝ 1 (fun a : Y=>θ a.1 a.2))
    (hI : ContDiff ℝ 1 (fun a : Y=>(θ a.1).symm a.2))
    (hJ : Differentiable ℝ (pairLog μ r g₁ g₂ θ))
    (hD : ∀z,(jac (fun a : Y=>θ a.1 a.2) z).det≠0) :
    let out := VisitStackTapeLagRouting.localOutCLM P
    let e := extend c (center P) (fun x=>(θ x).toEquiv)
    let z := (center P y.1,(e.symm y).2)
    let j := fun w : Tape X (n+1)=>pairDefect μ r g₁ g₂ (θ (center P w.1)) (center P w.1) w.2
    fderiv ℝ j y v=pairMark μ r g₁ g₂ θ z (rawTail p) (out v)+
      rawTail p (v.2-(fderiv ℝ e.symm y v).2) := by
  intro out e z j
  let q := VisitStackLocalLagLift.chart (fun x=>(θ x).toEquiv)
  have hQ : Differentiable ℝ q.symm :=
    (contDiff_fst.prodMk hI).differentiable (by simp)
  have hG := (hQ (out y)).comp y out.differentiableAt
  have hLast := VisitStackTapeLagRouting.inverse_last P c (fun x=>(θ x).toEquiv) y v hInv hG
  have hOut (w : Tape X (n+1)) : out w=(center P w.1,w.2) :=
    VisitStackTapeLagRouting.localOut_eq P w
  have hZ : q.symm (out y)=z := by
    rw [hOut]
    exact VisitStackTapeLagRouting.input_local P c (fun x=>(θ x).toEquiv) y
  have hEq : j=fun w : Tape X (n+1)=>pairDefect μ r g₁ g₂ (θ (out w).1) (out w).1 (out w).2 := by
    funext w
    rw [hOut]
  have H := pair_pull μ r g₁ g₂ θ out y v (rawTail p) hF hI hJ hD
  dsimp only at H
  rw [hEq]
  have hv : (out v).2=v.2 := congrArg Prod.snd (hOut v)
  rw [show (VisitStackLocalLagLift.chart fun x=>(θ x).toEquiv).symm (out y)=z from hZ,hv,hLast] at H
  exact H

/-- Passing from a retained prefix to the actual next block splits the
*same* raw source covector into its prefix and last-block restrictions.
This is the single stage of the triangular covector telescope. -/
theorem append_sum (P : Program X n) (c : Tape X n≃Tape X n) (θ : X→B≃ᵐB)
    (y v : Tape X (n+1)) (p : Tape X (n+1)→L[ℝ]ℝ)
    (j : Fin (n+1)→Tape X n→ℝ) (k : Tape X (n+1)→ℝ)
    (m₀ m₁ : ℝ) (hc : DifferentiableAt ℝ c.symm y.1)
    (hInv : DifferentiableAt ℝ (extend c (center P) (fun x=>(θ x).toEquiv)).symm y)
    (hJ : ∀i,DifferentiableAt ℝ (j i) y.1)
    (hPrefix : (∑i,fderiv ℝ (j i) y.1 v.1)=m₀+rawPrefix p (v.1-fderiv ℝ c.symm y.1 v.1))
    (hTail : fderiv ℝ k y v=m₁+rawTail p
      (v.2-(fderiv ℝ (extend c (center P) (fun x=>(θ x).toEquiv)).symm y v).2)) :
    let e : Tape X (n+1)≃Tape X (n+1) := extend c (center P) (fun x=>(θ x).toEquiv)
    let J : Fin (n+2)→Tape X (n+1)→ℝ := Fin.snoc (fun i w=>j i w.1) k
    (∑i,fderiv ℝ (J i) y v)=m₀+m₁+p (v-fderiv ℝ e.symm y v) := by
  intro e J
  have hP := VisitStackTapeLagRouting.inverse_prefix P c (fun x=>(θ x).toEquiv) y v hc hInv
  have hr (i : Fin (n+1)) : fderiv ℝ (J i.castSucc) y v=fderiv ℝ (j i) y.1 v.1 := by
    simp only [J,Fin.snoc_castSucc]
    exact congrArg (fun L : Tape X (n+1)→L[ℝ]ℝ=>L v)
      (((hJ i).hasFDerivAt.comp y (hasFDerivAt_fst (𝕜:=ℝ) (p:=y))).fderiv)
  have hL : J (Fin.last (n+1))=k := Fin.snoc_last _ _
  rw [Fin.sum_univ_castSucc,Finset.sum_congr rfl (fun i _=>hr i),hL,hPrefix,hTail]
  rw [show fderiv ℝ c.symm y.1 v.1=(fderiv ℝ e.symm y v).1 from hP.symm]
  have hp : rawPrefix p (v.1-(fderiv ℝ e.symm y v).1)+
      rawTail p (v.2-(fderiv ℝ e.symm y v).2)=p (v-fderiv ℝ e.symm y v) := by
    let w : Tape X (n+1) := v-fderiv ℝ e.symm y v
    change p (w.1,0)+p (0,w.2)=p w
    have hsplit : (show Tape X (n+1) from (w.1,0))+(show Tape X (n+1) from (0,w.2))=w := by
      change ((w.1,0)+(0,w.2) : Tape X n×B)=w
      exact Prod.ext (add_zero _) (zero_add _)
    exact (map_add p _ _).symm.trans (congrArg p hsplit)
  change m₀+rawPrefix p (v.1-(fderiv ℝ e.symm y v).1)+
    (m₁+rawTail p (v.2-(fderiv ℝ e.symm y v).2))=m₀+m₁+p (v-fderiv ℝ e.symm y v)
  linarith only [hp]

end
end ColdStartV13.VisitStackBookLagStep
#print axioms ColdStartV13.VisitStackBookLagStep.last_row
#print axioms ColdStartV13.VisitStackBookLagStep.append_sum
