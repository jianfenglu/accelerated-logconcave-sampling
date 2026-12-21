import ColdStartV13.VisitStackBookLagStep
import ColdStartV13.VisitStackBookAtoms

namespace ColdStartV13.VisitStackBookLagAssembly
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackScaledReadIdentity ColdStartV13.VisitStackScaledReadRows
open ColdStartV13.VisitStackActualReferenceProduct ColdStartV13.VisitStackLocalReferenceFactor
open ColdStartV13.VisitStackActualGainLag ColdStartV13.VisitStackBookSourceSmooth
open ColdStartV13.VisitStackBookLagStep ColdStartV13.VisitStackPaidLagPacking
open ColdStartV13.VisitStackLocalLagLift ColdStartV13.VisitStackTapeLagRouting
open ColdStartV13.VisitStackNativeFibreChart ColdStartV13.VisitStackMarkContinuity
open ColdStartV13.VisitFreshPiola ColdStartV13.VisitFreshOutputEnergy
open scoped ContDiff BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

/-- Reified identification of every paid vector on the same source
array, physical chart and thermal reference. This is carried by the
assembled theorem so later numeric consumers cannot pick unrelated marks. -/
inductive Marked (μ : Measure X) : {n : ℕ}→Radii n→Program X n→
    (Tape X n≃Tape X n)→(Fin (n+1)→Tape X n→ℝ)→
    Tape X n→(Tape X n→L[ℝ]ℝ)→(ReadIdx n→X)→Prop
  | root (t : ℝ) (f : X×X→X) (θ : X→X≃ᵐX) (y : X×X) (p : (X×X)→L[ℝ]ℝ) :
      Marked μ .root (.root t f)
        (extend (Equiv.refl X) id (fun x=>(θ x).toEquiv))
        (fun _ w=>rootDefect μ t (θ w.1) w.1 w.2) y p
        (rootPaid (mark (fun x=>(θ x).toEquiv) (rootLog μ t θ)
          ((VisitStackLocalLagLift.chart (fun x=>(θ x).toEquiv)).symm y)
          (p.comp (ContinuousLinearMap.inr ℝ X X))))
  | append {n : ℕ} {R : Radii n} {P : Program X n} {c : Tape X n≃Tape X n}
      {j : Fin (n+1)→Tape X n→ℝ} {r : ℝ} (hr : 0<r) (g₁ g₂ : ℝ)
      (f : X×B→B) (θ : X→B≃ᵐB) (y : Tape X (n+1)) (p : Tape X (n+1)→L[ℝ]ℝ)
      (m : ReadIdx n→X) (hm : Marked μ R P c j y.1 (rawPrefix p) m) :
      Marked μ (R.append r hr) (.block P (r*g₁) (r*g₂) f)
        (extend c (center P) (fun x=>(θ x).toEquiv))
        (Fin.snoc (fun i w=>j i w.1) (fun w=>pairDefect μ r g₁ g₂ (θ (center P w.1)) (center P w.1) w.2))
        y p (appendMarks m (pairPaid r (pairMark μ r g₁ g₂ θ
          (center P y.1,((extend c (center P) (fun x=>(θ x).toEquiv)).symm y).2) (rawTail p))))

set_option maxHeartbeats 1200000 in
/-- Exact covector assembly on the genuine native thermal Book, with the
physical same-chart mark in every stage and the actual reference gain
in each j. The single retained p is restricted by the literal raw slot
projections. No prior global hRow field or change of Gaussian source. -/
theorem sum_rows_family {μ : Measure X} [IsProbabilityMeasure μ] {n : ℕ}
    {R : Radii n} {P : Program X n} {r : ℝ} {c : Tape X n≃Tape X n}
    {j : Fin (n+1)→Tape X n→ℝ} (D : Book μ R P r c j) :
    (∀i,ContDiff ℝ 2 (j i)) ∧
      ∃ M : (Tape X n×(Tape X n→L[ℝ]ℝ))→(ReadIdx n→X), Continuous M ∧
      ∀ (y : Tape X n) (p : Tape X n→L[ℝ]ℝ), Marked μ R P c j y p (M (y,p)) ∧ ∀v,
        (∑i,fderiv ℝ (j i) y v)=
          (∑i,inner ℝ (M (y,p) i) (takeRead i (scaleReads R (read P v))))+
            p (v-fderiv ℝ c.symm y v) := by
  induction D with
  | root t ht f θ hθ hF hI =>
    let e := VisitStackLocalLagLift.chart (fun x=>(θ x).toEquiv)
    let j₀ := fun w : X×X=>rootDefect μ t (θ w.1) w.1 w.2
    have hE : ContDiff ℝ 2 e.symm := contDiff_fst.prodMk (hI.of_le (by norm_num))
    obtain ⟨hJ,hD⟩ := root_regular μ ht θ hF hI
    have hEq : j₀=rootLog μ t θ ∘ e.symm := rfl
    let A := fun p : (X×X)→L[ℝ]ℝ=>p.comp (ContinuousLinearMap.inr ℝ X X)
    let F := fun w : (X×X)×((X×X)→L[ℝ]ℝ)=>
      mark (fun x=>(θ x).toEquiv) (rootLog μ t θ) (e.symm w.1) (A w.2)
    let M := fun w=>rootPaid (F w)
    have hA : Continuous A :=
      ((ContinuousLinearMap.compL ℝ X (X×X) ℝ).flip (ContinuousLinearMap.inr ℝ X X)).continuous
    have hC : Continuous F := (mark_joint (fun x=>(θ x).toEquiv) (rootLog μ t θ)
      (hF.of_le (by norm_num)) hJ hD).comp
      ((hE.continuous.comp continuous_fst).prodMk (hA.comp continuous_snd))
    have hM : Continuous M :=
      continuous_pi (fun i=> (rootPaid_continuous i).comp hC)
    refine ⟨fun _=>?_,M,hM,?_⟩
    · change ContDiff ℝ 2 j₀
      rw [hEq]
      exact hJ.comp hE
    · intro y p
      let a := p.comp (ContinuousLinearMap.inr ℝ X X)
      let m := mark (fun x=>(θ x).toEquiv) (rootLog μ t θ) (e.symm y) a
      refine ⟨Marked.root t f θ y p,fun v=>?_⟩
      have hI' := (hE.differentiable (by norm_num) y)
      have hF' : ContDiff ℝ 2 e := contDiff_fst.prodMk (hF.of_le (by norm_num))
      have H := pull (fun x=>(θ x).toEquiv) (rootLog μ t θ) id y a
        differentiableAt_id (hF'.differentiable (by norm_num) (e.symm y)) hI'
        (hJ.differentiable (by norm_num) (e.symm y)) (hD _) v
      have hL : fderiv ℝ j₀ y v=m v+a (v.2-(fderiv ℝ e.symm y v).2) := by
        rw [hEq]
        have hId₀ : fderiv ℝ (id : X×X→X×X) y=
            ContinuousLinearMap.id ℝ (X×X) :=
          (hasFDerivAt_id (𝕜:=ℝ) (show X×X from y)).fderiv
        have hId : fderiv ℝ (id : X×X→X×X) y v=v :=
          congrArg (fun L : (X×X)→L[ℝ](X×X)=>L v) hId₀
        change fderiv ℝ (rootLog μ t θ ∘ e.symm) y v =
          m (fderiv ℝ (id : X×X→X×X) y v)+
            a ((fderiv ℝ (id : X×X→X×X) y v).2-(fderiv ℝ e.symm y v).2) at H
        rw [hId] at H
        exact H
      have he : (fun u : X×X=>(e.symm u).1)=(Prod.fst : X×X→X) := rfl
      have hE₀ : fderiv ℝ (fun u : X×X=>(e.symm u).1) y=
          (ContinuousLinearMap.fst ℝ X X).comp (fderiv ℝ e.symm y) :=
        ((hasFDerivAt_fst (𝕜:=ℝ) (p:=e.symm y)).comp y hI'.hasFDerivAt).fderiv
      have hFst : fderiv ℝ (Prod.fst : X×X→X) y=ContinuousLinearMap.fst ℝ X X :=
        (hasFDerivAt_fst (𝕜:=ℝ) (p:=y)).fderiv
      have hD₀ := congrArg (fun F : X×X→X=>fderiv ℝ F y) he
      have hv : v.1=(fderiv ℝ e.symm y v).1 :=
        congrArg (fun L : (X×X)→L[ℝ]X=>L v) (hFst.symm.trans (hD₀.symm.trans hE₀))
      let dV : Tape X 0 := fderiv ℝ e.symm y v
      let v₀ : X×X := v
      let L := fun w : X×X=>∑i : Bool,inner ℝ (rootPaid m i) (takeRead (n:=0) i w)
      have hRR : (∑i : ReadIdx 0,inner ℝ (M (y,p) i)
          (takeRead i (scaleReads .root (read (.root t f) v))))=m v₀ := by
        change L (read (.root t f) v₀)=m v₀
        exact (congrArg L (root_read t f v₀)).trans (root_test m v₀)
      have hSplit : (show Tape X 0 from (0,v.2-dV.2))=v-dV :=
        Prod.ext (by change 0=v.1-dV.1; exact (sub_eq_zero.mpr hv).symm) rfl
      have hBack : a (v.2-dV.2)=p (v-dV) := congrArg p hSplit
      rw [Fin.sum_univ_one]
      exact hL.trans (congrArg₂ (·+·) hRR.symm hBack)
  | @append n R P r c j D hc hr g₁ g₂ hg f θ hθ hF hI ih =>
    let e := extend c (center P) (fun x=>(θ x).toEquiv)
    let q := VisitStackLocalLagLift.chart (fun x=>(θ x).toEquiv)
    let out := localOutCLM P
    let k := fun w : Tape X (n+1)=>pairDefect μ r g₁ g₂ (θ (center P w.1)) (center P w.1) w.2
    let J : Fin (n+2)→Tape X (n+1)→ℝ := Fin.snoc (fun i w=>j i w.1) k
    obtain ⟨hJ,hD⟩ := pair_regular μ hr hg θ hF hI
    have hQ : ContDiff ℝ 2 q.symm := contDiff_fst.prodMk (hI.of_le (by norm_num))
    have hK : ContDiff ℝ 2 k := by
      have he : k=pairLog μ r g₁ g₂ θ ∘ (q.symm ∘ out) := by
        funext w
        have h := localOut_eq P w
        change pairDefect μ r g₁ g₂ (θ (center P w.1)) (center P w.1) w.2=
          pairDefect μ r g₁ g₂ (θ (out w).1) (out w).1 (out w).2
        rw [h]
        rfl
      rw [he]
      exact hJ.comp (hQ.comp out.contDiff)
    have hInv : ContDiff ℝ 3 e.symm := by
      change ContDiff ℝ 3 (fun w : Tape X (n+1)=>(c.symm w.1,(θ (center P w.1)).symm w.2))
      exact (hc.comp contDiff_fst).prodMk
        (hI.comp (((center_smooth P).comp contDiff_fst).prodMk contDiff_snd))
    obtain ⟨M,hMc,hM⟩ := ih.2
    let s₁ := fun y : Tape X (n+1)=>(center P y.1,(e.symm y).2)
    let p₀ := rawPrefix (d:=d) (n:=n)
    let p₁ := rawTail (d:=d) (n:=n)
    let N := fun w : Tape X (n+1)×(Tape X (n+1)→L[ℝ]ℝ)=>
      pairMark μ r g₁ g₂ θ (s₁ w.1) (p₁ w.2)
    let M' := fun w : Tape X (n+1)×(Tape X (n+1)→L[ℝ]ℝ)=>
      appendMarks (M (w.1.1,p₀ w.2)) (pairPaid r (N w))
    have h₀ : Continuous p₀ := ((ContinuousLinearMap.compL ℝ (Tape X n) (Tape X (n+1)) ℝ).flip
      (ContinuousLinearMap.inl ℝ (Tape X n) B)).continuous
    have h₁ : Continuous p₁ := ((ContinuousLinearMap.compL ℝ B (Tape X (n+1)) ℝ).flip
      (ContinuousLinearMap.inr ℝ (Tape X n) B)).continuous
    have hs : Continuous s₁ := (((center_smooth P).continuous).comp continuous_fst).prodMk hInv.continuous.snd
    have hN : Continuous N := (mark_joint (fun x=>(θ x).toEquiv) (pairLog μ r g₁ g₂ θ)
      (hF.of_le (by norm_num)) hJ hD).comp
      ((hs.comp continuous_fst).prodMk (h₁.comp continuous_snd))
    have hMc' : Continuous M' := by
      apply continuous_pi
      intro k
      cases k with
      | inl i =>
        exact (continuous_apply i).comp (hMc.comp (continuous_fst.fst.prodMk (h₀.comp continuous_snd)))
      | inr i => exact (pairPaid_continuous r i).comp hN
    refine ⟨fun i=>?_,M',hMc',?_⟩
    · change ContDiff ℝ 2 (J i)
      refine Fin.lastCases ?_ (fun a=>?_) i
      · simpa only [J,Fin.snoc_last] using hK
      · let f₀ : Tape X (n+1)→L[ℝ]Tape X n :=
          ContinuousLinearMap.fst ℝ (Tape X n) B
        rw [show J a.castSucc=(j a ∘ f₀) from Fin.snoc_castSucc _ _ _]
        exact (ih.1 a).comp f₀.contDiff
    · intro y p
      let M₀ := M (y.1,rawPrefix p)
      obtain ⟨hMarked,hRow⟩ := hM y.1 (rawPrefix p)
      let z := (center P y.1,(e.symm y).2)
      let m := pairMark μ r g₁ g₂ θ z (rawTail p)
      refine ⟨Marked.append hr g₁ g₂ f θ y p M₀ hMarked,fun v=>?_⟩
      have hTail := last_row P c μ r g₁ g₂ θ y v p
        (hInv.differentiable (by norm_num) y) (hF.of_le (by norm_num)) (hI.of_le (by norm_num))
        (hJ.differentiable (by norm_num)) hD
      have hSum := append_sum P c θ y v p j k
        (∑i,inner ℝ (M₀ i) (takeRead i (scaleReads R (read P v.1)))) (m (out v))
        (hc.differentiable (by norm_num) y.1) (hInv.differentiable (by norm_num) y)
        (fun i=>(ih.1 i).differentiable (by norm_num) y.1) (hRow v.1) hTail
      have hMark := append_test P R hr (r*g₁) (r*g₂) f v M₀ m
      rw [show out v=(center P v.1,v.2) from localOut_eq P v] at hSum
      let dV : Tape X (n+1) := fderiv ℝ e.symm y v
      exact hSum.trans (congrArg (fun a : ℝ=>a+p (v-dV)) hMark.symm)

theorem sum_rows {μ : Measure X} [IsProbabilityMeasure μ] {n : ℕ}
    {R : Radii n} {P : Program X n} {r : ℝ} {c : Tape X n≃Tape X n}
    {j : Fin (n+1)→Tape X n→ℝ} (D : Book μ R P r c j) :
    (∀i,ContDiff ℝ 2 (j i)) ∧
      ∀ (y : Tape X n) (p : Tape X n→L[ℝ]ℝ), ∃ m : ReadIdx n→X, Marked μ R P c j y p m ∧ ∀v,
        (∑i,fderiv ℝ (j i) y v)=
          (∑i,inner ℝ (m i) (takeRead i (scaleReads R (read P v))))+
            p (v-fderiv ℝ c.symm y v) := by
  obtain ⟨h,M,_,hM⟩ := sum_rows_family D
  exact ⟨h,fun y p=>⟨M (y,p),hM y p⟩⟩

end
end ColdStartV13.VisitStackBookLagAssembly
#print axioms ColdStartV13.VisitStackBookLagAssembly.sum_rows_family
#print axioms ColdStartV13.VisitStackBookLagAssembly.sum_rows
