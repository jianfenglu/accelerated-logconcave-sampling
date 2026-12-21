import ColdStartV13.V0808GainGridPairGaussian
import ColdStartV13.VisitFreshActualPairJets
import ColdStartV13.VisitFreshPhysicalTriple
import ColdStartV13.VisitScoreBlockCoordinates
import ColdStartV13.VisitInverseScoreBanks
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Exact inverse defect of the already verified two-noise fitted
Hessian row. The input is the given original θ on the same raw tape,
not a newly chosen measurable equivalence. The logarithmic score and
its quantitative derivative budgets are downstream. -/
namespace ColdStartV13.V0808GainGridNativePiola
namespace Piola
open Set MeasureTheory
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
local notation "P" => (X×E)
local notation "Op" => (E→L[ℝ]E)

def jac (ψ : P→E) (z : P) : Op := (fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ X E)
def lift (ψ : P→E) (z v : P) : P := (v.1, Ring.inverse (jac ψ z) (v.2-fderiv ℝ ψ z (v.1,0)))
omit [FiniteDimensional ℝ E] in
theorem jac_eq_fibre (ψ : P→E) (hψ : Differentiable ℝ ψ) (p : P) :
    jac ψ p=fderiv ℝ (fun a=>ψ (p.1,a)) p.2 := by
  have hi : HasFDerivAt (fun a : E=>(p.1,a)) (ContinuousLinearMap.inr ℝ X E) p.2 :=
    (hasFDerivAt_const (x:=p.2) p.1).prodMk (hasFDerivAt_id _)
  exact ((hψ p).hasFDerivAt.comp p.2 hi).fderiv.symm

private theorem inv_data (A : Op) (h : A.det≠0) :
    IsUnit A ∧ (∀ z,Ring.inverse A (A z)=z) ∧ ∀ z,A (Ring.inverse A z)=z := by
  let B := (A.toLinearMap.equivOfDetNeZero h).toContinuousLinearEquiv
  let e : Opˣ := ⟨B,B.symm,by apply ContinuousLinearMap.ext;intro x; exact B.apply_symm_apply x,
    by apply ContinuousLinearMap.ext;intro x; exact B.symm_apply_apply x⟩
  have he : (↑e : Op)=A := rfl
  have hi : Ring.inverse A=(B.symm : Op) := by rw [←he,Ring.inverse_unit];rfl
  exact ⟨⟨e,he⟩,fun z=>by rw [hi];exact B.symm_apply_apply z,fun z=>by rw [hi];exact B.apply_symm_apply z⟩

theorem lift_right (ψ : P→E) (z v : P) (hD : (jac ψ z).det≠0) :
    fderiv ℝ ψ z (lift ψ z v) = v.2 := by
  let k := (lift ψ z v).2
  have hsplit : lift ψ z v=(v.1,0)+(0,k) := by ext <;> simp [lift,k]
  rw [hsplit,map_add]
  change _ + jac ψ z k = _
  dsimp only [k,lift]
  rw [(inv_data (jac ψ z) hD).2.2 (v.2-fderiv ℝ ψ z (v.1,0))]
  abel

/-- Inverse-Jacobian Piola identity on the actual affine product chart.
The trace term in dj equals minus the tape divergence of the inverse
lift of a constant output direction, even for mixed center directions. -/
theorem divergence_lift (ψ : P→E) (hψ : ContDiff ℝ 2 ψ)
    (hpos : ∀ p, (jac ψ p).det≠0) (z v : P) :
    let w := lift ψ z v
    fderiv ℝ (fun a=> (lift ψ (z.1,a) v).2) z.2 =
      -(Ring.inverse (jac ψ z)).comp (fderiv ℝ (jac ψ) z w) := by
  intro w
  let I := ContinuousLinearMap.inr ℝ X E
  let T := fun p : P=>fderiv ℝ ψ p
  let η := fun p : P=>(lift ψ p v).2
  let U := fun p : P=>lift ψ p v
  have hT : Differentiable ℝ T := (hψ.fderiv_right (m:=1) (by norm_num)).differentiable_one
  let B := jac ψ
  let J := fun p=>Ring.inverse (B p)
  have hB : Differentiable ℝ B := hT.clm_comp (differentiable_const (c:=I))
  have hJ : Differentiable ℝ J := by
    intro p
    obtain ⟨e,he⟩ := (inv_data (B p) (hpos p)).1
    have h := hasFDerivAt_ringInverse (𝕜:=ℝ) e
    rw [he] at h
    exact (h.comp p (hB p).hasFDerivAt).differentiableAt
  have hη : Differentiable ℝ η := hJ.clm_apply
    ((differentiable_const (c:=v.2)).sub (hT.clm_apply (differentiable_const (c:=(v.1,(0:E))))))
  have hU : HasFDerivAt U ((0 : P→L[ℝ]X).prod (fderiv ℝ η z)) z :=
    (hasFDerivAt_const (x:=z) v.1).prodMk (hη z).hasFDerivAt
  have he : (fun p=>T p (U p))=(fun _ : P=>v.2) := funext (fun p=>lift_right ψ p v (hpos p))
  have h0 := ((hT z).hasFDerivAt.clm_apply hU).fderiv
  rw [he,(hasFDerivAt_const (x:=z) v.2).fderiv] at h0
  let K := (ContinuousLinearMap.compL ℝ E P E).flip I
  have hd : HasFDerivAt B (K.comp (fderiv ℝ T z)) z := K.hasFDerivAt.comp z (hT z).hasFDerivAt
  have hI : HasFDerivAt (fun a : E=>(z.1,a)) I z.2 := (hasFDerivAt_const (x:=z.2) z.1).prodMk (hasFDerivAt_id _)
  change fderiv ℝ (η ∘ fun a=>(z.1,a)) z.2 = _
  rw [((hη z).hasFDerivAt.comp z.2 hI).fderiv,hd.fderiv]
  apply ContinuousLinearMap.ext
  intro k
  have h := congrArg (fun C : P→L[ℝ]E => C (I k)) h0
  change (0:E) = T z (0, fderiv ℝ η z (I k)) + fderiv ℝ T z (I k) w at h
  have hsym : fderiv ℝ T z (I k) w=fderiv ℝ T z w (I k) :=
    (hψ.contDiffAt.isSymmSndFDerivAt (by simp)) _ _
  rw [hsym] at h
  have heq : B z (fderiv ℝ η z (I k)) = -(fderiv ℝ T z w (I k)) := by
    change T z (0,_) = _
    rw [←add_eq_zero_iff_eq_neg]
    exact h.symm
  change fderiv ℝ η z (I k) = -(Ring.inverse (B z) (fderiv ℝ T z w (I k)))
  rw [←(inv_data (B z) (hpos z)).2.1 (fderiv ℝ η z (I k)),heq,map_neg]
def liftMap (ψ : P→E) (z : P) : P→L[ℝ]P :=
  let F := ContinuousLinearMap.fst ℝ X E
  let S := ContinuousLinearMap.snd ℝ X E
  let I := ContinuousLinearMap.inl ℝ X E
  F.prod ((Ring.inverse (jac ψ z)).comp (S-((fderiv ℝ ψ z).comp I).comp F))
omit [FiniteDimensional ℝ E] in
theorem liftMap_apply (ψ : P→E) (z v : P) : liftMap ψ z v=lift ψ z v := rfl

end
end Piola

open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.VisitScheduledPhysicalScore ColdStartV13.VisitScoreBlockCoordinates
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshLocalRows
open ColdStartV13.VisitStackAuxiliaryWeightedN ColdStartV13.VisitInverseScoreBanks
open ColdStartV13.V0808GainGridNonzeroAdjoint (R phi)
open ColdStartV13.V0808GainGridPairGaussian (Y0 slots)
open Piola (jac jac_eq_fibre lift_right)
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Option Bool×Fin d)
local notation "Y" => X×(X×X)

def scaled (r : ℝ) : Y→L[ℝ]W :=
  threeBlock.comp ((r⁻¹ • ContinuousLinearMap.fst ℝ X (X×X)).prod (ContinuousLinearMap.snd ℝ X (X×X)))
def direction (r : ℝ) (h : W) : Y := (projectBlock none h,r⁻¹ • R d h)

theorem scaled_dir (r : ℝ) (h : W) : scaled r (direction r h)=r⁻¹ • h := by
  ext ⟨b,k⟩
  rcases b with _|b
  · simp [scaled,threeBlock,direction,R]
  · cases b <;> simp [scaled,threeBlock,direction,R]

theorem R_scaled (r : ℝ) (y : Y) : R d (scaled r y)=y.2 := by
  apply Prod.ext <;> simp [scaled,R]

theorem R_C (r : ℝ) (h : W) : R d (C none r h)=R d h := by
  apply Prod.ext <;> ext i <;> simp [R,projectBlock,C_apply]

theorem phiR (P : W→W) (k : Option Bool×Fin d) {r : ℝ} (hr : 0<r) (z : W) :
    R d (phi (physicalN none r P) k z)=R d (E₀ (fderiv ℝ P) z (r⁻¹ • basisDir k)) := by
  unfold phi physicalN
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
      map_smulₛₗ, starRingEnd_apply, star_trivial, C_adjoint]
  change R d (C none r (E₀ (fderiv ℝ P) z (C none r⁻¹ (r⁻¹ • C none r (basisDir k)))))=_
  have hcancel : C none r⁻¹ (C none r (basisDir k))=basisDir k := by
    rw [←ContinuousLinearMap.comp_apply,C_comp_C,inv_mul_cancel₀ hr.ne',C_one,ContinuousLinearMap.id_apply]
  rw [map_smul,hcancel,R_C]

/-- Exact normalized two-noise Piola lift: x is physical, not the scaled center coordinate. -/
theorem inverse_effect (P : W→W) (hP : Differentiable ℝ P) (e : W≃ₜW)
    (he : ∀ z,e z=z+P z) (hd : Differentiable ℝ e) (hd' : Differentiable ℝ e.symm)
    (ψ : Y→X×X) (hψ : Differentiable ℝ ψ) (hj : ∀y,(jac ψ y).det≠0)
    {r : ℝ} (hr : 0<r) (hchart : ∀y,e (scaled r y)=scaled r (y.1,ψ y)) (y : Y) (k : Option Bool×Fin d) :
    R d (phi (physicalN none r P) k (scaled r y))=
     (Piola.lift ψ y (direction r (basisDir k))).2-(direction r (basisDir k)).2 := by
  let h : W := r⁻¹ • basisDir k
  let v := direction r (basisDir k)
  let T := scaled r y
  let D := fderiv ℝ e T
  let J := fderiv ℝ e.symm (e T)
  have h1 : J.comp D=ContinuousLinearMap.id ℝ W := by
    have hc := ((hd' (e T)).hasFDerivAt.comp T (hd T).hasFDerivAt).fderiv
    rw [show (⇑e.symm ∘ ⇑e)=id from funext e.symm_apply_apply, fderiv_id] at hc
    exact hc.symm
  have h2 : D.comp J=ContinuousLinearMap.id ℝ W := by
    have hc := ((hd (e.symm (e T))).hasFDerivAt.comp (e T) (hd' (e T)).hasFDerivAt).fderiv
    rw [show (⇑e ∘ ⇑e.symm)=id from funext e.apply_symm_apply,fderiv_id,e.symm_apply_apply] at hc
    exact hc.symm
  have hDe : A (fderiv ℝ P) T=D := by
    have hc := ((hasFDerivAt_id T).add (hP T).hasFDerivAt).fderiv
    rw [show (id+P)=(⇑e) from funext (fun z=>(he z).symm)] at hc
    exact hc.symm
  let e' : (W→L[ℝ]W)ˣ := ⟨D,J,h2,h1⟩
  have hi : Ring.inverse D=J := Ring.inverse_unit e'
  let g := fun z : Y=>(z.1,ψ z)
  let G := (ContinuousLinearMap.fst ℝ X (X×X)).prod (fderiv ℝ ψ y)
  have hG : HasFDerivAt g G y := (ContinuousLinearMap.fst ℝ X (X×X)).hasFDerivAt.prodMk (hψ y).hasFDerivAt
  have HH : D.comp (scaled r)=(scaled r).comp G := by
    have hH := ((hd T).hasFDerivAt.comp y (scaled r).hasFDerivAt).fderiv
    rw [show (⇑e ∘ ⇑(scaled (d:=d) r))=scaled r ∘ g from funext hchart,((scaled r).hasFDerivAt.comp y hG).fderiv] at hH
    exact hH.symm
  have hg : G (Piola.lift ψ y v)=v := Prod.ext rfl (lift_right ψ y v (hj y))
  have hraw := congrArg (fun A : Y→L[ℝ]W => A (Piola.lift ψ y v)) HH
  simp only [ContinuousLinearMap.comp_apply,hg] at hraw
  have hin := congrArg J hraw
  change J (D (scaled r (Piola.lift ψ y v)))=J (scaled r v) at hin
  rw [←ContinuousLinearMap.comp_apply,h1,ContinuousLinearMap.id_apply,show scaled r v=h from scaled_dir r _] at hin
  rw [phiR P k hr]
  change R d (Ring.inverse (A (fderiv ℝ P) T) h-h)=_
  rw [hDe,hi,←hin,map_sub,R_scaled,show h=scaled r v from (scaled_dir r _).symm,R_scaled]

/-- Regularity and positive fibre determinant are discharged on the
given chart, directly from the signed scheduled pair's verified jet. -/
theorem geometry (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (u : Times)
    (θ : X→(X×X)≃ᵐ(X×X)) (hθ : ∀ x z,θ x z=z+correction C.frame hr hr1 u x z) :
    let ψ := fun y : Y=>θ y.1 y.2
    ContDiff ℝ ω ψ ∧ ∀ a,0<(jac ψ a).det := by
  intro ψ
  have h₉₀ : 90≤C.A := by have := C.hA; omega
  let v := fun y : Y=>y.2+correction C.frame hr hr1 u y.1 y.2
  have hg (a : Y) := VisitFreshActualPairJets.actual_pair_prices h₉₀ C.k16 rfl C.cut C.hk
    hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode u a
  have hv : ψ=v := funext fun y=>hθ y.1 y.2
  rw [hv]
  have hd : ContDiff ℝ ω v := (hg 0).1
  exact ⟨hd,fun a=>by
    rw [jac_eq_fibre v (hd.differentiable (by simp)) a]
    exact (hg a).2.2.2.1⟩

/-- Exact original arbitrary signed/cube counterpart of the clock
specific Piola readout. The same selected fitted chart determines both
the pair score and the inverse field, with no law comparison. -/
theorem tape (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (u : Times)
    (θ : X→(X×X)≃ᵐ(X×X)) (hθ : ∀ x z,θ x z=z+correction C.frame hr hr1 u x z)
    (k : Option Bool×Fin d) (x : X) (z : X×X) :
    let P := fittedRows C.frame hr hr1 0 (pairWeights C.p r C.q C.L u)
    let ψ := fun y : Y=>θ y.1 y.2
    V0808GainGridPairGaussian.tape (physicalN none r P) k r x z=
      (Piola.lift ψ (x,z) (direction r (basisDir k))).2-(direction r (basisDir k)).2 := by
  intro P ψ
  have hA : 90≤C.A := by have := C.hA; omega
  obtain ⟨hψ',hj'⟩ := geometry C hr hr1 u θ hθ
  have hψ : Differentiable ℝ ψ := hψ'.differentiable (by simp)
  have hj (a : Y) : (jac ψ a).det≠0 := (hj' a).ne'
  obtain ⟨e,he,hd,hd'⟩ := (physical_score hA C.k16 rfl C.cut C.hk hr hr1 C.hU C.hsc C.hlip
    C.x₀ C.hmode (0:X) u (0:W)).1
  have heP (w : W) : e w=w+P w := he w
  have hP : Differentiable ℝ P := by
    have hdiff : P=⇑e-id := by
      funext w
      change P w=e w-w
      rw [heP]
      abel
    rw [hdiff]
    exact (hd.differentiable (by simp)).sub differentiable_id
  have hs (a : Y) : scaled r a=threeBlock (r⁻¹ • a.1,a.2) := rfl
  have hfit (a : Y) :
      P (scaled r a)=includeBlock (some false) (correction C.frame hr hr1 u a.1 a.2).1+
        includeBlock (some true) (correction C.frame hr hr1 u a.1 a.2).2 := by
    simp only [P,fit_eq,hs,threeBlock_none,threeBlock_W,threeBlock_G,smul_smul,
      mul_inv_cancel₀ hr.ne',one_smul,zero_add]
  have hchart (a : Y) : e (scaled r a)=scaled r (a.1,ψ a) := by
    let b := correction C.frame hr hr1 u a.1 a.2
    have hb : ψ a=a.2+b := hθ a.1 a.2
    rw [heP,hfit,hb]
    change (includeBlock none (r⁻¹ • a.1)+includeBlock (some false) a.2.1+
        includeBlock (some true) a.2.2)+
      (includeBlock (some false) b.1+includeBlock (some true) b.2)=
      includeBlock none (r⁻¹ • a.1)+includeBlock (some false) (a.2.1+b.1)+
        includeBlock (some true) (a.2.2+b.2)
    rw [map_add,map_add]
    abel
  have hn := inverse_effect P hP e heP (hd.differentiable (by simp))
    (hd'.differentiable (by simp)) ψ hψ hj hr hchart (x,z) k
  show R d (phi (physicalN none r P) k
    (Y0 r x z.1 z.2))=_
  rw [show Y0 r x z.1 z.2=scaled r (x,z) from by
    simp [Y0,slots,scaled,threeBlock,add_assoc]]
  exact hn

end
end ColdStartV13.V0808GainGridNativePiola
