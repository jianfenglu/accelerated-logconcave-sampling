import ColdStartV13.VisitStackAuxiliaryBPAmbientScoreCore
import ColdStartV13.VisitStackAuxiliaryBPObservedMarks
import ColdStartV13.VisitStackAuxiliaryBPTransverseColumn
import ColdStartV13.VisitTerminalGaussianScore

namespace ColdStartV13.VisitStackAuxiliaryBPAmbientScore
open ContinuousLinearMap InnerProductSpace MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitComplementDensity
open ColdStartV13.ComparisonPhysicalDraws (readBlock readBlock_apply)
open ColdStartV13.VisitTerminalActualUpperLaw (Block unpack equiv)
open ColdStartV13.VisitTerminalUpperPhysicalMarks (pos residual z bank contract)
open ColdStartV13.VisitStackAuxiliaryBPObservedMarks (U F0 pos_test trans_test)
open ColdStartV13.VisitStackAuxiliaryBPTransverseColumn (transverse)
open scoped BigOperators RealInnerProductSpace ContDiff
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (n+1) d
local notation "T" => State d (n+1)
local notation "Y" => X×(Fin n→X)
local notation "B" => Block d n

theorem differentiable (g : T→ℝ) (hg : ContDiff ℝ 2 g) (hp : ∀z,0<g z)
    (J : X→ℝ) (hJ : Differentiable ℝ J) : Differentiable ℝ (rel g J) := by
  have hn : Differentiable ℝ (fun u : A=>Real.log (stdDensity u)) :=
    (stdDensity_contDiff.log (fun u : A=>(stdDensity_pos u).ne')).differentiable (by norm_num)
  exact (((hg.log (fun x=>(hp x).ne')).differentiable (by norm_num)).add
    (hJ.comp differentiable_fst)).sub (hn.comp differentiable_snd)

theorem derivative (g : T→ℝ) (hg : ContDiff ℝ 2 g) (hp : ∀z,0<g z)
    (J : X→ℝ) (hJ : Differentiable ℝ J) (z v : T) :
    fderiv ℝ (rel g J) z v=
      fderiv ℝ (Real.log ∘ g) z v+fderiv ℝ J z.1 v.1+inner ℝ z.2 v.2 := by
  let A₀ := Real.log ∘ g
  let H := J ∘ (ContinuousLinearMap.fst ℝ X A : T→X)
  let G := fun a : A=>Real.log (stdDensity a)
  let P := ContinuousLinearMap.snd ℝ X A
  have hd : DifferentiableAt ℝ A₀ z :=
    ((hg.log (fun x=>(hp x).ne')).differentiable (by norm_num)) z
  have hH : HasFDerivAt H ((fderiv ℝ J z.1).comp (ContinuousLinearMap.fst ℝ X A)) z :=
    (hJ z.1).hasFDerivAt.comp z (ContinuousLinearMap.fst ℝ X A).hasFDerivAt
  have hG : DifferentiableAt ℝ G z.2 :=
    ((stdDensity_contDiff.log (fun x : A=>(stdDensity_pos x).ne')).differentiable (by norm_num)) z.2
  have hGP : HasFDerivAt (G ∘ P) ((fderiv ℝ G z.2).comp P) z :=
    hG.hasFDerivAt.comp z P.hasFDerivAt
  have hD : HasFDerivAt (A₀+H-G ∘ P)
      (fderiv ℝ A₀ z+(fderiv ℝ J z.1).comp (ContinuousLinearMap.fst ℝ X A)-
        (fderiv ℝ G z.2).comp P) z := (hd.hasFDerivAt.add hH).sub hGP
  change fderiv ℝ (A₀+H-G ∘ P) z v=_
  rw [hD.fderiv]
  change fderiv ℝ A₀ z v+fderiv ℝ J z.1 v.1-fderiv ℝ G z.2 v.2=_
  have h := ColdStartV13.VisitTerminalGaussianScore.log_normal z.2 v.2
  change fderiv ℝ G z.2 v.2= -inner ℝ z.2 v.2 at h
  rw [h]
  ring

theorem unpack_dir (η : Fin n→ℝ) (r : ℝ) (q : X) :
    unpack ((0,fun i=>η i • q),(-(∑i,η i^2)/r) • q)=(0,lift (transverse η r) q) := by
  refine Prod.ext rfl ?_
  apply PiLp.ext
  rintro ⟨i,j⟩
  change Fin.snoc (α:=fun _=>X) (fun k=>η k • q) ((-(∑k,η k^2)/r) • q) i j=
    lift (transverse η r) q (i,j)
  rw [lift_apply,transverse]
  induction i using Fin.lastCases with
  | last => simp only [Fin.snoc_last,PiLp.smul_apply,smul_eq_mul]
  | cast i => simp only [Fin.snoc_castSucc,PiLp.smul_apply,smul_eq_mul]

theorem array_inner (z : B) (w : Fin (n+1)→ℝ) (q : X) :
    inner ℝ (unpack z).2 (lift w q)=
      ∑ i, w i*inner ℝ (Fin.snoc (α:=fun _=>X) z.1.2 z.2 i) q := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [PiLp.inner_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change inner ℝ (Fin.snoc (α:=fun _=>X) z.1.2 z.2 i j) (lift w q (i,j))=
    w i*inner ℝ (Fin.snoc (α:=fun _=>X) z.1.2 z.2 i j) (q j)
  rw [lift_apply]
  change inner ℝ (Fin.snoc (α:=fun _=>X) z.1.2 z.2 i j) (w i • q j)=_
  rw [real_inner_smul_right]

/-- The actual upper positional mark is the derivative of the true
same ambient relative likelihood on the original X direction. -/
theorem position (g : T→ℝ) (hg : ContDiff ℝ 2 g) (hp : ∀z,0<g z)
    (J : X→ℝ) (hJ : Differentiable ℝ J) (z : B) (q : X) :
    inner ℝ (U (g ∘ unpack) J z) q=fderiv ℝ (rel g J) (unpack z) (q,0) := by
  have hd : DifferentiableAt ℝ (Real.log ∘ g) (unpack z) :=
    ((hg.log (fun w=>(hp w).ne')).differentiable (by norm_num)) _
  rw [pos_test,derivative g hg hp J hJ,inner_zero_right,add_zero]
  unfold pos
  have hUnpack : HasFDerivAt ((Real.log ∘ g) ∘ (unpack : B→T))
      ((fderiv ℝ (Real.log ∘ g) (unpack z)).comp (equiv d n).symm.toContinuousLinearMap) z :=
    hd.hasFDerivAt.comp z (equiv d n).symm.hasFDerivAt
  change fderiv ℝ ((Real.log ∘ g) ∘ (unpack : B→T)) z ((q,0),0)+_ = _
  rw [hUnpack.fderiv]
  have hP : unpack ((q,(0:Fin n→X)),(0:X))=(q,(0:A)) := by
    apply Prod.ext
    · rfl
    · apply PiLp.ext
      rintro ⟨i,j⟩
      induction i using Fin.lastCases with
      | last => simp [unpack]
      | cast i => simp [unpack]
  change fderiv ℝ (Real.log ∘ g) (unpack z) (unpack ((q,(0:Fin n→X)),(0:X)))+
    fderiv ℝ J z.1.1 q=_
  have hx : (unpack z).1=z.1.1 := rfl
  rw [hP,hx]

/-- The observed transverse mark is precisely the relative-likelihood
derivative in the real spare-compensated ambient test. -/
theorem transverse_test (g : T→ℝ) (hg : ContDiff ℝ 2 g) (hp : ∀z,0<g z)
    (J : X→ℝ) (hJ : Differentiable ℝ J) (η : Fin n→ℝ) (r : ℝ) (z : B) (q : X) :
    inner ℝ (F0 (g ∘ unpack) η r z) q=
      fderiv ℝ (rel g J) (unpack z) (0,lift (transverse η r) q) := by
  let γ := -(∑i,η i^2)/r
  let P := g ∘ (unpack (d:=d) (m:=n))
  have hC := contract P η q γ z
  have hE : bank P η q z+γ*(fderiv ℝ (Real.log ∘ P) z (0,q)+inner ℝ z.2 q)=VisitTerminalUpperPhysicalMarks.residual P η r q z := by
    unfold VisitTerminalUpperPhysicalMarks.residual VisitTerminalUpperPhysicalMarks.z γ
    ring
  have hd : DifferentiableAt ℝ (Real.log ∘ g) (unpack z) :=
    ((hg.log (fun w=>(hp w).ne')).differentiable (by norm_num)) _
  rw [trans_test,←hE,←hC,derivative g hg hp J hJ,map_zero,add_zero,array_inner,
    Fin.sum_univ_castSucc,transverse,Fin.snoc_last]
  simp only [Fin.snoc_castSucc]
  have hUnpack : HasFDerivAt ((Real.log ∘ g) ∘ (unpack : B→T))
      ((fderiv ℝ (Real.log ∘ g) (unpack z)).comp (equiv d n).symm.toContinuousLinearMap) z :=
    hd.hasFDerivAt.comp z (equiv d n).symm.hasFDerivAt
  change fderiv ℝ ((Real.log ∘ g) ∘ (unpack : B→T)) z ((0,fun i=>η i • q),γ • q)+_+_ = _
  rw [hUnpack.fderiv]
  change fderiv ℝ (Real.log ∘ g) (unpack z) (unpack ((0,fun i=>η i • q),γ • q))+_+_ = _
  rw [unpack_dir,real_inner_smul_right]
  simp only [Fin.snoc_last,transverse,γ]
  ring

end
end ColdStartV13.VisitStackAuxiliaryBPAmbientScore
#print axioms ColdStartV13.VisitStackAuxiliaryBPAmbientScore.position
#print axioms ColdStartV13.VisitStackAuxiliaryBPAmbientScore.transverse_test
