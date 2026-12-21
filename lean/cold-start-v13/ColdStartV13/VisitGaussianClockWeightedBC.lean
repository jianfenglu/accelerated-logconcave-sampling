import ColdStartV13.VisitGaussianWeightedBFTC
import ColdStartV13.VisitGaussianClockForce
import ColdStartV13.VisitGaussianClockLie

open Set Filter
open scoped ContDiff Topology
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitGaussianFixedCenter ColdStartV13.VisitGaussianClockPowers
open ColdStartV13.VisitGaussianClockLie ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.VisitGaussianWeightedBFTC
namespace ColdStartV13.VisitGaussianClockWeightedBC
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "W"=>V (Bool×ι)
local notation "X"=>V (Option Bool×ι)
local notation "P"=>E×W
local notation "I"=>Icc (0:ℝ) 1

/-- Full, vector-valued B update on the selected physical clock.
In each output coordinate the RHS is literally the Gaussian adjoint
of B (𝒦/ρ²), at the current physical Ψ. The entire Fréchet derivative on
the left includes both original noise blocks and the scaled center. -/
theorem vector_B {ρ:ℝ} (K:Matrix (Bool×ι))
    (hK:∀i j,Good (K i j)) (hsk:∀i j z,K i j z= -K j i z)
    (V:W→W) (hV:ContDiff ℝ 1 V) (hVel:∀w,V w=vel ρ K w)
    (F:X→E) (hF:ContDiff ℝ ∞ F) (Ψ:ℝ→W→W) (h₀:∀w,Ψ 0 w=w)
    (J:Set ℝ) (hJ:IsOpen J) (hIJ:I⊆J)
    (hΨ:ContDiffOn ℝ 1 (fun p:ℝ×W=>Ψ p.1 p.2) (J ×ˢ univ))
    (hFlow:∀u∈I,∀w,HasDerivWithinAt (fun t=>Ψ t w) (V (Ψ u w)) I u)
    (u:ℝ) (hu:u∈I) (p:P):
    let Q:=fun u (p:P)=>F (includeBlock none p.1+twoBlocks (Ψ u p.2))
    let f:=fun (x:E) (j:ι) (w:W)=>F (includeBlock none x+twoBlocks w) j
    let out:=fun (p:P)=>WithLp.toLp 2 (fun j:ι=>flux ρ K (grad ρ (f p.1 j)) (Ψ u p.2))
    HasDerivWithinAt (fun t=>fderiv ℝ (Q t) p) (fderiv ℝ out p) I u:=by
  intro Q f out
  let C:=fun p:ℝ×P=>Ψ p.1 p.2.2
  let A:=fun p:ℝ×P=>includeBlock none p.2.1+twoBlocks (C p)
  let N:=fun p:ℝ×P=>twoBlocks (V (C p))
  let M:=fun u (p:P)=>fderiv ℝ F (A (u,p)) (N (u,p))
  let D:=J ×ˢ (univ:Set P)
  let P₀:=fun p:ℝ×P=>(p.1,p.2.2)
  have hP₀:ContDiff ℝ 1 P₀:=contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hC:ContDiffOn ℝ 1 C D:=hΨ.comp hP₀.contDiffOn (fun p hp=>⟨hp.1,mem_univ _⟩)
  have hA:ContDiffOn ℝ 1 A D:=
    ((includeBlock (none:Option Bool)).contDiff.comp (contDiff_fst.comp contDiff_snd)).contDiffOn.add
      (twoBlocks.contDiff.comp_contDiffOn hC)
  have hN:ContDiffOn ℝ 1 N D:=by
    change ContDiffOn ℝ 1 ((twoBlocks (ι:=ι)) ∘ V ∘ C) D
    exact (twoBlocks (ι:=ι)).contDiff.comp_contDiffOn (hV.comp_contDiffOn hC)
  have hFd:ContDiff ℝ 1 (fderiv ℝ F):=hF.fderiv_right (by simp)
  have hM:ContDiffOn ℝ 1 (fun p:ℝ×P=>M p.1 p.2) D:=
    (hFd.comp_contDiffOn hA).clm_apply hN
  have hQ₀:Differentiable ℝ (Q 0):=by
    have he:Q 0=fun p:P=>F (includeBlock none p.1+twoBlocks p.2):=by
      funext p
      simp only [Q,h₀]
    rw [he]
    exact (hF.differentiable (by simp)).comp
      (((includeBlock (none:Option Bool)).differentiable.comp differentiable_fst).add
        (twoBlocks.differentiable.comp differentiable_snd))
  have hT(t:ℝ)(ht:t∈I)(z:P):HasDerivWithinAt (fun v=>Q v z) (M t z) I t:=by
    have hArg:HasDerivWithinAt (fun s=>A (s,z)) (N (t,z)) I t:=by
      have hLin:HasDerivWithinAt (fun y=>(twoBlocks (ι:=ι)) (Ψ y z.2))
          (twoBlocks (V (Ψ t z.2))) I t:=
        (twoBlocks (ι:=ι)).hasFDerivAt.comp_hasDerivWithinAt t (hFlow t ht z.2)
      exact hLin.const_add ((includeBlock (none:Option Bool)) z.1)
    exact ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivWithinAt t hArg)
  have hO:out=M u:=by
    funext z
    apply PiLp.ext
    intro j
    let B:=fun w:W=>includeBlock none z.1+twoBlocks w
    let pr:E→L[ℝ]ℝ:=EuclideanSpace.proj j
    have hB:ContDiff ℝ ∞ B:=contDiff_const.add (twoBlocks (ι:=ι)).contDiff
    have hf:ContDiff ℝ ∞ (f z.1 j):=pr.contDiff.comp (hF.comp hB)
    let w:=Ψ u z.2
    have hdb:HasFDerivAt B twoBlocks w:=twoBlocks.hasFDerivAt.const_add _
    have hdf:fderiv ℝ (f z.1 j) w=pr.comp ((fderiv ℝ F (B w)).comp twoBlocks):=
      (pr.hasFDerivAt.comp w ((hF.differentiable (by simp) (B w)).hasFDerivAt.comp w hdb)).fderiv
    change flux ρ K (grad ρ (f z.1 j)) w=(M u z) j
    rw [flux_directional ρ K hK hsk (f z.1 j) hf w,hdf]
    change (fderiv ℝ F (B w) (twoBlocks (vel ρ K w))) j=(fderiv ℝ F (B w) (twoBlocks (V w))) j
    rw [hVel]
  rw [hO]
  exact of_joint_velocity Q M J hJ hIJ hM hQ₀ hT u hu p
end
end ColdStartV13.VisitGaussianClockWeightedBC
#print axioms ColdStartV13.VisitGaussianClockWeightedBC.vector_B
