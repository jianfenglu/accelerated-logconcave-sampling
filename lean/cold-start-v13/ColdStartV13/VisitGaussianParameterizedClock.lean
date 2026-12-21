import ColdStartV13.GainLinearGrowthFlow
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace ColdStartV13.VisitGaussianParameterizedClock
open Set
open scoped ContDiff Topology NNReal
open ColdStartV13.GainLinearGrowthFlow
noncomputable section
variable {X Z:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
local notation "P" => X×Z

/-- Attach the measurable center as a state with zero velocity. No
measurability of the supplied fiberwise solution is used. The extended
classical flow identifies it by uniqueness in the original closed clock. -/
theorem from_field (V:P→Z) (hV:ContDiff ℝ 1 V) (B:ℝ≥0)
    (hB:∀p,‖V p‖≤(B:ℝ)*(1+‖p.2‖))
    (Ψ:X→ℝ→Z→Z) (h₀:∀x z,Ψ x 0 z=z)
    (hΨ:∀x t,t∈Icc (0:ℝ) 1→∀z,HasDerivAt (fun u=>Ψ x u z) (V (x,Ψ x t z)) t):
    ∀t∈Icc (0:ℝ) 1,ContDiff ℝ 1 (fun p:P=>Ψ p.1 t p.2):=by
  let v:=fun p:P=>((0:X),V p)
  have hv:ContDiff ℝ 1 v:=contDiff_const.prodMk hV
  have hb(p:P):‖v p‖≤(B:ℝ)*‖p‖+B:=by
    change ‖((0:X),V p)‖≤_
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    calc _≤(B:ℝ)*(1+‖p.2‖):=hB p
         _≤(B:ℝ)*(1+‖p‖):=mul_le_mul_of_nonneg_left (add_le_add le_rfl (norm_snd_le p)) B.coe_nonneg
         _=_:=by ring
  obtain ⟨e,_,he,heC,heI⟩:=autonomous_linear_growth_characteristics v hv B B hb
    (a:=(-1:ℝ)) (b:=2) (by norm_num)
  let q:=fun p:P=>(e 0).symm p
  let orbit:=fun u p=>e u (q p)
  have hi(t:ℝ)(ht:t∈Icc (0:ℝ) 1):t∈Ioo (-1:ℝ) 2:=
    ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have slicewise (e':ℝ→P→P)
      (H:ContDiffOn ℝ 1 (fun p:ℝ×P=>e' p.1 p.2) (Ioo (-1:ℝ) 2 ×ˢ univ))
      (u:ℝ)(hu:u∈Ioo (-1:ℝ) 2):ContDiff ℝ 1 (e' u):=by
    rw [contDiff_iff_contDiffAt]
    intro p
    have hm:(u,p)∈(Ioo (-1:ℝ) 2 ×ˢ univ:Set (ℝ×P)):=⟨hu,mem_univ _⟩
    have hAt:ContDiffAt ℝ 1 (fun z:ℝ×P=>e' z.1 z.2) (u,p):=
      (H (u,p) hm).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hm)
    exact hAt.comp p (contDiff_const.prodMk contDiff_id).contDiffAt
  have hq:ContDiff ℝ 1 q:=slicewise (fun t=>(e t).symm) heI 0 (by norm_num)
  have hO(u:ℝ)(hu:u∈Icc (0:ℝ) 1)(p:P):
      HasDerivAt (fun s=>orbit s p) (v (orbit u p)) u:=
    (he (q p) u (Ioo_subset_Icc_self (hi u hu))).hasDerivAt (Icc_mem_nhds (hi u hu).1 (hi u hu).2)
  have hFix(p:P)(t:ℝ)(ht:t∈Icc (0:ℝ) 1):orbit t p=(p.1,Ψ p.1 t p.2):=by
    let Y:=fun u=>(p.1,Ψ p.1 u p.2)
    have hInit:orbit 0 p=Y 0:=by
      dsimp only [orbit,q,Y]
      rw [(e 0).apply_symm_apply,h₀]
    have hY(u:ℝ)(hu:u∈Icc (0:ℝ) 1):HasDerivWithinAt Y (v (Y u)) (Icc 0 1) u:=
      ((hasDerivAt_const u p.1).prodMk (hΨ p.1 u hu p.2)).hasDerivWithinAt
    exact autonomous_unique v hv (by norm_num:(0:ℝ)≤1)
      (fun u hu=>(hO u hu p).hasDerivWithinAt) hY hInit ht
  intro t ht
  have eq:(fun p:P=>(orbit t p).2)=(fun p:P=>Ψ p.1 t p.2):=
    funext (fun p=>congrArg Prod.snd (hFix p t ht))
  rw [←eq]
  exact ((slicewise (fun t=>e t) heC t (hi t ht)).comp hq).snd
end
end ColdStartV13.VisitGaussianParameterizedClock
#print axioms ColdStartV13.VisitGaussianParameterizedClock.from_field
