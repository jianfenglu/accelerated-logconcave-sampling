import ColdStartV13.GainFlowJoint
import ColdStartV13.GainActualForwardClock

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology NNReal
open ColdStartV13.GainFlowJoint

namespace ColdStartV13.GainAxisFirstVariation

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : NormedAddCommGroup (E→L[ℝ]E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E→L[ℝ]E) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup ((E×E)→L[ℝ]E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((E×E)→L[ℝ]E) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup ((E×E)→L[ℝ](E×E)) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((E×E)→L[ℝ](E×E)) := ContinuousLinearMap.toNormedSpace

omit [FiniteDimensional ℝ E] in
private def centerMap (r t : ℝ) : (E×E)→L[ℝ]E :=
  ContinuousLinearMap.fst ℝ E E + (r*t) • ContinuousLinearMap.snd ℝ E E

omit [FiniteDimensional ℝ E] in
private theorem centerMap_bound {r t : ℝ} (hr : 0 < r) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ‖centerMap (E:=E) r t‖ ≤ 1+r := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  change ‖p.1+(r*t) • p.2‖ ≤ (1+r)*‖p‖
  have h := norm_add_le p.1 ((r*t) • p.2)
  rw [norm_smul,Real.norm_of_nonneg (mul_nonneg hr.le ht₀)] at h
  refine h.trans ((add_le_add (norm_fst_le p)
    (mul_le_mul_of_nonneg_left (norm_snd_le p) (mul_nonneg hr.le ht₀))).trans ?_)
  have h' := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr.le ht₁) (norm_nonneg p)
  linarith

set_option maxHeartbeats 1200000 in
/-- The actual center derivative has a time derivative on the gain interval.
Its equation is the center block of the true spatial variational ODE. -/
theorem axis_center_derivative_hasDerivWithinAt {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hs1 : s < 1)
    (f : ℝ→E→E) (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)))
    (a : ℝ≥0) (hF : ∀ t ∈ Icc 0 s, LipschitzWith a (f (r*Real.sqrt (1-t^2))))
    (A : ℝ→E→E→E) (hA₀ : ∀ x w, A 0 x w = w)
    (hA : ∀ t ∈ Icc 0 s, ∀ x w, HasDerivWithinAt (fun u => A u x w)
      (-r • f (r*Real.sqrt (1-t^2)) (x+(r*t) • A t x w)) (Icc 0 s) t)
    (x w : E) (t : ℝ) (ht : t ∈ Icc 0 s) :
    let R := r*Real.sqrt (1-t^2)
    let Y := x+(r*t) • A t x w
    let J := fun u => fderiv ℝ (fun y => A u y w) x
    HasDerivWithinAt J
      (-r • (fderiv ℝ (f R) Y).comp (ContinuousLinearMap.id ℝ E + (r*t) • J t))
      (Icc 0 s) t := by
  intro R Y J
  let ν := fun u : ℝ => r*Real.sqrt (1-u^2)
  let C := centerMap (E:=E) r
  let S : E→L[ℝ](E×E) := (-r) • ContinuousLinearMap.inr ℝ E E
  let v := fun u (p : E×E) => S (f (ν u) (C u p))
  let T := Ioo (-1:ℝ) 1
  let P := T ×ˢ (Set.univ : Set (E×E))
  have hT : IsOpen T := isOpen_Ioo
  have hP : IsOpen P := hT.prod isOpen_univ
  have hRad (u : ℝ) (hu : u ∈ T) : 0 < 1-u^2 := by
    nlinarith [mul_pos (show 0 < 1-u by linarith [hu.2]) (show 0 < 1+u by linarith [hu.1])]
  have hν (u : ℝ) (hu : u ∈ T) : 0 < ν u := mul_pos hr (Real.sqrt_pos.mpr (hRad u hu))
  have hνC : ContDiffOn ℝ 1 ν T := by
    have hv : ContDiffOn ℝ 1 (fun u : ℝ => 1-u^2) T :=
      (contDiff_const.sub (contDiff_id.pow 2)).contDiffOn
    exact contDiffOn_const.mul (hv.sqrt (fun u hu => (hRad u hu).ne'))
  have hC : ContDiff ℝ 1 (fun p : ℝ×(E×E) => C p.1 p.2) := by
    change ContDiff ℝ 1 (fun p : ℝ×(E×E) => p.2.1+(r*p.1) • p.2.2)
    fun_prop
  have hMap : MapsTo (fun p : ℝ×(E×E) => (ν p.1,C p.1 p.2)) P
      (Ioi (0:ℝ) ×ˢ (Set.univ : Set E)) := fun p hp => ⟨hν _ hp.1,mem_univ _⟩
  have hV : ContDiffOn ℝ 1 (Function.uncurry v) P := by
    have hF : ContDiff ℝ 1 (Prod.fst : ℝ×(E×E)→ℝ) := contDiff_fst
    have hm : MapsTo (Prod.fst : ℝ×(E×E)→ℝ) P T := fun p hp => hp.1
    have hPair : ContDiffOn ℝ 1 (fun p : ℝ×(E×E) => (ν p.1,C p.1 p.2)) P :=
      (hνC.comp hF.contDiffOn hm).prodMk hC.contDiffOn
    exact S.contDiff.comp_contDiffOn (hf.comp hPair hMap)
  have hTi (u : ℝ) (hu : u ∈ Icc 0 s) : u ∈ T := ⟨by linarith [hu.1],hu.2.trans_lt hs1⟩
  have hVC : ContinuousOn (Function.uncurry v) (Icc 0 s ×ˢ univ) :=
    hV.continuousOn.mono (fun p hp => ⟨hTi _ hp.1,mem_univ _⟩)
  let D := fun p : ℝ×(E×E) => (fderiv ℝ (Function.uncurry v) p).comp
    (ContinuousLinearMap.inr ℝ ℝ (E×E))
  have hDv (u : ℝ) (hu : u ∈ Icc 0 s) (p : E×E) : HasFDerivAt (v u) (D (u,p)) p := by
    have hp : (u,p) ∈ P := ⟨hTi _ hu,mem_univ _⟩
    have hv := ((hV (u,p) hp).contDiffAt (hP.mem_nhds hp)).differentiableAt one_ne_zero
    exact hv.hasFDerivAt.comp p (hasFDerivAt_prodMk_right u p)
  have hDC (u : ℝ) (hu : u ∈ Icc 0 s) (p : E×E) : ContinuousAt D (u,p) := by
    have hp : (u,p) ∈ P := ⟨hTi _ hu,mem_univ _⟩
    have hConst : ContinuousOn (fun _ : ℝ×(E×E) => ContinuousLinearMap.inr ℝ ℝ (E×E)) P :=
      continuousOn_const
    have h := (hV.continuousOn_fderiv_of_isOpen hP le_rfl).clm_comp hConst
    exact (h (u,p) hp).continuousAt (hP.mem_nhds hp)
  have hS : ‖S‖ ≤ r := by
    apply ContinuousLinearMap.opNorm_le_bound _ hr.le
    intro z
    have hSz : S z = ((0:E),(-r) • z) := by simp [S,Prod.smul_mk]
    rw [hSz,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),norm_smul,Real.norm_eq_abs,
      abs_neg,abs_of_pos hr]
  let K : ℝ≥0 := ⟨r*((a:ℝ)*(1+r)),by positivity⟩
  have hVlip (u : ℝ) (hu : u ∈ Icc 0 s) : LipschitzWith K (v u) := by
    exact (S.lipschitzWith.comp ((hF u hu).comp (C u).lipschitzWith)).weaken (by
      apply NNReal.coe_le_coe.mp
      have hC₁ : ‖C u‖ ≤ 1+r := centerMap_bound hr hu.1 (hu.2.trans hs1.le)
      change ‖S‖*((a:ℝ)*‖C u‖) ≤ r*((a:ℝ)*(1+r))
      exact mul_le_mul hS (mul_le_mul_of_nonneg_left hC₁ a.coe_nonneg)
        (mul_nonneg a.coe_nonneg (norm_nonneg _)) hr.le)
  have hDrepr (u : ℝ) (hu : u ∈ Icc 0 s) (p : E×E) :
      D (u,p) = S.comp ((fderiv ℝ (f (ν u)) (C u p)).comp (C u)) := by
    have hpp : ((ν u),(C u p)) ∈ Ioi (0:ℝ) ×ˢ (univ : Set E) :=
      ⟨hν _ (hTi _ hu),mem_univ _⟩
    have hh := (hf _ hpp).contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hpp)
    have hfs := hh.differentiableAt one_ne_zero
    have hft : DifferentiableAt ℝ (f (ν u)) (C u p) :=
      hfs.comp (C u p) (hasFDerivAt_prodMk_right (𝕜:=ℝ) (ν u) (C u p)).differentiableAt
    have h₁ := hft.hasFDerivAt.comp p (C u).hasFDerivAt
    exact (hDv u hu p).unique (S.hasFDerivAt.comp p h₁)
  let α := fun (p : E×E) (u : ℝ) => (p.1,A u p.1 p.2)
  have hα₀ (p : E×E) : α p 0 = p := by simp [α,hA₀]
  have hα (p : E×E) (u : ℝ) (hu : u ∈ Icc 0 s) :
      HasDerivWithinAt (α p) (v u (α p u)) (Icc 0 s) u := by
    simpa [v,S,C,centerMap,α,ν,Prod.smul_mk] using
      (hasDerivWithinAt_const u (Icc 0 s) p.1).prodMk (hA u hu p.1 p.2)
  obtain ⟨L,_,hL,_,hLx,_⟩ := flow_joint_contDiffOn hs v K hVlip hVC D hDv hDC α hα₀ hα
  let I := ContinuousLinearMap.inl ℝ E E
  let Q := ContinuousLinearMap.snd ℝ E E
  let U := ContinuousLinearMap.fst ℝ E E
  let π := ((ContinuousLinearMap.compL ℝ E (E×E) E).flip I).comp
    ((ContinuousLinearMap.compL ℝ (E×E) (E×E) E) Q)
  have hComp (u : ℝ) (hu : u ∈ Icc 0 s) :
      HasFDerivAt (fun y => α (y,w) u) ((L (x,w) u).comp I) x := by
    have h : HasFDerivAt (fun p : E×E => α p u) (L (x,w) u) (x,w) := hLx u hu (x,w)
    exact h.comp x (hasFDerivAt_prodMk_left (𝕜:=ℝ) x w)
  have hℓ (u : ℝ) (hu : u ∈ Icc 0 s) : J u = π (L (x,w) u) :=
    (Q.hasFDerivAt.comp x (hComp u hu)).fderiv
  have hU (u : ℝ) (hu : u ∈ Icc 0 s) : U.comp ((L (x,w) u).comp I) =
      ContinuousLinearMap.id ℝ E := by
    exact (U.hasFDerivAt.comp x (hComp u hu)).unique (hasFDerivAt_id x)
  have hLval (u : ℝ) (hu : u ∈ Icc 0 s) (z : E) : L (x,w) u (z,0) = (z,J u z) := by
    exact Prod.ext (congrArg (fun L : E→L[ℝ]E => L z) (hU u hu))
      (congrArg (fun L : E→L[ℝ]E => L z) (hℓ u hu).symm)
  have hP' := π.hasFDerivAt.comp_hasDerivWithinAt t (hL (x,w) t ht)
  refine (hP'.congr hℓ (hℓ t ht)).congr_deriv ?_
  ext z
  change (D (t,α (x,w) t) (L (x,w) t (z,0))).2 =
    -r • (fderiv ℝ (f R) Y) (z+(r*t) • J t z)
  rw [hDrepr t ht,hLval t ht]
  rfl

end
end ColdStartV13.GainAxisFirstVariation
