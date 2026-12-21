import ColdStartV13.GainAngleRead
import ColdStartV13.GainActualForwardClock
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology NNReal
open ColdStartV13.GainAngleRead ColdStartV13.GainAngleFlow

namespace ColdStartV13.GainMixedGainOrigin

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private local instance : NormedAddCommGroup ((ℝ×E)→L[ℝ]E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((ℝ×E)→L[ℝ]E) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E→L[ℝ]E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E→L[ℝ]E) := ContinuousLinearMap.toNormedSpace

private theorem vanish_smul_hasDerivAt (f : ℝ→E) (h : ContinuousAt f 0) :
    HasDerivAt (fun t : ℝ => t • f t) (f 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (h.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  have hp : ({(0:ℝ)}ᶜ : Set ℝ) ∈ 𝓝[≠] (0:ℝ) := self_mem_nhdsWithin
  filter_upwards [hp] with t ht
  have ht' : t ≠ 0 := ht
  simp [slope,ht']

private theorem fixed_radius_hessian
    (f : ℝ→E→E) {r : ℝ} (hr : 0 < r) (x w g : E)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E))) :
    fderiv ℝ (fderiv ℝ (Function.uncurry f)) (r,x) (0,w) (0,g) =
      fderiv ℝ (fderiv ℝ (f r)) x w g := by
  let F := Function.uncurry f
  let S : Set (ℝ×E) := Ioi 0 ×ˢ univ
  have hS : IsOpen S := isOpen_Ioi.prod isOpen_univ
  let I := ContinuousLinearMap.inr ℝ ℝ E
  let C := (ContinuousLinearMap.compL ℝ E (ℝ×E) E).flip I
  have hF (y : E) : ContDiffAt ℝ 2 F (r,y) :=
    (hf (r,y) ⟨hr,mem_univ _⟩).contDiffAt (hS.mem_nhds ⟨hr,mem_univ _⟩)
  have hD (y : E) : fderiv ℝ (f r) y = C (fderiv ℝ F (r,y)) := by
    have h := ((hF y).differentiableAt (by norm_num)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) r y)
    exact h.fderiv
  have h₂ := ((hF x).fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have hh := C.hasFDerivAt.comp x (h₂.hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) r x))
  conv_rhs => rw [funext hD]
  change _ = (fderiv ℝ (⇑C ∘ (fderiv ℝ F ∘ fun y => (r,y))) x) w g
  rw [hh.fderiv]
  rfl

set_option maxHeartbeats 900000 in
/-- Origin mixed gain jet of the ordered physical force read. No second
time or angle differentiability of the axis ODE solution is postulated. -/
theorem ordered_force_mixedGain_zero
    (A : ℝ→ℝ→E→E→E) (f : ℝ→E→E)
    {r s b : ℝ} (hr : 0 < r) (hs : 0 < s) (hs1 : s < 1) (hb : s < b)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)))
    (hA : ContDiffOn ℝ 1 (fun p : AngleState E => A p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Ioo (-b) b ×ˢ (univ : Set (ℝ×(E×E)))))
    (hA₀ : ∀ θ x w, A 0 θ x w = w)
    (he : ∀ t ∈ Icc 0 s, ∀ θ x w, A t (-θ) x w = A t θ x w)
    (x w g : E) :
    HasDerivWithinAt (fun t => deriv (orderedForce A f r x w g t) 0)
      ((r^2) • fderiv ℝ (fderiv ℝ (f r)) x w g) (Icc 0 s) 0 := by
  let S : Set (AngleState E) := Ioo (-b) b ×ˢ univ
  let T : Set (ℝ×E) := Ioi 0 ×ˢ univ
  let F := Function.uncurry f
  let α := fun p : AngleState E => A p.1 p.2.1 p.2.2.1 p.2.2.2
  let L := fun t : ℝ => fderiv ℝ (fun z => A t 0 z w) x g
  let ρ := fun t : ℝ => r*Real.sqrt (1-t^2)
  let z := fun t : ℝ => (ρ t,x+(r*t) • A t 0 x w)
  let v := fun t : ℝ => ((0:ℝ),g+(r*t) • L t)
  let J := fun t : ℝ => fderiv ℝ F (z t)
  have hb₀ : 0 < b := hs.trans hb
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hT : IsOpen T := isOpen_Ioi.prod isOpen_univ
  have h0S : ((0:ℝ),(0:ℝ),x,w) ∈ S :=
    ⟨⟨by linarith,hb₀⟩,mem_univ _⟩
  let path := fun t : ℝ => (t,(0:ℝ),x,w)
  have hpath : ContinuousAt path 0 := by fun_prop
  have hApath : ContinuousAt (fun t => A t 0 x w) 0 := by
    have hc : ContinuousAt α (path 0) :=
      ((hA _ h0S).contDiffAt (hS.mem_nhds h0S)).continuousAt
    change ContinuousAt (α ∘ path) 0
    exact hc.tendsto.comp hpath.tendsto
  have hL₀ : L 0 = 0 := by
    unfold L
    simp [hA₀]
  let I : E→L[ℝ]AngleState E := (ContinuousLinearMap.inr ℝ ℝ (ℝ×(E×E))).comp
    ((ContinuousLinearMap.inr ℝ ℝ (E×E)).comp (ContinuousLinearMap.inl ℝ E E))
  have hD (t : ℝ) (ht : t ∈ Ioo (-b) b) :
      fderiv ℝ (fun y => A t 0 y w) x = (fderiv ℝ α (t,0,x,w)).comp I := by
    have hp : (t,(0:ℝ),x,w) ∈ S := ⟨ht,mem_univ _⟩
    have hh := ((hA _ hp).contDiffAt (hS.mem_nhds hp)).differentiableAt one_ne_zero
    have hin := (hasFDerivAt_prodMk_right (𝕜:=ℝ) t ((0:ℝ),x,w)).comp x
      ((hasFDerivAt_prodMk_right (𝕜:=ℝ) (0:ℝ) (x,w)).comp x
        (hasFDerivAt_prodMk_left (𝕜:=ℝ) x w))
    exact (hh.hasFDerivAt.comp x hin).fderiv
  have hLC : ContinuousAt L 0 := by
    have hh := hA.continuousOn_fderiv_of_isOpen hS le_rfl
    have hc : ContinuousAt (fderiv ℝ α) (path 0) :=
      (hh _ h0S).continuousAt (hS.mem_nhds h0S)
    have h' : ContinuousAt (fun t : ℝ => fderiv ℝ α (t,0,x,w)) 0 := hc.tendsto.comp hpath.tendsto
    have h : ContinuousAt (fun t : ℝ => fderiv ℝ α (t,0,x,w) (I g)) 0 :=
      h'.clm_apply continuousAt_const
    refine h.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds h0S.1] with t ht
    unfold L
    rw [hD t ht]
    rfl
  have hρ : HasDerivAt ρ 0 0 := by
    have h := (hasDerivAt_const (0:ℝ) (1:ℝ)).sub ((hasDerivAt_id (0:ℝ)).pow 2)
    simpa [ρ] using (h.sqrt (by norm_num : (1 - (0:ℝ)^2) ≠ 0)).const_mul r
  have hz : HasDerivAt z (0,r • w) 0 := by
    have hh := ((vanish_smul_hasDerivAt (fun t => A t 0 x w) hApath).const_smul r).const_add x
    simpa only [z,hA₀,mul_smul,Pi.smul_apply] using hρ.prodMk hh
  have hv : HasDerivAt v 0 0 := by
    have hh := ((vanish_smul_hasDerivAt L hLC).const_smul r).const_add g
    change HasDerivAt v ((0:ℝ),(0:E)) 0
    simpa only [v,hL₀,smul_zero,mul_smul,Pi.smul_apply] using
      (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk hh
  have hz₀ : z 0 = (r,x) := by simp [z,ρ]
  have hv₀ : v 0 = (0,g) := by simp [v]
  have hj₂ : DifferentiableAt ℝ (fderiv ℝ F) (z 0) := by
    have hp : z 0 ∈ T := by rw [hz₀]; exact ⟨hr,mem_univ _⟩
    have hc : ContDiffAt ℝ 2 F (z 0) := (hf _ hp).contDiffAt (hT.mem_nhds hp)
    have h₂ := hc.fderiv_right (m:=1) (by norm_num)
    exact h₂.differentiableAt one_ne_zero
  have hj := hj₂.hasFDerivAt.comp_hasDerivAt 0 hz
  have hJv := ((hj.clm_apply hv).const_smul r).hasDerivWithinAt (s:=Icc 0 s)
  have hEq (t : ℝ) (ht : t ∈ Icc 0 s) :
      deriv (orderedForce A f r x w g t) 0 = r • J t (v t) := by
    have hf₁ := hf.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
    rw [(ordered_force_hasDerivAt A f hr hs hs1 hb hf₁ hA hA₀ he ht x w g).deriv]
    let Y := fun y => y+(r*t) • A t 0 y w
    have hprop : z t ∈ T := by
      have hpos : 0 < 1-t^2 := by
        nlinarith [mul_pos (show 0 < 1-t by linarith [ht.2.trans_lt hs1])
          (show 0 < 1+t by linarith [ht.1])]
      exact ⟨mul_pos hr (Real.sqrt_pos.mpr hpos),mem_univ _⟩
    have hF := ((hf _ hprop).contDiffAt (hT.mem_nhds hprop)).differentiableAt (by norm_num)
    have ht' : t ∈ Ioo (-b) b := ⟨by linarith [ht.1],ht.2.trans_lt hb⟩
    have hA' : DifferentiableAt ℝ (fun y => A t 0 y w) x := by
      have hp : (t,(0:ℝ),x,w) ∈ S := ⟨ht',mem_univ _⟩
      have hc := ((hA _ hp).contDiffAt (hS.mem_nhds hp)).differentiableAt one_ne_zero
      have hd : DifferentiableAt ℝ (fun y : E => (t,(0:ℝ),y,w) : E→AngleState E) x := by fun_prop
      exact hc.comp x hd
    have hY : HasFDerivAt Y (ContinuousLinearMap.id ℝ E +
        (r*t) • fderiv ℝ (fun y => A t 0 y w) x) x :=
      (hasFDerivAt_id x).add (hA'.hasFDerivAt.const_smul (r*t))
    have hP := (hasFDerivAt_prodMk_right (𝕜:=ℝ) (ρ t) (Y x)).comp x hY
    have hh := (hF.hasFDerivAt.comp x hP).fderiv
    change r • (fderiv ℝ (F ∘ (fun y : E => (ρ t,y)) ∘ Y) x) g = _
    rw [hh]
    rfl
  have h0 : (0:ℝ) ∈ Icc 0 s := ⟨le_rfl,hs.le⟩
  refine (hJv.congr hEq (hEq 0 h0)).congr_deriv ?_
  rw [hz₀,hv₀,map_zero,add_zero]
  have h' : ((0:ℝ),r • w) = r • ((0:ℝ),w) := by simp
  rw [h',map_smul,smul_apply,smul_smul,← pow_two,fixed_radius_hessian f hr x w g hf]

end
end ColdStartV13.GainMixedGainOrigin
