import ColdStartV13.GainAxisFirstVariation
import ColdStartV13.GainAngleRead

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology NNReal
open ColdStartV13.GainAngleRead ColdStartV13.GainAngleFlow ColdStartV13.GainAxisFirstVariation

namespace ColdStartV13.GainMixedGain

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : NormedAddCommGroup ((ℝ×E)→L[ℝ]E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((ℝ×E)→L[ℝ]E) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E→L[ℝ]E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E→L[ℝ]E) := ContinuousLinearMap.toNormedSpace

/-- Exact coefficients for the nonzero horizontal gain derivative of the
angular slope. All center derivatives are derivatives of the actual axis. -/
def gainSlopeJet (A : ℝ→ℝ→E→E→E) (f : ℝ→E→E) (r t : ℝ) (x w g : E) : E :=
  let ρ := r*Real.sqrt (1-t^2)
  let y := x+(r*t) • A t 0 x w
  let dρ := -r*t/Real.sqrt (1-t^2)
  let dy := r • A t 0 x w+(r*t) • (-r • f ρ y)
  let J := fderiv ℝ (fun x' => A t 0 x' w) x
  let B := ContinuousLinearMap.id ℝ E+(r*t) • J
  let dB := r • J+(r*t) • (-r • (fderiv ℝ (f ρ) y).comp B)
  let F := Function.uncurry f
  r • ((fderiv ℝ (fderiv ℝ F) (ρ,y) (dρ,dy)) (0,B g) +
    (fderiv ℝ F (ρ,y)) (0,dB g))

set_option maxHeartbeats 1200000 in
/-- Exact mixed derivative at every horizontal gain in the forward clock,
including the endpoints as derivatives within the gain segment.
The positive residual-radius variation is retained explicitly. -/
theorem ordered_force_mixedGain
    (A : ℝ→ℝ→E→E→E) (f : ℝ→E→E)
    {r s b : ℝ} (hr : 0 < r) (hs : 0 < s) (hs1 : s < 1) (hb : s < b)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)))
    (hA : ContDiffOn ℝ 1 (fun p : AngleState E => A p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Ioo (-b) b ×ˢ (univ : Set (ℝ×(E×E)))))
    (hA₀ : ∀ θ x w, A 0 θ x w = w)
    (he : ∀ t ∈ Icc 0 s, ∀ θ x w, A t (-θ) x w = A t θ x w)
    (a : ℝ≥0) (hF : ∀ t ∈ Icc 0 s, LipschitzWith a (f (r*Real.sqrt (1-t^2))))
    (hODE : ∀ t ∈ Icc 0 s, ∀ x w, HasDerivWithinAt (fun u => A u 0 x w)
      (-r • f (r*Real.sqrt (1-t^2)) (x+(r*t) • A t 0 x w)) (Icc 0 s) t)
    (x w g : E) (t : ℝ) (ht : t ∈ Icc 0 s) :
    HasDerivWithinAt (fun u => deriv (orderedForce A f r x w g u) 0)
      (gainSlopeJet A f r t x w g) (Icc 0 s) t := by
  let S : Set ℝ := Icc 0 s
  let P : Set (ℝ×E) := Ioi 0 ×ˢ univ
  let F := Function.uncurry f
  let ρ := fun u : ℝ => r*Real.sqrt (1-u^2)
  let y := fun u : ℝ => x+(r*u) • A u 0 x w
  let z := fun u : ℝ => (ρ u,y u)
  let J := fun u => fderiv ℝ (fun x' => A u 0 x' w) x
  let B := fun u => ContinuousLinearMap.id ℝ E+(r*u) • J u
  let C := fun u => fderiv ℝ F (z u)
  let V := fun u => ((0:ℝ),B u g)
  have hP : IsOpen P := isOpen_Ioi.prod isOpen_univ
  have hpos (u : ℝ) (hu : u ∈ S) : 0 < 1-u^2 := by
    nlinarith [mul_pos (show 0 < 1-u by linarith [hu.2.trans_lt hs1])
      (show 0 < 1+u by linarith [hu.1])]
  have hzP (u : ℝ) (hu : u ∈ S) : z u ∈ P :=
    ⟨mul_pos hr (Real.sqrt_pos.mpr (hpos u hu)),mem_univ _⟩
  have hρ : HasDerivAt ρ (-r*t/Real.sqrt (1-t^2)) t := by
    have hd := (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 2)
    have hh := (hd.sqrt (hpos t ht).ne').const_mul r
    apply hh.congr_deriv
    simp only [zero_sub,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one,mul_one,id_eq,
      Pi.sub_apply,Pi.pow_apply]
    field_simp [(Real.sqrt_pos.mpr (hpos t ht)).ne']
  have hy : HasDerivWithinAt y (r • A t 0 x w + (r*t) • (-r • f (ρ t) (y t))) S t := by
    let a₀ := (hasDerivAt_id t).const_mul r
    simpa only [y,ρ,id_eq,mul_one,add_comm] using
      ((a₀.hasDerivWithinAt (s:=S)).fun_smul (hODE t ht x w)).const_add x
  have hz := hρ.hasDerivWithinAt.prodMk hy
  have hJ := axis_center_derivative_hasDerivWithinAt hr hs hs1 f
    (hf.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)) a hF (fun t => A t 0) (hA₀ 0) hODE x w t ht
  have hB : HasDerivWithinAt B
      (r • J t+(r*t) • (-r • (fderiv ℝ (f (ρ t)) (y t)).comp (B t))) S t := by
    let a₀ := (hasDerivAt_id t).const_mul r
    simpa only [B,J,ρ,y,id_eq,mul_one,add_comm] using
      ((a₀.hasDerivWithinAt (s:=S)).fun_smul hJ).const_add (ContinuousLinearMap.id ℝ E)
  let dB := r • J t+(r*t) • (-r • (fderiv ℝ (f (ρ t)) (y t)).comp (B t))
  have hV : HasDerivWithinAt V (0,dB g) S t := by
    have h : HasDerivWithinAt (fun u => B u g) (dB g) S t := by
      simpa only [map_zero,add_zero] using
        (hB.clm_apply (hasDerivWithinAt_const t S g))
    exact (hasDerivWithinAt_const t S (0:ℝ)).prodMk h
  have hc : ContDiffAt ℝ 2 F (z t) := (hf _ (hzP t ht)).contDiffAt (hP.mem_nhds (hzP t ht))
  have hc₂ := hc.fderiv_right (m:=1) (by norm_num)
  have hC := (hc₂.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt t hz
  have hCV := (hC.clm_apply hV).const_smul r
  have hEq (u : ℝ) (hu : u ∈ S) :
      deriv (orderedForce A f r x w g u) 0 = r • C u (V u) := by
    have hf₁ := hf.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
    rw [(ordered_force_hasDerivAt A f hr hs hs1 hb hf₁ hA hA₀ he hu x w g).deriv]
    let Y := fun y => y+(r*u) • A u 0 y w
    have hF := ((hf _ (hzP u hu)).contDiffAt (hP.mem_nhds (hzP u hu))).differentiableAt (by norm_num)
    have hu' : u ∈ Ioo (-b) b := ⟨by linarith [hu.1],hu.2.trans_lt hb⟩
    have hA' : DifferentiableAt ℝ (fun y => A u 0 y w) x := by
      let S' : Set (AngleState E) := Ioo (-b) b ×ˢ univ
      have hS' : IsOpen S' := isOpen_Ioo.prod isOpen_univ
      have hp : (u,(0:ℝ),x,w) ∈ S' := ⟨hu',mem_univ _⟩
      have hc := ((hA _ hp).contDiffAt (hS'.mem_nhds hp)).differentiableAt one_ne_zero
      have hd : DifferentiableAt ℝ (fun y : E => (u,(0:ℝ),y,w) : E→AngleState E) x := by fun_prop
      exact hc.comp x hd
    have hY : HasFDerivAt Y (B u) x :=
      (hasFDerivAt_id x).add (hA'.hasFDerivAt.const_smul (r*u))
    have hP := (hasFDerivAt_prodMk_right (𝕜:=ℝ) (ρ u) (Y x)).comp x hY
    have hh := (hF.hasFDerivAt.comp x hP).fderiv
    change r • (fderiv ℝ (F ∘ (fun q : E => (ρ u,q)) ∘ Y) x) g = _
    rw [hh]
    rfl
  exact hCV.congr hEq (hEq t ht)

end
end ColdStartV13.GainMixedGain
