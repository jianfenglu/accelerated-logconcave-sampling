import ColdStartV13.VisitGaussianOffTreeSolve
import Mathlib.MeasureTheory.SpecificCodomains.Pi

namespace ColdStartV13.VisitGaussianPhysicalFitMoments
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.ComparisonImpulseGrowth
open ColdStartV13.VisitGaussianInitialMismatch (rms linear_error)
open MeasureTheory Finset
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

/-- Qualitative L² of the original coupled local table from finite
input moments; no frequency/approximation hypothesis and no
independence of x, W and G is required. -/
theorem finite {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (C : Data d)
    {r R δ : ℝ} (h : Valid C r R δ)
    (x W G : Ω→E) (hx : MemLp x 2 μ) (hW : MemLp W 2 μ) (hG : MemLp G 2 μ) :
    ∀ j,MemLp (fun z=>fit C h (x z) (W z,G z) j) 2 μ ∧
      MemLp (fun z=>forceFit C h (x z) (W z,G z) j) 2 μ := by
  let b := fun z=>rhs C r R (x z) (W z,G z)
  let f := ColdStartV13.ImplicitRowMap.solve (coefficient C.p r δ R C.L)
    (nodeForce C r R) (force_lip C h) (budget C h).1 (contracts C h)
  have hB : MemLp b 2 μ := MemLp.of_eval (fun j=>
    (hx.add (hW.const_smul (r*tAt C.p R j))).add (hG.const_smul (r*θAt C.p R C.L j)))
  have hf := solve_lipschitz _ _ (force_lip C h) (budget C h).1 (contracts C h)
  let f₀ := fun z=>f z-f 0
  have hf₀ := hf.sub (LipschitzWith.const (α:=Cube C.p→E) (f 0))
  have hLp : MemLp (f ∘ b) 2 μ := by
    have h0 : f₀ 0=0 := sub_self _
    have hM := hf₀.comp_memLp h0 hB
    have e : f ∘ b=(f₀ ∘ b)+(fun _=>f 0) := by
      funext w
      exact (sub_add_cancel (f (b w)) (f 0)).symm
    rw [e]
    exact hM.add (memLp_const (f 0))
  intro j
  have hj : MemLp (fun z=>fit C h (x z) (W z,G z) j) 2 μ := hLp.eval j
  let F := nodeForce C r R j
  let fJ := fun u=>F u-F 0
  have hJ := (force_lip C h j).sub (LipschitzWith.const (α:=E) (F 0))
  have hJ₀ : fJ 0=0 := sub_self _
  refine ⟨hj,?_⟩
  let xJ := fun z=>fit C h (x z) (W z,G z) j
  have e : (fun z=>forceFit C h (x z) (W z,G z) j)=(fJ ∘ xJ)+(fun _=>F 0) := by
    funext z
    exact (sub_add_cancel (F (xJ z)) (F 0)).symm
  rw [e]
  exact (hJ.comp_memLp hJ₀ hj).add (memLp_const (F 0))

/-- Direct affine creator-row RMS from the actual arbitrary-`R,δ`
fit. Only its original U/angle shifts and original coefficient row
appear, so the stored center-growth absorption can be applied uniformly. -/
theorem center_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (C : Data d)
    {r R δ : ℝ} (h : Valid C r R δ)
    (x W G : Ω→E) (hx : MemLp x 2 μ) (hW : MemLp W 2 μ) (hG : MemLp G 2 μ)
    {Q : ℝ} (hQ : 0≤Q)
    (hQb : ∀ j,rms μ (fun z=>forceFit C h (x z) (W z,G z) j)≤Q)
    (j : Cube C.p) :
    rms μ (fun z=>fit C h (x z) (W z,G z) j)≤
      rms μ x+rms μ W+rms μ G+(bound C h:ℝ)*Q := by
  let b := fun z=>rhs C r R (x z) (W z,G z) j
  let f := fun k z=>forceFit C h (x z) (W z,G z) k
  let g := fun z=>fit C h (x z) (W z,G z) j
  let t:=r*tAt C.p R j
  let θ:=r*θAt C.p R C.L j
  have hB : MemLp b 2 μ := (hx.add (hW.const_smul t)).add (hG.const_smul θ)
  have hM := finite μ C h x W G hx hW hG
  have hEq z : g z=b z+∑ k,coefficient C.p r δ R C.L j k • f k z :=
    fit_eq C h (x z) (W z,G z) j
  have hE := linear_error μ (coefficient C.p r δ R C.L j) f
    (fun k=>(hM k).2) b g hB (hM j).1 hEq
  have hT := time_bounds C.p R
    (QuadratureError.node_mem_unitInterval (2^C.p) j.2.1).1
    (QuadratureError.node_mem_unitInterval (2^C.p) j.2.1).2
  have hTab : |t|≤1 := by
    have ht0 : 0≤t := mul_nonneg (radius_pos C h).le hT.1
    rw [abs_of_nonneg ht0]
    exact (mul_le_of_le_one_left hT.1 h.radius_hi).trans (hT.2.trans (endpoint_le_one R))
  have hΘ := tilt_abs (R₀:=R) (show 0<(C.L:ℝ) from zero_lt_two.trans_le C.frame.L_floor)
    (QuadratureError.node_mem_unitInterval (2^C.p) j.2.2).1
    (QuadratureError.node_mem_unitInterval (2^C.p) j.2.2).2
  have habθ : |θ|≤1 := by
    have hab : |θAt C.p R C.L j|≤1 := hΘ.trans
      ((div_le_one (zero_lt_two.trans_le C.frame.L_floor)).mpr (by
        nlinarith [sq_nonneg R,(ratio_pos C h).le,h.ratio_hi,C.frame.L_floor]))
    rw [show θ=r*θAt C.p R C.L j from rfl,abs_mul,
      abs_of_nonneg (radius_pos C h).le]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.radius_hi).trans hab
  have hb' : rms μ b≤rms μ x+rms μ W+rms μ G := by
    let v := fun z=>x z+t • W z
    have hv : MemLp v 2 μ := hx.add (hW.const_smul t)
    have h₂ := lpNorm_add_le (g := fun z=>θ • G z) hv (by norm_num)
    have h₁ := lpNorm_add_le (g := fun z=>t • W z) hx (by norm_num)
    change lpNorm (v+(θ • G)) 2 μ≤_
    refine h₂.trans (add_le_add ?_ ?_)
    · change lpNorm (x+(t • W)) 2 μ≤_
      refine h₁.trans (add_le_add (le_rfl : lpNorm x 2 μ≤rms μ x) ?_)
      change lpNorm (t • W) 2 μ≤_
      rw [lpNorm_const_smul]
      change ‖t‖ * rms μ W≤rms μ W
      rw [Real.norm_eq_abs]
      exact mul_le_of_le_one_left ENNReal.toReal_nonneg hTab
    · change lpNorm (θ • G) 2 μ≤_
      rw [lpNorm_const_smul]
      change ‖θ‖ * rms μ G≤rms μ G
      rw [Real.norm_eq_abs]
      exact mul_le_of_le_one_left ENNReal.toReal_nonneg habθ
  refine hE.trans (add_le_add hb' ?_)
  calc
    _ ≤ ∑ k, |coefficient C.p r δ R C.L j k| * Q :=
      Finset.sum_le_sum fun k _=>mul_le_mul_of_nonneg_left (hQb k) (abs_nonneg _)
    _ = (∑ k,|coefficient C.p r δ R C.L j k|)*Q := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((budget C h).1 j) hQ

end
end ColdStartV13.VisitGaussianPhysicalFitMoments
#print axioms ColdStartV13.VisitGaussianPhysicalFitMoments.finite
#print axioms ColdStartV13.VisitGaussianPhysicalFitMoments.center_bound
