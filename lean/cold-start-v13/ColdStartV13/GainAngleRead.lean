import ColdStartV13.GainAngleFlow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual ordered angular composition: vertical scalar gain first, then the
horizontal conditional update. The angle derivative is genuinely derived. -/

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace Metric
open scoped Topology NNReal
open ColdStartV13.GainAngleFlow

namespace ColdStartV13.GainAngleRead

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def shiftedCenter (A : ℝ→ℝ→E→E→E) (r : ℝ) (x g : E) (θ : ℝ) : E :=
  x+(r*θ) • A θ 0 x g

def orderedRead (A : ℝ→ℝ→E→E→E) (r : ℝ) (x w g : E) (t θ : ℝ) : E :=
  A t θ (shiftedCenter A r x g θ) w

def orderedForce (A : ℝ→ℝ→E→E→E) (f : ℝ→E→E) (r : ℝ) (x w g : E) (t θ : ℝ) : E :=
  f (r*Real.sqrt (1-t^2-θ^2))
    (shiftedCenter A r x g θ + (r*t) • orderedRead A r x w g t θ)


theorem vertical_shift_hasDerivAt
    (A : ℝ→ℝ→E→E→E) (r : ℝ) (x g : E)
    (hA : DifferentiableAt ℝ (fun θ => A θ 0 x g) 0)
    (hA₀ : A 0 0 x g = g) :
    HasDerivAt (shiftedCenter A r x g) (r • g) 0 := by
  have hscale := (hasDerivAt_id (0:ℝ)).const_mul r
  change HasDerivAt (x + (fun θ => (r*θ) • A θ 0 x g) ·) (r • g) 0
  rw [hasDerivAt_const_add_iff]
  have h := hscale.smul hA.hasDerivAt
  exact h.congr_deriv (by simp [hA₀])

theorem angular_derivative_of_even {p : ℝ→E} {v : E} (hp : HasDerivAt p v 0)
    (he : ∀ θ, p (-θ) = p θ) : v = 0 := by
  have hJ : HasDerivAt (fun t : ℝ => -t) (-1:ℝ) 0 := (hasDerivAt_id (0:ℝ)).neg
  have hc : (0:ℝ) = -(0:ℝ) := neg_zero.symm
  have h := HasDerivAt.scomp_of_eq 0 hp hJ hc
  have heq : (p ∘ fun t : ℝ => -t) = p := funext he
  have hneg : HasDerivAt p (-v) 0 := by
    simpa only [heq,neg_one_smul] using h
  have hv := hp.unique hneg
  have h2 : (2:ℝ) • v = 0 := by rw [two_smul,add_eq_zero_iff_eq_neg]; exact hv
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

theorem ordered_read_hasDerivAt (A : ℝ→ℝ→E→E→E) {r s b : ℝ} (hs : 0 < s) (hb : s < b)
    (hA : ContDiffOn ℝ 1 (fun p : AngleState E => A p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Ioo (-b) b ×ˢ (univ : Set (ℝ×(E×E)))))
    (hA₀ : ∀ θ x w, A 0 θ x w = w)
    (he : ∀ t ∈ Icc 0 s, ∀ θ x w, A t (-θ) x w = A t θ x w)
    {t : ℝ} (ht : t ∈ Icc 0 s) (x w g : E) :
    HasDerivAt (orderedRead A r x w g t)
      (r • fderiv ℝ (fun y => A t 0 y w) x g) 0 := by
  have ht' : t ∈ Ioo (-b) b := ⟨by linarith [ht.1],ht.2.trans_lt hb⟩
  have h0 : (0:ℝ) ∈ Ioo (-b) b := ⟨by linarith,hs.trans hb⟩
  let S : Set (AngleState E) := Ioo (-b) b ×ˢ Set.univ
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hDA (p : AngleState E) (hp : p ∈ S) :
      DifferentiableAt ℝ (fun p : AngleState E => A p.1 p.2.1 p.2.2.1 p.2.2.2) p :=
    ((hA p hp).contDiffAt (hS.mem_nhds hp)).differentiableAt one_ne_zero
  have hVert : DifferentiableAt ℝ (fun θ => A θ 0 x g) 0 := by
    have hJ : DifferentiableAt ℝ (fun θ : ℝ => (θ,(0:ℝ),x,g) : ℝ→AngleState E) 0 := by fun_prop
    exact (hDA (0,0,x,g) ⟨h0,mem_univ _⟩).comp 0 hJ
  have hX := vertical_shift_hasDerivAt A r x g hVert (hA₀ 0 x g)
  have hX₀ : shiftedCenter A r x g 0 = x := by simp [shiftedCenter]
  let H := fun (p : ℝ×E) => A t p.1 p.2 w
  let L := fderiv ℝ H (0,x)
  have hH : HasFDerivAt H L (0,x) := by
    have hJ : DifferentiableAt ℝ (fun p : ℝ×E => (t,p.1,p.2,w) : (ℝ×E)→AngleState E) (0,x) := by fun_prop
    exact ((hDA (t,0,x,w) ⟨ht',mem_univ _⟩).comp (0,x) hJ).hasFDerivAt
  have hJ : HasDerivAt (fun θ : ℝ => (θ,x)) (1,0) 0 :=
    (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 x)
  have hAng := hH.comp_hasDerivAt (0:ℝ) hJ
  have hL₀ := angular_derivative_of_even hAng (fun θ => he t ht θ x w)
  have hC : fderiv ℝ (fun y => A t 0 y w) x = L.comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    (hH.comp x (hasFDerivAt_prodMk_right (0:ℝ) x)).fderiv
  have hH' : HasFDerivAt H L (0,shiftedCenter A r x g 0) := by rwa [hX₀]
  have h := hH'.comp_hasDerivAt (0:ℝ) ((hasDerivAt_id (0:ℝ)).prodMk hX)
  have heq : (L (1,r • g)) = r • fderiv ℝ (fun y => A t 0 y w) x g := by
    rw [hC]
    change L (1,r • g) = r • L (0,g)
    rw [show ((1:ℝ),r • g) = ((1:ℝ),(0:E)) + ((0:ℝ),r • g) by simp,
      map_add,hL₀,zero_add,show ((0:ℝ),r • g) = r • ((0:ℝ),g) by simp,map_smul]
  exact h.congr_deriv heq

theorem ordered_force_hasDerivAt (A : ℝ→ℝ→E→E→E) (f : ℝ→E→E)
    {r s b : ℝ} (hr : 0 < r) (hs : 0 < s) (hs1 : s < 1) (hb : s < b)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)))
    (hA : ContDiffOn ℝ 1 (fun p : AngleState E => A p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Ioo (-b) b ×ˢ (univ : Set (ℝ×(E×E)))))
    (hA₀ : ∀ θ x w, A 0 θ x w = w)
    (he : ∀ t ∈ Icc 0 s, ∀ θ x w, A t (-θ) x w = A t θ x w)
    {t : ℝ} (ht : t ∈ Icc 0 s) (x w g : E) :
    HasDerivAt (orderedForce A f r x w g t)
      (r • fderiv ℝ (fun y => f (r*Real.sqrt (1-t^2)) (y+(r*t) • A t 0 y w)) x g) 0 := by
  have hQ := ordered_read_hasDerivAt A (r:=r) hs hb hA hA₀ he ht x w g
  let V := fun θ : ℝ => r*Real.sqrt (1-t^2-θ^2)
  let B := orderedRead A r x w g t
  let X := shiftedCenter A r x g
  let Y := fun y => y+(r*t) • A t 0 y w
  have hX₀ : X 0 = x := by simp [X,shiftedCenter]
  have hB₀ : B 0 = A t 0 x w := by simp [B,orderedRead,shiftedCenter]
  have hb0 : 0 < b := hs.trans hb
  let S : Set (AngleState E) := Ioo (-b) b ×ˢ Set.univ
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have htS : t ∈ Ioo (-b) b := ⟨by linarith [ht.1],ht.2.trans_lt hb⟩
  have hvert : DifferentiableAt ℝ (fun θ => A θ 0 x g) 0 := by
    have hp : ((0:ℝ),(0:ℝ),x,g) ∈ S := ⟨⟨by linarith,hb0⟩,mem_univ _⟩
    have hJ : DifferentiableAt ℝ (fun θ : ℝ => (θ,(0:ℝ),x,g) : ℝ→AngleState E) 0 := by fun_prop
    exact (((hA _ hp).contDiffAt (hS.mem_nhds hp)).differentiableAt one_ne_zero).comp 0 hJ
  have hdX := vertical_shift_hasDerivAt A r x g hvert (hA₀ 0 x g)
  have hbase : 0 < 1-t^2 := by
    nlinarith [mul_pos (show 0 < 1-t from sub_pos.mpr (ht.2.trans_lt hs1))
      (show 0 < 1+t by linarith [ht.1])]
  have hV : HasDerivAt V 0 0 := by
    have hbaseD := (hasDerivAt_const (0:ℝ) (1-t^2)).sub ((hasDerivAt_id (0:ℝ)).pow 2)
    have h := (hbaseD.sqrt (by simpa using hbase.ne')).const_mul r
    simpa [V] using h
  have hA' : DifferentiableAt ℝ (fun y => A t 0 y w) x := by
    have hp : (t,(0:ℝ),x,w) ∈ S := ⟨htS,mem_univ _⟩
    have hJ : DifferentiableAt ℝ (fun y : E => (t,(0:ℝ),y,w) : E→AngleState E) x := by fun_prop
    exact (((hA _ hp).contDiffAt (hS.mem_nhds hp)).differentiableAt one_ne_zero).comp x hJ
  have hDY := (hasFDerivAt_id x).add (hA'.hasFDerivAt.const_smul (r*t))
  have hD_Y : HasFDerivAt Y (fderiv ℝ Y x) x := by
    exact (show HasFDerivAt Y _ x from hDY).differentiableAt.hasFDerivAt
  have hD_Y' : fderiv ℝ Y x g = g+(r*t) • fderiv ℝ (fun y => A t 0 y w) x g := by
    have fd : HasFDerivAt Y (ContinuousLinearMap.id ℝ E +
        (r*t) • fderiv ℝ (fun y => A t 0 y w) x) x := hDY
    rw [fd.fderiv]
    rfl
  have hZ : HasDerivAt (fun θ => (V θ,X θ+(r*t) • B θ))
      (0,r • fderiv ℝ Y x g) 0 := by
    refine (hV.prodMk (hdX.add (hQ.const_smul (r*t)))).congr_deriv ?_
    rw [hD_Y',smul_add,smul_comm (r*t) r]
  have hZ₀ : (V 0,X 0+(r*t) • B 0) = (r*Real.sqrt (1-t^2),Y x) := by
    simp [V,hX₀,hB₀,Y]
  let z : ℝ×E := (r*Real.sqrt (1-t^2),Y x)
  have hz : z ∈ Ioi (0:ℝ) ×ˢ (univ : Set E) :=
    ⟨mul_pos hr (Real.sqrt_pos.mpr hbase),mem_univ _⟩
  have hF : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) z) z :=
    (((hf z hz).contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
  have hPair := (hasFDerivAt_prodMk_right (𝕜:=ℝ) (r*Real.sqrt (1-t^2)) (Y x)).comp x hD_Y
  have hChain := hF.comp x hPair
  have hFd : fderiv ℝ (fun y => f (r*Real.sqrt (1-t^2)) (Y y)) x =
      (fderiv ℝ (Function.uncurry f) z).comp
        ((ContinuousLinearMap.inr ℝ ℝ E).comp (fderiv ℝ Y x)) := hChain.fderiv
  have hF' : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) z)
      (V 0,X 0+(r*t) • B 0) := by rwa [hZ₀]
  refine (hF'.comp_hasDerivAt 0 hZ).congr_deriv ?_
  rw [hFd]
  change (fderiv ℝ (Function.uncurry f) z) (0,r • fderiv ℝ Y x g) =
    r • (fderiv ℝ (Function.uncurry f) z) (0,fderiv ℝ Y x g)
  rw [show ((0:ℝ),r • fderiv ℝ Y x g) = r • ((0:ℝ),fderiv ℝ Y x g) by simp,map_smul]

end
end ColdStartV13.GainAngleRead
