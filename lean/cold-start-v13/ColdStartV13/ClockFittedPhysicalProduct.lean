import ColdStartV13.ClockFittedAllSlots

namespace ColdStartV13.ClockFittedPhysicalProduct

open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.ClockFittedAllSlots
open scoped ContDiff

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "W" => V I
local notation "Op" => W→L[ℝ]W

/-- Actual product `δ D(y+P y) · K` in physical chart coordinates.
The fitted correction P and the clock field K have different native
Hessians; both are priced by their sum, with no test placed on the
affine identity slot. This interface uses the literal residual and
skew banks, not numerical approximants to their jet operators. -/
theorem physical_chart_product_from_raw (P : W→W) (K : W→Op) (z : W)
    (hP : ContDiff ℝ 3 P) (hK : ContDiff ℝ 2 K)
    (HF HK : (I→ℝ)→ℝ) (hHF : ∀ w,0≤HF w) (hHK : ∀ w,0≤HK w) (δ : ℝ)
    {p0 p1 p2 q0 q1 q2 t0 t1 t2 s0 s1 s2 : ℝ}
    (hp0 : 0≤p0) (hp1 : 0≤p1) (hp2 : 0≤p2) (hq0 : 0≤q0) (hq1 : 0≤q1) (hq2 : 0≤q2)
    (ht0 : 0≤t0) (ht1 : 0≤t1) (ht2 : 0≤t2) (hs0 : 0≤s0) (hs1 : 0≤s1) (hs2 : 0≤s2)
    (hP0 : Bound (rawBank (fderiv ℝ P) z 0) (fun v=>Real.sqrt (HF v)) p0 t0)
    (hP1 : Bound (rawBank (fderiv ℝ P) z 1) (fun v=>Real.sqrt (HF v)) p1 t1)
    (hP2 : Bound (rawBank (fderiv ℝ P) z 2) (fun v=>Real.sqrt (HF v)) p2 t2)
    (hK0 : Bound (rawBank K z 0) (fun v=>Real.sqrt (HK v)) q0 s0)
    (hK1 : Bound (rawBank K z 1) (fun v=>Real.sqrt (HK v)) q1 s1)
    (hK2 : Bound (rawBank K z 2) (fun v=>Real.sqrt (HK v)) q2 s2) :
    let Θ : W→W := fun y=>y+P y
    let Q : W→Op := fun y=>δ • (fderiv ℝ Θ y).comp (K y)
    let H := fun v=>Real.sqrt (HF v+HK v)
    Bound (b0 Q z) H (|δ| * q0 + |δ| * (p0*q0)) (|δ| * s0 + |δ| * max (t0*q0) (p0*s0)) ∧
    Bound (b1 Q z) H (|δ| * q1 + |δ| * (p0*q1+p1*q0))
      (|δ| * s1 + |δ| * (max (t0*q1) (p0*s1)+max (t1*q0) (p1*s0))) ∧
    Bound (b2 Q z) H (|δ| * q2 + |δ| * ((p0*q2+p1*q1)+(p1*q1+p2*q0)))
      (|δ| * s2 + |δ| * ((max (t0*q2) (p0*s2)+max (t1*q1) (p1*s1))+
        (max (t1*q1) (p1*s1)+max (t2*q0) (p2*s0)))) := by
  intro Θ Q H
  obtain ⟨hP0,hK0⟩ := Bound.common_quadratic hHF hHK ht0 hs0 hP0 hK0
  obtain ⟨hP1,hK1⟩ := Bound.common_quadratic hHF hHK ht1 hs1 hP1 hK1
  obtain ⟨hP2,hK2⟩ := Bound.common_quadratic hHF hHK ht2 hs2 hP2 hK2
  have hDP : ContDiff ℝ 2 (fderiv ℝ P) := hP.fderiv_right (by norm_num)
  have hΘ : ContDiff ℝ 3 Θ := contDiff_id.add hP
  have hL : ContDiff ℝ 2 (fderiv ℝ Θ) := hΘ.fderiv_right (by norm_num)
  have hId : (fun y=>fderiv ℝ Θ y-ContinuousLinearMap.id ℝ W) = fderiv ℝ P := by
    funext y
    change fderiv ℝ (fun y=>id y+P y) y-ContinuousLinearMap.id ℝ W=_
    rw [fderiv_fun_add differentiableAt_id (hP.differentiable (by norm_num) y),fderiv_id]
    abel
  obtain ⟨hP0',hP1',hP2'⟩ := native_raw_to_banks (fderiv ℝ P) z hDP H hP0 hP1 hP2
  obtain ⟨hK0',hK1',hK2'⟩ := native_raw_to_banks K z hK H hK0 hK1 hK2
  have hp0' : Bound (b0 (fun y=>fderiv ℝ Θ y-ContinuousLinearMap.id ℝ W) z) H p0 t0 := by rwa [hId]
  have hp1' : Bound (b1 (fun y=>fderiv ℝ Θ y-ContinuousLinearMap.id ℝ W) z) H p1 t1 := by rwa [hId]
  have hp2' : Bound (b2 (fun y=>fderiv ℝ Θ y-ContinuousLinearMap.id ℝ W) z) H p2 t2 := by rwa [hId]
  exact fitted_clock_near_identity_allSlots (fderiv ℝ Θ) K z hL hK H
    (fun v=>Real.sqrt_nonneg _) δ hp0 hp1 hp2 hq0 hq1 hq2
    hp0' hp1' hp2' hK0' hK1' hK2'

end
end ColdStartV13.ClockFittedPhysicalProduct
#print axioms ColdStartV13.ClockFittedPhysicalProduct.physical_chart_product_from_raw
