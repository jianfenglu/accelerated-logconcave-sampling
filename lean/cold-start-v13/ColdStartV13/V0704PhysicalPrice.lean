import ColdStartV13.V0704PhaseArithmetic
import ColdStartV13.VisitPhysicalSharpTV
import ColdStartV13.Precision
import ColdStartV13.VisitOuterArithmetic

/-! The fixed-length physical TV payment of checkpoint Step75, factored
away from the native coupling construction. The same-tape error is still
discharged for the actual runtime in V0704CanonicalPhysical. -/
namespace ColdStartV13.V0704PhysicalPrice
open MeasureTheory ProbabilityTheory EuclideanSpace ModeratePhysicalTV ModeratePhysicalReadout
open VisitOuterArithmetic V0704PhaseArithmetic TVTransfer
noncomputable section
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local notation "E" => EuclideanSpace ℝ (Fin d)

def tapeRead (μ : Measure Ω) (f : Ω→E) (X : E) (b ξ : ℝ) : Measure (E×E) :=
  ((μ.prod (stdGaussian E)).prod (stdGaussian E)).map
    (fun w=>observe X b ξ ((f w.1.1,w.1.2),w.2))

theorem tapeRead_congr (μ : Measure Ω) [IsProbabilityMeasure μ] {f g : Ω→E} (h : f=ᵐ[μ] g)
    (X : E) (b ξ : ℝ) : tapeRead μ f X b ξ=tapeRead μ g X b ξ := by
  apply Measure.map_congr
  have hQ : Measure.QuasiMeasurePreserving (fun w : (Ω×E)×E=>w.1.1)
      ((μ.prod (stdGaussian E)).prod (stdGaussian E)) μ :=
    Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst
  filter_upwards [hQ.ae_eq_comp h] with w hw
  change f w.1.1=g w.1.1 at hw
  rw [hw]

theorem gain_range (u v : ℝ) : 0≤(1/2)*sampleLength (1/16) u v ∧
    (1/2)*sampleLength (1/16) u v≤1/2 := by
  let z:=(u^2+v^2)/2
  have hz : 0≤z := by unfold z;positivity
  have h1 : z/(1+z)≤1 := (div_le_one (by linarith)).mpr (by linarith)
  have h2 := Real.sqrt_le_one.mpr h1
  change 0≤(1/2)*((1/16/2)*(1+Real.sqrt (z/(1+z)))) ∧
    (1/2)*((1/16/2)*(1+Real.sqrt (z/(1+z))))≤1/2
  exact ⟨by positivity,by linarith⟩

theorem from_same_tape (A B : ℕ) (ε κ : ℝ) (hA : 16*(B+10)≤A)
    (hk : 0≤κ) (hκ : κ≤Precision.size d ε ^ B)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f g : Ω→E)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (X P : E) (u v : ℝ) :
    let s := Precision.depthExponent A (Precision.size d ε)
    let K := 2^s
    let e := Precision.ε₀ A K
    let ξ := Precision.ξ A K κ
    let b := (1/2)*sampleLength (1/16) u v
    1≤Precision.bits A K s →
    Integrable (fun w=>‖f w-g w‖^2) μ →
    (∫ w,‖f w-g w‖^2 ∂μ)≤(|b| * e^3*(1+‖X‖+‖P‖+Real.sqrt (d:ℝ)))^2 →
    eventTV (tapeRead μ f X b ξ) (tapeRead μ g X b ξ)≤e^2*(1+‖X‖+‖P‖) := by
  intro s K e ξ b hL hI hCost
  let N := Precision.steps A K s κ
  let m := Precision.m A K κ
  let R := Real.sqrt ((d:ℝ)*Precision.bits A K s/m)
  let L := 1+‖X‖+‖P‖
  have hM : 1≤L := by unfold L;linarith [norm_nonneg X,norm_nonneg P]
  have hα := gain_range u v
  have hK : 1≤K := Nat.one_le_pow _ _ (by decide)
  have hq : 0<Precision.q A K := Precision.q_pos hK
  have hm : 0<m := Precision.m_pos hK hk
  have ha : 0<Precision.a A K := pow_pos hq _
  have hm₁ : m≤1 := (div_le_one (add_pos_of_nonneg_of_pos hk ha)).mpr (le_add_of_nonneg_left hk)
  have hξ : 0<ξ := mul_pos (by norm_num) (Real.sqrt_pos.2 hm)
  have hξN : ξ⁻¹≤(N:ℝ) := by
    change ξ⁻¹≤(⌈(A:ℝ)*Precision.bits A K s/ξ⌉₊:ℝ)
    refine le_trans ?_ (Nat.le_ceil _)
    rw [div_eq_mul_inv]
    have hOne : (1:ℝ)≤A := by exact_mod_cast (show 1≤A by omega)
    have hBits : (1:ℝ)≤Precision.bits A K s := by exact_mod_cast hL
    have haL : (1:ℝ)≤(A:ℝ)*Precision.bits A K s := by
      nlinarith only [mul_le_mul hOne hBits (by norm_num : (0:ℝ)≤1) (by positivity : 0≤(A:ℝ))]
    exact (one_mul ξ⁻¹).symm.le.trans (mul_le_mul_of_nonneg_right haL (inv_nonneg.mpr hξ.le))
  have hR : Real.sqrt (Module.finrank ℝ E:ℝ)≤R := by
    rw [finrank_euclideanSpace_fin]
    apply Real.sqrt_le_sqrt
    apply (le_div_iff₀ hm).2
    have hBits : (1:ℝ)≤Precision.bits A K s := by exact_mod_cast hL
    exact mul_le_mul_of_nonneg_left (hm₁.trans hBits) (Nat.cast_nonneg _)
  obtain ⟨_,_,_,_,_,_,hGrowth⟩ := Precision.selected_small_growth (d:=d) (ε:=ε) hA hk hκ
  have he : 0<e := Precision.ε₀_pos hK
  have he₁ : e≤1 := by
    have hn : (1:ℝ)≤Precision.n A K := by
      exact_mod_cast (Nat.one_le_pow 4 _ (Nat.one_le_pow A K hK))
    have hq₁ : Precision.q A K≤1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ hn)
    exact pow_le_one₀ hq.le hq₁
  let f' := hf.mk f
  let g' := hg.mk g
  have hAE : (fun w=>‖f w-g w‖^2)=ᵐ[μ](fun w=>‖f' w-g' w‖^2) := by
    filter_upwards [hf.ae_eq_mk,hg.ae_eq_mk] with w hw hz
    change f w=f' w at hw
    change g w=g' w at hz
    rw [hw,hz]
  have hCouple : (∫ w,‖f' w-g' w‖^2 ∂μ)≤
      (b*e^3*(L+Real.sqrt (Module.finrank ℝ E:ℝ)))^2 := by
    rw [←integral_congr_ae hAE,finrank_euclideanSpace_fin]
    have hb : 0≤b := hα.1
    rw [abs_of_nonneg hb] at hCost
    exact hCost
  rw [tapeRead_congr μ hf.ae_eq_mk,tapeRead_congr μ hg.ae_eq_mk]
  rw [show tapeRead μ f' X b ξ=(whitened μ f' ξ).map (readPhysical X b ξ) from
    (physical_pair_realized μ f' hf.measurable_mk hξ X b).symm,
    show tapeRead μ g' X b ξ=(whitened μ g' ξ).map (readPhysical X b ξ) from
    (physical_pair_realized μ g' hg.measurable_mk hξ X b).symm]
  exact VisitPhysicalSharpTV.physical_local_tv_sharp μ f' g' hf.measurable_mk hg.measurable_mk
    he he₁ hξ hR hξN hGrowth hα.1 hα.2 hM X (hI.congr hAE) hCouple

end
end ColdStartV13.V0704PhysicalPrice
#print axioms ColdStartV13.V0704PhysicalPrice.from_same_tape
