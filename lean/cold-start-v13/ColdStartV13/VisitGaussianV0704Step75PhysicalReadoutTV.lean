import ColdStartV13.VisitGaussianV0704Step74NativeImpulseRMS
import ColdStartV13.VisitPhysicalSharpTV
import ColdStartV13.VisitOuterArithmetic

namespace ColdStartV13.VisitGaussianV0704Step75PhysicalReadoutTV
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeReturnRMS (Priced)
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step66CenterMomentBranches (M)
open ColdStartV13.VisitGaussianV0704Step70LiteralLeafPrice (grad)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.ModeratePhysicalTV ColdStartV13.ModeratePhysicalReadout
open ColdStartV13.TVTransfer
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "μ" => baseMeasure d
local notation "γ" => stdGaussian E

/-- The two original independent additive noises in Eq. (physicalstep),
on top of the paired original tape for the force computation. -/
def read (A : Realization d→E) (X : E) (b ξ : ℝ) : Measure (E×E) :=
  ((Measure.prod μ γ).prod γ).map (fun w=>(X+b • (A w.1.1+w.1.2),
    (Real.sqrt (1+ξ))⁻¹ • (A w.1.1+Real.sqrt ξ • w.2)))

theorem read_congr {A B : Realization d→E} (h : A=ᵐ[μ] B) (X : E) (b ξ : ℝ) :
    read A X b ξ=read B X b ξ := by
  unfold read
  apply Measure.map_congr
  have hQ : Measure.QuasiMeasurePreserving (fun w : (Realization d×E)×E=>w.1.1) ((Measure.prod μ γ).prod γ) μ :=
    Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst
  filter_upwards [hQ.ae_eq_comp h] with w hw
  change A w.1.1=B w.1.1 at hw
  rw [hw]

private theorem gain_range (g₁ g₂ : ℝ) : 0≤(1/2)*sampleLength (1/16) g₁ g₂ ∧
    (1/2)*sampleLength (1/16) g₁ g₂≤1/2 := by
  let e:=(g₁^2+g₂^2)/2
  have he : 0≤e := by unfold e;positivity
  have h1 : e/(1+e)≤1 := (div_le_one (by linarith)).mpr (by linarith)
  have h2 := Real.sqrt_le_one.mpr h1
  change 0≤(1/2)*((1/16/2)*(1+Real.sqrt (e/(1+e)))) ∧
    (1/2)*((1/16/2)*(1+Real.sqrt (e/(1+e))))≤1/2
  exact ⟨by positivity,by linarith⟩

/-- Fixed original X,P,s physical assertion of lem:implementation.
Using measurable modifications changes neither original noise law
nor the mismatch integral. The source's selected schedule, rather
than an extra dimension-dependent TV loss, pays for √d. -/
theorem actual (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B) (cost : Priced.{0} C B 8)
    (hmode₀ : ∀ y,C.U 0≤C.U y) (X P : E) (t : ℕ) (g₁ g₂ : ℝ) :
    let e := Precision.ε₀ C.A C.k
    let ξ := Precision.ξ C.A C.k C.κ
    let b := (1/2)*sampleLength (1/16) g₁ g₂
    eventTV (read (executable C (grad C) X P b t g₁ g₂) X b ξ)
      (read (comparison C B X P b t g₁ g₂) X b ξ) ≤ e^2*(1+‖X‖+‖P‖) := by
  intro e ξ b
  let A := executable C (grad C) X P b t g₁ g₂
  let D := comparison C B X P b t g₁ g₂
  let N := Precision.steps C.A C.k C.s C.κ
  let m := Precision.m C.A C.k C.κ
  let R := Real.sqrt ((d:ℝ)*C.L/m)
  let L := 1+‖X‖+‖P‖
  have hM : 1≤L := by unfold L; linarith [norm_nonneg X,norm_nonneg P]
  have hα := gain_range g₁ g₂
  have hA : 90≤C.A := by have := C.hA;omega
  have hK : 1≤C.k := by have := C.k16;omega
  have hκ : 0≤C.κ := zero_le_one.trans C.hk
  have hm : 0<m := Precision.m_pos hK hκ
  have ha₀ : 0<Precision.a C.A C.k := C.pars.1
  have hm₁ : m≤1 := (div_le_one (add_pos_of_nonneg_of_pos hκ ha₀)).mpr (le_add_of_nonneg_left hκ)
  have hξ : 0<ξ := mul_pos (by norm_num) (Real.sqrt_pos.2 hm)
  have hξN : ξ⁻¹≤(N:ℝ) := by
    change ξ⁻¹≤(⌈(C.A:ℝ)*C.L/ξ⌉₊:ℝ)
    refine le_trans ?_ (Nat.le_ceil _)
    rw [div_eq_mul_inv]
    have h1 : (1:ℝ)≤C.A := by exact_mod_cast (show 1≤C.A by omega)
    have hL : (1:ℝ)≤C.L := by exact_mod_cast C.pars.2.2
    have hAL : (1:ℝ)≤(C.A:ℝ)*C.L := by
      nlinarith only [mul_le_mul h1 hL (by norm_num : (0:ℝ)≤1) (by positivity : 0≤(C.A:ℝ))]
    exact (one_mul ξ⁻¹).symm.le.trans (mul_le_mul_of_nonneg_right hAL (inv_nonneg.mpr hξ.le))
  have hR : Real.sqrt (Module.finrank ℝ E:ℝ)≤R := by
    rw [finrank_euclideanSpace_fin]
    apply Real.sqrt_le_sqrt
    apply (le_div_iff₀ hm).2
    have hL : (1:ℝ)≤C.L := by exact_mod_cast C.pars.2.2
    exact mul_le_mul_of_nonneg_left (hm₁.trans hL) (Nat.cast_nonneg _)
  obtain ⟨_,_,_,_,_,_,hGrowth⟩:=Precision.selected_small_growth (d:=d) (ε:=C.eps) C.hA hκ C.hku
  have he : 0<e := Precision.ε₀_pos hK
  have he₁ : e≤1 := by
    have hq := (ColdStartV13.VisitCoefficients.fixed_parameters hA C.k16
      (rfl : C.k=2^C.s) C.cut).q_range.2.trans (by norm_num : (1/2:ℝ)≤1)
    exact pow_le_one₀ C.frame.q_pos.le hq
  obtain ⟨hd,ha,hI,hCost⟩:=VisitGaussianV0704Step74NativeImpulseRMS.actual
    C B bank cost hmode₀ X P b t g₁ g₂
  let a' := ha.mk A
  let d' := hd.aemeasurable.mk D
  have hAE : (fun w=>‖A w-D w‖^2)=ᵐ[μ](fun w=>‖a' w-d' w‖^2) := by
    filter_upwards [ha.ae_eq_mk,hd.aemeasurable.ae_eq_mk] with w hw hz
    change A w=a' w at hw
    change D w=d' w at hz
    rw [hw,hz]
  have hI' := hI.congr hAE
  have hCouple : (∫ w,‖a' w-d' w‖^2 ∂μ)≤
      (b*e^3*(L+Real.sqrt (Module.finrank ℝ E:ℝ)))^2 := by
    rw [←integral_congr_ae hAE,finrank_euclideanSpace_fin]
    have hb : 0≤b := hα.1
    change (∫ w,‖A w-D w‖^2 ∂μ)≤(|b| * e^3*M X P)^2 at hCost
    rw [abs_of_nonneg hb] at hCost
    exact hCost
  change eventTV (read A X b ξ) (read D X b ξ)≤e^2*L
  rw [read_congr ha.ae_eq_mk,read_congr hd.aemeasurable.ae_eq_mk]
  rw [show read a' X b ξ=(whitened μ a' ξ).map (readPhysical X b ξ) by
    unfold read
    exact (physical_pair_realized μ a' ha.measurable_mk hξ X b).symm,
    show read d' X b ξ=(whitened μ d' ξ).map (readPhysical X b ξ) by
      unfold read
      exact (physical_pair_realized μ d' hd.aemeasurable.measurable_mk hξ X b).symm]
  exact VisitPhysicalSharpTV.physical_local_tv_sharp μ a' d' ha.measurable_mk hd.aemeasurable.measurable_mk
    he he₁ hξ hR hξN hGrowth hα.1 hα.2 hM X hI' hCouple

end
end ColdStartV13.VisitGaussianV0704Step75PhysicalReadoutTV
#print axioms ColdStartV13.VisitGaussianV0704Step75PhysicalReadoutTV.actual
