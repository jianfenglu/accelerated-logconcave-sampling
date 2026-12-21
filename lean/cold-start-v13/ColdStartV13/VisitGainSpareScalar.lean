import ColdStartV13.VisitFiniteSparePair
import ColdStartV13.VisitActualGainDerivative
namespace ColdStartV13.VisitGainSpareScalar
open Set Filter
open scoped Topology
open ColdStartV13.VisitActualGainDerivative ColdStartV13.VisitFiniteSparePair ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSpareRead
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section
set_option maxHeartbeats 680000
theorem coefficient {n : ℕ} (c ζ : Fin n→ℝ) (hc : ∑ i,(c i)^2≤1/128)
    (hζ : ∀i,0≤ζ i ∧ ζ i≤1) {p : ℝ} (hp : 10≤p) :
    coeff c ζ p * observedColumn (spareCompletion (reduced c ζ)) (Fin.last n) (precisionGain p) (Fin.last n) =
      (precisionGain p)⁻¹ := by
  let e := spareCompletion (reduced c ζ)
  let m := ∑ i,(reduced c ζ i)^2
  let β := precisionGain p
  have hm : m≤1/128 := (reduced_mass c ζ (fun i=>(hζ i).1) (fun i=>(hζ i).2)).trans hc
  have hβ := precisionGain_bounds hp
  have hr : 0<β^2-m := by linarith [hβ.2.1]
  have he : e (Fin.last n)=Real.sqrt (1-m) := Fin.snoc_last _ _
  have he' : 0<e (Fin.last n) := by rw [he]; exact Real.sqrt_pos.mpr (by linarith)
  have he2 : (e (Fin.last n))^2=1-m := by rw [he,Real.sq_sqrt (by linarith : 0≤1-m)]
  have hh : β^2-(1-(e (Fin.last n))^2)=β^2-m := by rw [he2]; ring
  change (Real.sqrt (β^2-m))⁻¹ * ((if Fin.last n=Fin.last n then
    (Real.sqrt (β^2-(1-(e (Fin.last n))^2))/e (Fin.last n))*e (Fin.last n) else e (Fin.last n))/β)=β⁻¹
  rw [ite_eq_left rfl,hh]; field_simp [he'.ne',(Real.sqrt_pos.mpr hr).ne']
theorem cancellation {n : ℕ} (c : Fin n→ℝ) (hc : ∑ i,(c i)^2≤1/128)
    (ζ : ℝ→Fin n→ℝ) (t : ℝ) (hz : ∀ᶠ s in 𝓝 t,∀ i,0≤ζ s i ∧ ζ s i≤1)
    (hζ : ∀i,ContDiffAt ℝ 2 (fun s=>ζ s i) t) {p : ℝ} (hp : 10≤p) :
    let α := fun s=>coeff c (ζ s) p
    let b := fun s=>observedColumn (spareCompletion (reduced c (ζ s))) (Fin.last n) (precisionGain p) (Fin.last n)
    deriv α t*b t + α t*deriv b t=0 := by
  intro α b
  have hm := mem_of_mem_nhds hz
  have hα := ((coeff_smooth c hc ζ t hm hζ hp).differentiableAt (by norm_num)).hasDerivAt
  have hb := ((VisitNativeGainReadJet.observed_gain_jet c hc ζ t hm hζ hp (Fin.last n)).differentiableAt (by norm_num)).hasDerivAt
  have he : (fun s=>α s*b s)=ᶠ[𝓝 t] fun _=>(precisionGain p)⁻¹ :=
    hz.mono (fun s hs=>coefficient c (ζ s) hc hs hp)
  have hd : HasDerivAt (fun s=>α s*b s) (deriv α t*b t+α t*deriv b t) t := hα.mul hb
  exact (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const t _)
end
end ColdStartV13.VisitGainSpareScalar
#print axioms ColdStartV13.VisitGainSpareScalar.cancellation
