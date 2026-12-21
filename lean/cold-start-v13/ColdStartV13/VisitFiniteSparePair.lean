import ColdStartV13.VisitObservedPairIntegrable
import ColdStartV13.VisitNativeGainReadJet
import ColdStartV13.VisitRelativePairAdjoint
namespace ColdStartV13.VisitFiniteSparePair
open Set Filter MeasureTheory WithLp
open scoped Topology RealInnerProductSpace
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitSpareRead ColdStartV13.VisitSparePhysical ColdStartV13.GaussianSobolev
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section
set_option maxHeartbeats 800000
theorem sum_expect {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    (μ : ℝ→Measure E) (F : ι→ℝ→E→ℝ) (G : ι→E→ℝ) (t : ℝ)
    (h : ∀i, HasDerivAt (fun s=>∫x,F i s x ∂μ s) (∫x,G i x ∂μ t) t ∧
      Integrable (G i) (μ t) ∧ ∀ᶠ s in 𝓝 t,Integrable (F i s) (μ s)) :
    HasDerivAt (fun s=>∫x,∑i,F i s x ∂μ s) (∫x,∑i,G i x ∂μ t) t := by
  have hh := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>(h i).1)
  have hn : ∀ᶠ s in 𝓝 t,∀i,Integrable (F i s) (μ s) := (Filter.eventually_all).mpr (fun i=>(h i).2.2)
  have eq : (fun s=>∫x,∑i,F i s x ∂μ s) =ᶠ[𝓝 t] (fun s=>∑i,∫x,F i s x ∂μ s) :=
    hn.mono (fun s hs=>integral_finsetSum _ (fun i _=>hs i))
  exact (hh.congr_of_eventuallyEq eq).congr_deriv (integral_finsetSum _ (fun i _=>(h i).2.1)).symm
def Xdir {d : ℕ} (n : ℕ) (i : Fin d) : State d (n+1) := (basisDir i,0)
def Sdir {d : ℕ} (n : ℕ) (i : Fin d) : State d (n+1) :=
  (0,lift (basis (Fin.last n)) (basisDir i))
def coeff {n : ℕ} (c ζ : Fin n→ℝ) (p : ℝ) := (Real.sqrt ((precisionGain p)^2 - ∑ j,(reduced c ζ j)^2))⁻¹
def U {d n : ℕ} (L : State d (n+1)→ℝ) (x : State d (n+1)) : Space d := toLp 2 (fun i=>dir L (Xdir n i) x)
def Z {d n : ℕ} (L : State d (n+1)→ℝ) (a : ℝ) (x : State d (n+1)) : Space d :=
  toLp 2 (fun i=>dir L (a • Sdir n i) x)
theorem pairing {d n : ℕ} (L : State d (n+1)→ℝ) (a : ℝ) (x : State d (n+1)) :
    inner ℝ (U L x) (Z L a x) = ∑i,dir L (Xdir n i) x*dir L (a • Sdir n i) x := by
  simp only [U,Z,PiLp.inner_apply,Real.inner_apply]
theorem coeff_smooth {n : ℕ} (c : Fin n→ℝ) (hc : ∑ j,(c j)^2≤1/128)
    (ζ : ℝ→Fin n→ℝ) (t : ℝ) (hz : ∀ i,0≤ζ t i ∧ ζ t i≤1) (hζ : ∀i,ContDiffAt ℝ 2 (fun s=>ζ s i) t)
    {p : ℝ} (hp : 10≤p) : ContDiffAt ℝ 2 (fun s=>coeff c (ζ s) p) t := by
  let m := fun s=>∑j,(reduced c (ζ s) j)^2
  have he (j : Fin n) : ContDiffAt ℝ 2 (fun s=>reduced c (ζ s) j) t := (hζ j).mul contDiffAt_const
  have hm : ContDiffAt ℝ 2 m t := ContDiffAt.sum (fun j _=>(he j).pow 2)
  have hb := precisionGain_bounds hp
  have hcap : m t≤1/128 := (reduced_mass c (ζ t) (fun j=>(hz j).1) (fun j=>(hz j).2)).trans hc
  have hrad : 0<(precisionGain p)^2-m t := by linarith [hb.2.1]
  exact ((contDiffAt_const.sub hm).sqrt hrad.ne').inv (Real.sqrt_pos.mpr hrad).ne'
end
end ColdStartV13.VisitFiniteSparePair
#print axioms ColdStartV13.VisitFiniteSparePair.sum_expect
#print axioms ColdStartV13.VisitFiniteSparePair.coeff_smooth
