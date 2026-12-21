import ColdStartV13.VisitFamilyPoly
import ColdStartV13.VisitGaussianHaarDominator
namespace ColdStartV13.VisitRawDominatedPair
open MeasureTheory Filter Set
open scoped Topology
open ColdStartV13.VisitFamilyPoly ColdStartV13.VisitGaussianHaarDominator ColdStartV13.VisitNativeDensityIBP
open ColdStartV13.RelativeDeBruijn
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 650000
/-- Differentiation under the true raw law; a *single* Gaussian dominates
over a whole gain neighborhood. No assumed dominating function or integral
identity, and no assumption that gain transports sample paths by the score. -/
theorem pair (m : Measure E) [m.IsAddHaarMeasure]
    (p G T dT : ℝ→E→ℝ) (t : ℝ) (D : Set ℝ) (hD : D ∈ 𝓝 t)
    (hp : ∀ s∈D,Continuous (p s)) (hT : ∀ s∈D,Continuous (T s))
    (hG : Continuous (G t)) (hdT : Continuous (dT t))
    (hpos : ∀ s∈D,∀ x,0≤p s x) {K a : ℝ} (hK : 0≤K) (ha : 0<a)
    (htail : ∀ s∈D,∀ x,p s x≤K*Real.exp (-a*‖x‖^2))
    (hGP : Family (fun s : D=>G s.1)) (hTP : Family (fun s : D=>T s.1))
    (hdTP : Family (fun s : D=>dT s.1))
    (hP' : ∀ s∈D,∀ x, HasDerivAt (fun r=>p r x) (p s x*G s x) s)
    (hT' : ∀ s∈D,∀ x, HasDerivAt (fun r=>T r x) (dT s x) s) :
    HasDerivAt (fun s=>∫ x,T s x ∂densityLaw m (p s))
      (∫ x,T t x*G t x + dT t x ∂densityLaw m (p t)) t := by
  let R := fun s x=>T s x*G s x+dT s x
  have hR : Family (fun s : D=>R s.1) := (hTP.mul hGP).add hdTP
  have price (S : ℝ→E→ℝ) (hS : Family (fun s : D=>S s.1)) :
      ∃ W : E→ℝ, Integrable W m ∧ ∀ s∈D,∀ x, ‖p s x*S s x‖≤W x := by
    obtain ⟨C,hC,n,h⟩ := hS.bound
    let W := fun x : E=>(K*C)*(Real.exp (-a*‖x‖^2)*(1+‖x‖)^n)
    refine ⟨W,(poly_gaussian_int m a ha n).const_mul _,?_⟩
    intro s hs x
    rw [norm_mul,Real.norm_of_nonneg (hpos s hs x)]
    calc
      _ ≤ (K*Real.exp (-a*‖x‖^2))*(C*(1+‖x‖)^n) :=
        mul_le_mul (htail s hs x) (h ⟨s,hs⟩ x) (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [W]; ring
  obtain ⟨W,hW,hB⟩ := price R hR
  obtain ⟨W₀,hW₀,hB₀⟩ := price T hTP
  have ht := mem_of_mem_nhds hD
  let A := fun s x=>p s x*T s x
  let B := fun s x=>p s x*R s x
  have Hnear : ∀ᶠ s in 𝓝 t,s∈D := hD
  have htC : Continuous (A t) := (hp t ht).mul (hT t ht)
  have hRC : Continuous (B t) := (hp t ht).mul (((hT t ht).mul hG).add hdT)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=m) (F:=A) (F':=B) hD
    (Hnear.mono (fun s hs=>((hp s hs).mul (hT s hs)).aestronglyMeasurable))
    (hW₀.mono' htC.aestronglyMeasurable (ae_of_all _ (hB₀ t ht))) hRC.aestronglyMeasurable
    (ae_of_all _ (fun x s hs=>hB s hs x)) hW
    (ae_of_all _ (fun x s hs=>((hP' s hs x).mul (hT' s hs x)).congr_deriv (by dsimp [R,B]; ring)))
  have hh := h.2.congr_of_eventuallyEq (Hnear.mono (fun s hs=>
    integral_density m (p s) (T s) (hp s hs).measurable (hpos s hs)))
  exact hh.congr_deriv (integral_density m (p t) (R t) (hp t ht).measurable (hpos t ht)).symm
end
end ColdStartV13.VisitRawDominatedPair
#print axioms ColdStartV13.VisitRawDominatedPair.pair
