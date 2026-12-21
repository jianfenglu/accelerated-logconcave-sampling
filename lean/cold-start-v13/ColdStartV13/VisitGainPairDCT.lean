import ColdStartV13.VisitRawDominatedPair
import ColdStartV13.VisitGainReadEnvelope
namespace ColdStartV13.VisitGainPairDCT
open MeasureTheory Filter Set
open scoped Topology
open ColdStartV13.VisitFamilyPoly ColdStartV13.VisitGainReadEnvelope ColdStartV13.VisitRawDominatedPair
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitJetPolyPrice
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
set_option maxHeartbeats 800000

theorem differentiate (m : Measure E) [m.IsAddHaarMeasure] (g : E→ℝ) (k : F→ℝ)
    (A : E→E→L[ℝ]ℝ) (P : E→E→L[ℝ]E) (Q dQ : ℝ→E→L[ℝ]F)
    (u du v dv : ℝ→E) (t : ℝ) (D : Set ℝ) (hD : D ∈ 𝓝 t)
    (hg : Continuous g) (hgp : ∀ x,0≤g x) (hk : Differentiable ℝ k) (hkp : ∀ z,0<k z)
    (hS : Jet (fderiv ℝ (Real.log ∘ k))) (hA : Grows A) (hP : Grows P)
    (hcA : Continuous A) (hcP : Continuous P)
    (hQ : ∀ s∈D,HasDerivAt Q (dQ s) s) (hu : ∀ s∈D,HasDerivAt u (du s) s) (hv : ∀ s∈D,HasDerivAt v (dv s) s)
    {K B a : ℝ} (hK : 0≤K) (hB : 0≤B) (ha : 0<a)
    (hQB : ∀ s∈D,‖Q s‖≤B ∧ ‖dQ s‖≤B) (huB : ∀ s∈D,‖u s‖≤B ∧ ‖du s‖≤B)
    (hvB : ∀ s∈D,‖v s‖≤B ∧ ‖dv s‖≤B)
    (hTail : ∀ s∈D,∀ x,g x*k (Q s x)≤K*Real.exp (-a*‖x‖^2)) :
    let S := fderiv ℝ (Real.log ∘ k)
    let p := fun s (x : E)=>g x*k (Q s x)
    let U := fun s=>read A P S (Q s) (u s)
    let V := fun s=>read A P S (Q s) (v s)
    let dU := fun s=>readDot A P S (Q s) (dQ s) (u s) (du s)
    let dV := fun s=>readDot A P S (Q s) (dQ s) (v s) (dv s)
    HasDerivAt (fun s=>∫ x,U s x*V s x ∂densityLaw m (p s))
      (∫ x,(U t x*V t x)*S (Q t x) (dQ t x) + (dU t x*V t x+U t x*dV t x) ∂densityLaw m (p t)) t := by
  intro S p U V dU dV
  let G := fun (s : ℝ) (x : E)=>S (Q s x) (dQ s x)
  have J (w dw : ℝ→E) (hw : ∀ s∈D,‖w s‖≤B ∧ ‖dw s‖≤B) :=
    uniform A P S (fun i : D=>Q i.1) (fun i : D=>dQ i.1) (fun i : D=>w i.1) (fun i : D=>dw i.1)
      hA hP hS hB (fun i=>(hQB i.1 i.2).1) (fun i=>(hQB i.1 i.2).2)
      (fun i=>(hw i.1 i.2).1) (fun i=>(hw i.1 i.2).2)
  obtain ⟨hU,hdU,hG⟩ := J u du huB
  obtain ⟨hV,hdV,_⟩ := J v dv hvB
  have hCS : Continuous S := hS.smooth.continuous
  have hCD : Continuous (fderiv ℝ S) := hS.smooth.continuous_fderiv one_ne_zero
  have cRead (s : ℝ) (w : E) : Continuous (read A P S (Q s) w) := by
    unfold VisitGainReadEnvelope.read; fun_prop
  have cDot (s : ℝ) (w dw : E) : Continuous (readDot A P S (Q s) (dQ s) w dw) := by
    unfold readDot; fun_prop
  have hC (s : ℝ) : Continuous (G s) := by dsimp [G]; fun_prop
  apply pair m p G (fun s x=>U s x*V s x) (fun s x=>dU s x*V s x+U s x*dV s x) t D hD
    (fun s _=>hg.mul (hk.continuous.comp (Q s).continuous)) (fun s _=>(cRead s _).mul (cRead s _))
    (hC t) (((cDot t _ _).mul (cRead t _)).add ((cRead t _).mul (cDot t _ _)))
    (fun s _ x=>mul_nonneg (hgp x) (hkp _).le) hK ha hTail hG (hU.mul hV)
    ((hdU.mul hV).add (hU.mul hdV))
  · intro s hs x
    have h1 := (hQ s hs).clm_apply (hasDerivAt_const s x)
    have h2 := (hk _).hasFDerivAt.comp_hasDerivAt s h1
    have he : fderiv ℝ k (Q s x) (dQ s x) / k (Q s x) = S (Q s x) (dQ s x) := by
      have hh : S (Q s x) = (k (Q s x))⁻¹ • fderiv ℝ k (Q s x) :=
        ((hk _).hasFDerivAt.log (hkp _).ne').fderiv
      rw [hh,div_eq_mul_inv]
      exact mul_comm _ _
    have he' := (div_eq_iff (hkp _).ne').mp he
    apply (h2.const_mul (g x)).congr_deriv
    simp only [map_zero,add_zero]; dsimp [p,G]; rw [he']; ring
  · intro s hs x
    exact (hasDeriv A P S Q (dQ s) u (du s) s x (hS.smooth.differentiable_one _) (hQ s hs) (hu s hs)).mul
      (hasDeriv A P S Q (dQ s) v (dv s) s x (hS.smooth.differentiable_one _) (hQ s hs) (hv s hs))
end
end ColdStartV13.VisitGainPairDCT
#print axioms ColdStartV13.VisitGainPairDCT.differentiate
