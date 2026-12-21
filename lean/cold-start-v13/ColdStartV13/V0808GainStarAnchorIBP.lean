import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitNativePairAdjoints

/-! At zero reduction, a spatial score paired against a mark that reads
only the kept coordinates depends on the kept pushforward.  No claim is
made that the two full observed densities coincide. -/
namespace ColdStartV13.V0808GainStarAnchorIBP
open MeasureTheory ContinuousLinearMap
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitNativeDensityIBP (density_coordinate_ibp)
open ColdStartV13.VisitNativePairAdjoints (dir dir_C1 Poly)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open scoped BigOperators
noncomputable section

variable {S H : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
variable (m : Measure S) [m.IsAddHaarMeasure]

/-- A thin one-coordinate IBP receiver. Its inputs are positivity, smoothness,
and polynomial jets, not the equality of the pairings. -/
theorem coordinate (p r : S→ℝ) (v : S) (Q : S→L[ℝ]H) (N R : H→ℝ)
    (hp : ContDiff ℝ 2 p) (hpp : ∀ x,0<p x)
    (hr : Differentiable ℝ r) (hrp : ∀ x,0<r x)
    (hN : ContDiff ℝ 1 N) (hR : Continuous R)
    (hrQ : ∀ x,dir (Real.log ∘ r) v x=R (Q x))
    [IsFiniteMeasure (densityLaw m p)] (hm : HasMoment (densityLaw m p))
    (hP : Poly (dir (Real.log ∘ p) v))
    (hN₀ : Poly (N ∘ Q)) (hN₁ : Poly ((dir N (Q v)) ∘ Q))
    (hR₀ : Poly (R ∘ Q)) :
    let L := fun x=>Real.log (p x / r x)
    let φ := fun t=>-(dir N (Q v) t + R t * N t)
    Integrable (fun x=>dir L v x*N (Q x)) (densityLaw m p) ∧
      (∫ x,dir L v x*N (Q x) ∂densityLaw m p) =
        ∫ t,φ t ∂(densityLaw m p).map Q := by
  intro L φ
  let μ := densityLaw m p
  let V := N ∘ Q
  have hV : ContDiff ℝ 1 V := hN.comp Q.contDiff
  have hD (x : S) : dir V v x=dir N (Q v) (Q x) := by
    change fderiv ℝ (N ∘ Q) x v=_
    rw [((hN.differentiable_one (Q x)).hasFDerivAt.comp x Q.hasFDerivAt).fderiv]
    rfl
  have hND : Continuous (dir N (Q v)) :=
    (ContinuousLinearMap.apply ℝ ℝ (Q v)).continuous.comp (contDiff_one_iff_fderiv.mp hN).2
  have hP' := dir_C1 (hp.log (fun x=>(hpp x).ne')) v
  have hInt {f : S→ℝ} (h : Poly f) (hc : Continuous f) : Integrable f μ :=
    (h.memLp_two hm hc).integrable (by norm_num)
  have hPN : Integrable (fun x=>dir (Real.log ∘ p) v x*V x) μ :=
    hInt (hP.mul hN₀) (hP'.continuous.mul hV.continuous)
  have hRN : Integrable (fun x=>R (Q x)*V x) μ :=
    hInt (hR₀.mul hN₀) ((hR.comp Q.continuous).mul hV.continuous)
  have hVi : Integrable V μ := hInt hN₀ hV.continuous
  have hDi : Integrable (fun x=>dir N (Q v) (Q x)) μ :=
    hInt hN₁ (hND.comp Q.continuous)
  have hDVi : Integrable (dir V v) μ := hDi.congr (ae_of_all _ (fun x=>(hD x).symm))
  have hfPN : Integrable (fun x=>fderiv ℝ (Real.log ∘ p) x v * ((1:ℝ)*V x)) (densityLaw m p) := by
    change Integrable (fun x=>dir (Real.log ∘ p) v x * ((1:ℝ)*V x)) μ
    simpa only [one_mul] using hPN
  have hfV : Integrable (fun x=>(1:ℝ)*V x) (densityLaw m p) := by
    change Integrable (fun x=>(1:ℝ)*V x) μ
    simpa only [one_mul] using hVi
  have hfD : Integrable (fun x=>(1:ℝ)*fderiv ℝ V x v) (densityLaw m p) := by
    change Integrable (fun x=>(1:ℝ)*dir V v x) μ
    simpa only [one_mul] using hDVi
  have hOne (x : S) : fderiv ℝ (fun _ : S=>(1:ℝ)) x v=0 := by
    rw [fderiv_const_apply,zero_apply]
  have hfOne : Integrable (fun x=>fderiv ℝ (fun _ : S=>(1:ℝ)) x v*V x) (densityLaw m p) := by
    simp only [hOne,zero_mul]
    exact integrable_zero S ℝ (densityLaw m p)
  have hIBP₀ := density_coordinate_ibp m p (fun _=>1) V v hpp
    (hp.differentiable (by norm_num)) (differentiable_const _) hV.differentiable_one
    hfPN hfV hfOne hfD
  have hIBP : (∫ x,dir (Real.log ∘ p) v x*V x ∂μ)=
      -(∫ x,dir N (Q v) (Q x) ∂μ) := by
    simp only [hOne,zero_mul,integral_zero,one_mul,neg_mul] at hIBP₀
    have he : (∫ x,-(dir (Real.log ∘ p) v x*V x)-dir V v x ∂μ)=0 := hIBP₀
    have hNeg : Integrable (fun x=>-(dir (Real.log ∘ p) v x*V x)) μ := hPN.neg
    have heq : (∫ x,-(dir (Real.log ∘ p) v x*V x)-dir V v x ∂μ)=
        -(∫ x,dir (Real.log ∘ p) v x*V x ∂μ)-(∫ x,dir V v x ∂μ) := by
      rw [integral_sub hNeg hDVi,integral_neg]
    have he' : (∫ x,dir V v x ∂μ)=(∫ x,dir N (Q v) (Q x) ∂μ) :=
      integral_congr_ae (ae_of_all _ hD)
    rw [heq,he'] at he
    linarith only [he]
  have hL (x : S) : dir L v x*V x =
      dir (Real.log ∘ p) v x*V x-R (Q x)*V x := by
    have he : L=(Real.log ∘ p)-(Real.log ∘ r) := funext (fun q=>Real.log_div (hpp q).ne' (hrp q).ne')
    have hLogP : Differentiable ℝ (Real.log ∘ p) :=
      (hp.differentiable (by norm_num)).log (fun q=>(hpp q).ne')
    have hLogR : Differentiable ℝ (Real.log ∘ r) := hr.log (fun q=>(hrp q).ne')
    have hDer : dir L v x=dir (Real.log ∘ p) v x-dir (Real.log ∘ r) v x := by
      change fderiv ℝ L x v=_
      (rw [he,((hLogP x).hasFDerivAt.sub (hLogR x).hasFDerivAt).fderiv,sub_apply]; rfl)
    rw [hDer,hrQ,sub_mul]
  have hφ : Continuous φ := (hND.add (hR.mul hN.continuous)).neg
  refine ⟨(hPN.sub hRN).congr (ae_of_all _ (fun x=>(hL x).symm)),?_⟩
  change (∫ x,dir L v x*V x ∂μ)=∫ t,φ t ∂μ.map Q
  calc
    _ = ∫ x,dir (Real.log ∘ p) v x*V x-R (Q x)*V x ∂μ :=
      integral_congr_ae (ae_of_all _ hL)
    _ = -(∫ x,dir N (Q v) (Q x) ∂μ)-(∫ x,R (Q x)*V x ∂μ) := by
      rw [integral_sub hPN hRN,hIBP]
    _ = ∫ x,φ (Q x) ∂μ := by
      change _=∫ x,-(dir N (Q v) (Q x)+R (Q x)*V x) ∂μ
      (rw [integral_neg,integral_add hDi hRN]; ring)
    _ = _ := (integral_map Q.continuous.measurable.aemeasurable hφ.aestronglyMeasurable).symm

/-- Share one kept pushforward. Use the original densities separately in
each IBP; no Gaussian replacement or conditioning equality is assumed. -/
theorem paired {I : Type*} [Fintype I] (p₁ p₂ r : S→ℝ) (v : I→S)
    (Q : S→L[ℝ]H) (N R : I→H→ℝ)
    (hp₁ : ContDiff ℝ 2 p₁) (hpp₁ : ∀ x,0<p₁ x)
    (hp₂ : ContDiff ℝ 2 p₂) (hpp₂ : ∀ x,0<p₂ x)
    (hr : Differentiable ℝ r) (hrp : ∀ x,0<r x)
    (hN : ∀i,ContDiff ℝ 1 (N i)) (hR : ∀i,Continuous (R i))
    (hrQ : ∀ i x,dir (Real.log ∘ r) (v i) x=R i (Q x))
    [IsFiniteMeasure (densityLaw m p₁)] [IsFiniteMeasure (densityLaw m p₂)]
    (hm₁ : HasMoment (densityLaw m p₁)) (hm₂ : HasMoment (densityLaw m p₂))
    (hmap : (densityLaw m p₁).map Q=(densityLaw m p₂).map Q)
    (hP₁ : ∀ i,Poly (dir (Real.log ∘ p₁) (v i)))
    (hP₂ : ∀ i,Poly (dir (Real.log ∘ p₂) (v i)))
    (hN₀ : ∀ i,Poly (N i ∘ Q)) (hN₁ : ∀ i,Poly ((dir (N i) (Q (v i))) ∘ Q))
    (hR₀ : ∀ i,Poly (R i ∘ Q)) :
    let L₁ := fun x=>Real.log (p₁ x/r x)
    let L₂ := fun x=>Real.log (p₂ x/r x)
    (∫ x,∑ i,dir L₁ (v i) x*N i (Q x) ∂densityLaw m p₁) =
      ∫ x,∑ i,dir L₂ (v i) x*N i (Q x) ∂densityLaw m p₂ := by
  intro L₁ L₂
  let D₁ (i : I) := coordinate m p₁ r (v i) Q (N i) (R i) hp₁ hpp₁ hr hrp (hN i) (hR i)
    (hrQ i) hm₁ (hP₁ i) (hN₀ i) (hN₁ i) (hR₀ i)
  let D₂ (i : I) := coordinate m p₂ r (v i) Q (N i) (R i) hp₂ hpp₂ hr hrp (hN i) (hR i)
    (hrQ i) hm₂ (hP₂ i) (hN₀ i) (hN₁ i) (hR₀ i)
  rw [integral_finsetSum _ (fun i _=>(D₁ i).1),integral_finsetSum _ (fun i _=>(D₂ i).1)]
  apply Finset.sum_congr rfl
  intro i _
  rw [(D₁ i).2,(D₂ i).2,hmap]

end
end ColdStartV13.V0808GainStarAnchorIBP
#assert_standard_axioms ColdStartV13.V0808GainStarAnchorIBP.coordinate
#assert_standard_axioms ColdStartV13.V0808GainStarAnchorIBP.paired
#print axioms ColdStartV13.V0808GainStarAnchorIBP.paired
